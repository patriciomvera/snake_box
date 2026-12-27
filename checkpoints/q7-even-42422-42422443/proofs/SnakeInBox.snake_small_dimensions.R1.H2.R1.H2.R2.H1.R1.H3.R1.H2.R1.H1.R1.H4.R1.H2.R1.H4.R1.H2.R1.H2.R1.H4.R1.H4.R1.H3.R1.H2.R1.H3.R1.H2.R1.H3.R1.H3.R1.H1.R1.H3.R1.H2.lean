import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s34176 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3490077) (lf 8707610877302113878028) (lf 90117)) (node (lf 14832345229) (lf 864786796906020910) (lf 8707854110164899299410) (lf 14832345229)) (node (lf 1663171) (lf 136347495268392) (lf 1663171) (lf 1663171)) (node (lf 16846250155) (lf 1098983321835044876) (lf 16846250155) (lf 16846250155))) (node (node (lf 79174032212100) (lf 3227975) (lf 9002776801278559600660) (lf 79174032212100)) (node (lf 56628003282983) (lf 10939531348) (lf 56628003282983) (lf 56628003282983)) (node (lf 63227757764691) (lf 102261024309292) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577896691) (lf 828755794152849450) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731956877) (lf 3309941) (lf 8117513238520078680100) (lf 9731956877)) (node (lf 16040452267) (lf 702645109854011416) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 864793388137316410) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445854497302812360920) (lf 1044957723190165586) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 10330320810210796666888) (lf 878297595318222876) (lf 1062968270724628522) (lf 10330320810210796666888)) (node (lf 66524279136281) (lf 783712100156768284) (lf 66524279136281) (lf 66524279136281)) (node (lf 8929278100447367282850) (lf 1117024657037197408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 972870987127537672) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1597579) (lf 3457321) (lf 7305739392490930634764) (lf 1597579)) (node (lf 1319055) (lf 864791194952532022) (lf 1319055) (lf 1319055)) (node (lf 581641) (lf 1080963973643681832) (lf 581641) (lf 581641)) (node (lf 1135039063399416036) (lf 118757188689940) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 13624270987) (lf 3490127) (lf 972892978165727252) (lf 13624270987)) (node (lf 1035923583015338118) (lf 684626310882066448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7852433491) (lf 113256140750892) (lf 7852433491) (lf 7852433491)) (node (lf 13724936101522781798484) (lf 118759201955890) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 5570256915) (lf 3506557) (lf 8560054953404329705510) (lf 5570256915)) (node (lf 63225878470707) (lf 864774695634173976) (lf 63225878470707) (lf 63225878470707)) (node (lf 53332555767837) (lf 927847082797678656) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598971) (lf 1062970465587028060) (lf 16980598971) (lf 16980598971))) (node (node (lf 119307817394313) (lf 107214061027368) (lf 1062968271261499442) (lf 119307817394313)) (node (lf 16711688377) (lf 981870486713892892) (lf 16711688377) (lf 16711688377)) (node (lf 15906676901) (lf 860285394489851912) (lf 15906676901) (lf 15906676901)) (node (lf 8657969217) (lf 7748524298456525225992) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 11074084997) (lf 3309875) (lf 972892977628856332) (lf 11074084997)) (node (lf 4362346521) (lf 107214866645050) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173196812426) (lf 5637767208) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 909832139095752740) (lf 16175194287) (lf 16175194287))) (node (node (lf 81000834017453136196747268) (lf 3539291) (lf 6789149506826970382372) (lf 81000834017453136196747268)) (node (lf 1400875) (lf 79169937801232) (lf 1400875) (lf 1400875)) (node (lf 135804116164807) (lf 819750795330633774) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130743) (lf 1044936275599810616) (lf 16712130743) (lf 16712130743))) (node (node (lf 10182981044251920580612) (lf 878301992559493136) (lf 8707755006783841157158) (lf 10182981044251920580612)) (node (lf 16443138213) (lf 819738700702728216) (lf 16443138213) (lf 16443138213)) (node (lf 778331) (lf 117653516222540) (lf 778331) (lf 778331)) (node (lf 139105067245805) (lf 8117197971152999383048) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10537361547) (lf 131952334995496) (lf 972892980581646392) (lf 10537361547)) (node (lf 138001260044443) (lf 864776896805077020) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577781927) (lf 1044940126038065160) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 9003001974662858768392) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11208417415) (lf 3350935) (lf 972867689397911572) (lf 11208417415)) (node (lf 1351843) (lf 113262784528460) (lf 1351843) (lf 1351843)) (node (lf 13893198023) (lf 819750793317302316) (lf 13893198023) (lf 13893198023)) (node (lf 16175194345) (lf 860288695038050342) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745239183) (lf 3211625) (lf 972875387053162532) (lf 11745239183)) (node (lf 24741897609229) (lf 819734303461523472) (lf 24741897609229) (lf 24741897609229)) (node (lf 51133398278219) (lf 837769591886659638) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 945866978798223434) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691175955) (lf 878301993096364056) (lf 972878685990748202) (lf 3691175955)) (node (lf 93696104730989123407757334) (lf 83568521478168) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 942187) (lf 963883575726997582) (lf 942187) (lf 942187)) (node (lf 1056887) (lf 972867688592605192) (lf 1056887) (lf 1056887))) (node (node (lf 10478164982626875768844) (lf 13086916652) (lf 8560280150977884684358) (lf 10478164982626875768844)) (node (lf 516151) (lf 9298140883638609985564) (lf 516151) (lf 516151)) (node (lf 136355549880550) (lf 828739303625916428) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490065) (lf 6789140486433576091660) (lf 3490065) (lf 3490065))))) (node (node (node (node (lf 9518673074317735018500) (lf 3490079) (lf 7453250294686092181516) (lf 9518673074317735018500)) (node (lf 270351) (lf 95668451049518) (lf 9003074072938827055186) (lf 270351)) (node (lf 1630279) (lf 95662612267048) (lf 1630279) (lf 1630279)) (node (lf 68727060930637) (lf 860278798225293332) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 1138699) (lf 3162443) (lf 7453313349478921994260) (lf 1138699)) (node (lf 56628540203047) (lf 138551552344148) (lf 56628540203047) (lf 56628540203047)) (node (lf 12470512451469814947858) (lf 105558753935404) (lf 12470512451469814947858) (lf 12470512451469814947858)) (node (lf 16577880275) (lf 118758665084970) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 3408249) (lf 1044953871812460580) (lf 9731940489)) (node (lf 12953444497) (lf 9297861658262689251352) (lf 12953444497) (lf 12953444497)) (node (lf 53332555817045) (lf 102261024456762) (lf 53332555817045) (lf 53332555817045)) (node (lf 9445854497302006923448) (lf 120960775348316) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 10330428900450345582600) (lf 878307490923020316) (lf 8707908131370195288106) (lf 10330428900450345582600)) (node (lf 66524279021593) (lf 85767544438812) (lf 66524279021593) (lf 66524279021593)) (node (lf 860261) (lf 105014367084580) (lf 860261) (lf 860261)) (node (lf 1958111) (lf 7748434226463977652232) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1089541) (lf 3195179) (lf 8117396131735627300876) (lf 1089541)) (node (lf 1564827) (lf 927848737836482614) (lf 1564827) (lf 1564827)) (node (lf 50033081294923) (lf 102259682132008) (lf 50033081294923) (lf 50033081294923)) (node (lf 138554371817700) (lf 1044916484390510612) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 7453250302387237781643) (lf 3277139) (lf 9002956945263654748180) (lf 7453250302387237781643)) (node (lf 22542605918217) (lf 684626313834856464) (lf 22542605918217) (lf 22542605918217)) (node (lf 6241820693) (lf 136347495596076) (lf 6241820693) (lf 6241820693)) (node (lf 139104933028069) (lf 1044957721042681906) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12013707411) (lf 3408255) (lf 972875387187380262) (lf 12013707411)) (node (lf 11289920815357025861650) (lf 963853888912719896) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 68725718556749) (lf 1116998268757901376) (lf 68725718556749) (lf 68725718556749)) (node (lf 16846250171) (lf 1099005865245966440) (lf 16846250171) (lf 16846250171))) (node (node (lf 7969714099905612644488) (lf 105564055535656) (lf 9003056040948131495986) (lf 7969714099905612644488)) (node (lf 1531963) (lf 1134992876326191132) (lf 1531963) (lf 1531963)) (node (lf 7047274567) (lf 828737104602660872) (lf 7047274567) (lf 7047274567)) (node (lf 17249050817) (lf 8707754990291166740488) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 738671712145571973) (lf 3424567) (lf 1044953870201847820) (lf 738671712145571973)) (node (lf 6510092321) (lf 927848738507571264) (lf 6510092321) (lf 6510092321)) (node (lf 5167996941) (lf 138546787221544) (lf 5167996941) (lf 5167996941)) (node (lf 16040714415) (lf 118758262431780) (lf 16040714415) (lf 16040714415))) (node (node (lf 702640716170477700) (lf 3318163) (lf 8560036937906308562980) (lf 702640716170477700)) (node (lf 32438747488267) (lf 1116971880478474256) (lf 32438747488267) (lf 32438747488267)) (node (lf 8191327264458147414166) (lf 837765193840148526) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577781943) (lf 909835982755938374) (lf 16577781943) (lf 16577781943))) (node (node (lf 10268876947) (lf 107212048072720) (lf 1062968270456193062) (lf 10268876947)) (node (lf 2007225) (lf 9297978751853001097240) (lf 2007225) (lf 2007225)) (node (lf 1827031) (lf 136347495596108) (lf 1827031) (lf 1827031)) (node (lf 16980599021) (lf 7305577260705321746440) (lf 16980599021) (lf 16980599021))) (node (node (lf 14698111123) (lf 138551552344104) (lf 990910677626093624) (lf 14698111123)) (node (lf 16980123835) (lf 927827290380402716) (lf 16980123835) (lf 16980123835)) (node (lf 8121032807) (lf 1098983321566609416) (lf 8121032807) (lf 8121032807)) (node (lf 3211529) (lf 6124985642184786214924) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1122313) (lf 3473729) (lf 9002749779680795328532) (lf 1122313)) (node (lf 1351717) (lf 13087014988) (lf 1351717) (lf 1351717)) (node (lf 13893165199) (lf 95663954444332) (lf 13893165199) (lf 13893165199)) (node (lf 16175177961) (lf 945860936248999974) (lf 16175177961) (lf 16175177961))) (node (node (lf 11745222791) (lf 3342701) (lf 7748461263454904713252) (lf 11745222791)) (node (lf 1351139264859291684) (lf 8043645186436697161744) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 121510733439179) (lf 864791190456238134) (lf 121510733439179) (lf 121510733439179)) (node (lf 136905775456473) (lf 1044946171204460618) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12282175639) (lf 927848735823216664) (lf 9002839863767970807850) (lf 12282175639)) (node (lf 100617327796375) (lf 1134990677303197720) (lf 100617327796375) (lf 100617327796375)) (node (lf 1990885) (lf 981902372551442516) (lf 1990885) (lf 1990885)) (node (lf 1007727) (lf 9002749773083725561864) (lf 1007727) (lf 1007727))) (node (node (lf 10537361549) (lf 119859854393388) (lf 9003056051943247773766) (lf 10537361549)) (node (lf 1564855) (lf 9298239962830412316700) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 909804096918732812) (lf 7315742795) (lf 7315742795)) (node (lf 3293461) (lf 972867688861040652) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1335429) (lf 3227941) (lf 8707628891700623392780) (lf 1335429)) (node (lf 778267) (lf 95668451147822) (lf 1099005866923688040) (lf 778267)) (node (lf 127008023109831) (lf 1116988373152940072) (lf 127008023109831) (lf 127008023109831)) (node (lf 68726792233005) (lf 860288693830090772) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 2885804043) (lf 3293515) (lf 8560117993903508357140) (lf 2885804043)) (node (lf 88859811120685952419553314) (lf 1080983770423492698) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1089990970954113218) (lf 1080969471201902636) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16309182643) (lf 1062942977796333610) (lf 16309182643) (lf 16309182643))) (node (node (lf 10805715081) (lf 3506553) (lf 8707854084876131860516) (lf 10805715081)) (node (lf 12886327440) (lf 83567984312344) (lf 12886327440) (lf 12886327440)) (node (lf 51133398294605) (lf 1135009369001033786) (lf 51133398294605) (lf 51133398294605)) (node (lf 8389615675) (lf 129756869156972) (lf 8389615675) (lf 8389615675))) (node (node (lf 119307280507017) (lf 89620667432988) (lf 8560118010396182773810) (lf 119307280507017)) (node (lf 11511308769138242289688) (lf 783712100156801052) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 7315693605) (lf 630578720997998600) (lf 7315693605) (lf 7315693605)) (node (lf 8658067577) (lf 7305739390291907379208) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1409392645) (lf 3359023) (lf 972886380558991372) (lf 1409392645)) (node (lf 1826967) (lf 107214598307894) (lf 1826967) (lf 1826967)) (node (lf 12175328513094859710474) (lf 1116994970222805032) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 7584210991) (lf 1098983322371915796) (lf 7584210991) (lf 7584210991))) (node (node (lf 24740152582149) (lf 3408215) (lf 1098997066267262996) (lf 24740152582149)) (node (lf 57727112241161) (lf 702640709660016656) (lf 57727112241161) (lf 57727112241161)) (node (lf 65426781003847) (lf 1135026961187029036) (lf 65426781003847) (lf 65426781003847)) (node (lf 2023543) (lf 909832140437930040) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 878285499884830736) (lf 7453313359374526644262) (lf 12013756563)) (node (lf 8929061901273685835922) (lf 1134990677302935576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 105181121531399715726983244) (lf 1080969471202164800) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 68727732084845) (lf 1099008059235991647) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7969822190145161560200) (lf 113262784528424) (lf 8117459206319666413624) (lf 7969822190145161560200)) (node (lf 11585104751532957843482) (lf 7084369465202851627036) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 6912794663) (lf 909801897895477256) (lf 6912794663) (lf 6912794663)) (node (lf 1157563659344281792) (lf 8117513223126915891208) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 2617434119) (lf 3277113) (lf 8707854071681992327180) (lf 2617434119)) (node (lf 10805780625) (lf 981891934036115520) (lf 10805780625) (lf 10805780625)) (node (lf 7315628109) (lf 136347495596072) (lf 7315628109) (lf 7315628109)) (node (lf 13577380161132323242088) (lf 1044925280483532836) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771571798148) (lf 3473761) (lf 7305676355290286866468) (lf 85771571798148)) (node (lf 90068884532266470469812234) (lf 79169937834000) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 136903762043033) (lf 864786792409727022) (lf 136903762043033) (lf 136903762043033)) (node (lf 66528440393833) (lf 118760544133190) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 10268876933) (lf 1080971122617221136) (lf 8707908129171172032550) (lf 10268876933)) (node (lf 2007189) (lf 8855274908481676066840) (lf 2007189) (lf 2007189)) (node (lf 12987084341976450695200) (lf 119853210615884) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224653533) (lf 8559955857719852957704) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8043618171440365453450) (lf 102265520603180) (lf 8560280143281303289912) (lf 8043618171440365453450)) (node (lf 1581213) (lf 1080949679992700956) (lf 1581213) (lf 1581213)) (node (lf 8121032745) (lf 860277698176778252) (lf 8121032745) (lf 8121032745)) (node (lf 3244301) (lf 7748299120674179547148) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 972868788909555732) (lf 22541666230281)) (node (lf 10773348923201055662114) (lf 113262784577614) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 1966286) (lf 100060658843692) (lf 1966286) (lf 1966286)) (node (lf 17248952553) (lf 990883183862710310) (lf 17248952553) (lf 17248952553))) (node (node (lf 1187857) (lf 3441009) (lf 8707691955289546227748) (lf 1187857)) (node (lf 25841409253391) (lf 79170474967056) (lf 25841409253391) (lf 25841409253391)) (node (lf 121510733373595) (lf 100061195894838) (lf 121510733373595) (lf 121510733373595)) (node (lf 141303956283609) (lf 1062972121162809418) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12282159239) (lf 107212585041944) (lf 7748542331546732412970) (lf 12282159239)) (node (lf 9076653869361651826838) (lf 1134990677303263256) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990887) (lf 136347495694420) (lf 1990887) (lf 1990887)) (node (lf 115457138689183988937637950) (lf 972868788104249352) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805813397) (lf 131952334995500) (lf 1062968272872112202) (lf 10805813397)) (node (lf 1441222253865320504) (lf 105557411594280) (lf 1441222253865320504) (lf 1441222253865320504)) (node (lf 7181262891) (lf 118756651819020) (lf 7181262891) (lf 7181262891)) (node (lf 3424537) (lf 9002749775282748817420) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1335431) (lf 3162407) (lf 7748434228663000907788) (lf 1335431)) (node (lf 778255) (lf 1116988376039227438) (lf 9003074078436385194076) (lf 778255)) (node (lf 1035941177349128326) (lf 100060658843688) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 110016824868412175078228012) (lf 909808494965243924) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10403029131) (lf 3359055) (lf 8560181044298291658772) (lf 10403029131)) (node (lf 127005875364007) (lf 136352529055840) (lf 127005875364007) (lf 127005875364007)) (node (lf 8929206034056095482002) (lf 6443073580) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 891817741525762098) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 3375485) (lf 9003074047650059616292) (lf 3422724115)) (node (lf 131954281660560) (lf 1116976278524985368) (lf 131954281660560) (lf 131954281660560)) (node (lf 51133398229021) (lf 105559559340096) (lf 51133398229021) (lf 51133398229021)) (node (lf 8255135803) (lf 1044956072647655516) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094446217) (lf 2953117731) (lf 9002920932959310135346) (lf 101715094446217)) (node (lf 106115288719513) (lf 85767007600668) (lf 106115288719513) (lf 106115288719513)) (node (lf 15906709733) (lf 738665112055087112) (lf 15906709733) (lf 15906709733)) (node (lf 8658034801) (lf 8117396129536604045320) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 172037) (lf 3506479) (lf 8117477196528920117260) (lf 172037)) (node (lf 2214830097) (lf 1135007172595253302) (lf 2214830097) (lf 2214830097)) (node (lf 120410416439435) (lf 105559559241768) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 860285396368900132) (lf 7449731119) (lf 7449731119))) (node (node (lf 42334217805837) (lf 3359067) (lf 8707908119275567382548) (lf 42334217805837)) (node (lf 57728185999369) (lf 702640713149677584) (lf 57728185999369) (lf 57728185999369)) (node (lf 135804250415315) (lf 1117024657037197356) (lf 135804250415315) (lf 135804250415315)) (node (lf 7986667575) (lf 122610043519032) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 89619861700624) (lf 8707691956389057855526) (lf 46731190542357)) (node (lf 1466533) (lf 783709904489005080) (lf 1466533) (lf 1466533)) (node (lf 14832844956) (lf 9298239982621621616704) (lf 14832844956) (lf 14832844956)) (node (lf 14020102025499227619420) (lf 6789032397843495747592) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107127827) (lf 119859854393384) (lf 972888582535069752) (lf 6107127827)) (node (lf 12550758555) (lf 837755299040804892) (lf 12550758555) (lf 12550758555)) (node (lf 15638257831) (lf 118756383383560) (lf 15638257831) (lf 15638257831)) (node (lf 3252619) (lf 1062968268442927112) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11208302727) (lf 3391803) (lf 9003074034455920082956) (lf 11208302727)) (node (lf 303139) (lf 1080971125838446656) (lf 303139) (lf 303139)) (node (lf 12249124504285601153036) (lf 138546787385384) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 1657395039200706664) (lf 1098983323445657636) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3154239499) (lf 3162467) (lf 8117333094534983532580) (lf 3154239499)) (node (lf 1053944579064422562) (lf 1116971880478507024) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 136354006220952) (lf 1135002771931103278) (lf 136354006220952) (lf 136354006220952)) (node (lf 70926621024313) (lf 1044943972181205062) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 1677910035) (lf 89620398571544) (lf 9002812842170206535722) (lf 1677910035)) (node (lf 31339772796967) (lf 864774697781821464) (lf 31339772796967) (lf 31339772796967)) (node (lf 876645) (lf 136347495694412) (lf 876645) (lf 876645)) (node (lf 16980549869) (lf 6272631650169745866760) (lf 16980549869) (lf 16980549869))) (node (node (lf 51129237020685) (lf 10939367468) (lf 9003056044246666379320) (lf 51129237020685)) (node (lf 138551351525532) (lf 981870486714220572) (lf 138551351525532) (lf 138551351525532)) (node (lf 1117024664621465828) (lf 860280996711710732) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375377) (lf 8707529812508821061644) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79790579942186610048679940) (lf 3293509) (lf 7453250299084138692628) (lf 79790579942186610048679940)) (node (lf 125355399856260) (lf 113262784675918) (lf 125355399856260) (lf 125355399856260)) (node (lf 16107815056) (lf 1116992771199516716) (lf 16107815056) (lf 16107815056)) (node (lf 7852679251) (lf 1062940778773078054) (lf 7852679251) (lf 7852679251))) (node (node (lf 1224996691971784716) (lf 3539313) (lf 8707755005684329529380) (lf 1224996691971784716)) (node (lf 11142328850567594852366) (lf 1134986279256850448) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 138003407855771) (lf 1116992771199762486) (lf 138003407855771) (lf 138003407855771)) (node (lf 141303956185305) (lf 118761349439570) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1253401) (lf 107212853018652) (lf 8707773023381373927466) (lf 1253401)) (node (lf 35737953558553) (lf 9150666008041444212760) (lf 35737953558553) (lf 35737953558553)) (node (lf 1925315) (lf 981902372954128470) (lf 1925315) (lf 1925315)) (node (lf 2105567) (lf 9002758780282980319240) (lf 2105567) (lf 2105567))) (node (node (lf 14832378013) (lf 138551552344108) (lf 9003074068540780544074) (lf 14832378013)) (node (lf 17248559289) (lf 117653515894824) (lf 17248559289) (lf 17248559289)) (node (lf 15906726059) (lf 1044912086343999500) (lf 15906726059) (lf 15906726059)) (node (lf 3375389) (lf 7305658327697637818380) (lf 3375389) (lf 3375389)))))) (node (node (node (node (node (lf 155653) (lf 3522845) (lf 9002758782482003574796) (lf 155653)) (node (lf 8117288054694580748428) (lf 95668450983982) (lf 9003002015344788996178) (lf 8117288054694580748428)) (node (lf 1728707) (lf 138546786959400) (lf 1728707) (lf 1728707)) (node (lf 15772246187) (lf 1098955282677751820) (lf 15772246187) (lf 15772246187))) (node (node (lf 83572078723204) (lf 3260743) (lf 6789203541226405904404) (lf 83572078723204)) (node (lf 30239321546759) (lf 13087014996) (lf 30239321546759) (lf 30239321546759)) (node (lf 50033618214931) (lf 1080966172666970156) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846332147) (lf 909832139498405930) (lf 16846332147) (lf 16846332147))) (node (node (lf 1187983) (lf 3342709) (lf 8707809048879858073636) (lf 1187983)) (node (lf 11745419407) (lf 702645110390882328) (lf 11745419407) (lf 11745419407)) (node (lf 9224371956933029609626) (lf 864793388674187322) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445854497302812360888) (lf 1062964968028889170) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10330428900450345598996) (lf 819744752848519196) (lf 1098997067743658026) (lf 10330428900450345598996)) (node (lf 35737953443865) (lf 819740897712603164) (lf 35737953443865) (lf 35737953443865)) (node (lf 1876069) (lf 1135039055815114848) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 8560054936911655288840) (lf 2056383) (lf 2056383)))) (node (node (node (lf 1335443) (lf 3506473) (lf 7453313345080875483148) (lf 1335443)) (node (lf 1564833) (lf 878307492667850806) (lf 1564833) (lf 1564833)) (node (lf 7047012361) (lf 1116992771199516712) (lf 7047012361) (lf 7047012361)) (node (lf 1135039063399416036) (lf 990896931314827284) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11476885643) (lf 3162451) (lf 8117513229723985657876) (lf 11476885643)) (node (lf 1035927981061849222) (lf 684626311150501904) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5704933397) (lf 117653516222508) (lf 5704933397) (lf 5704933397)) (node (lf 13724936103172250566740) (lf 990896933328093234) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 5570453523) (lf 3539325) (lf 8707628905994274553894) (lf 5570453523)) (node (lf 11289668611578869858322) (lf 83567984345112) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 68725987057741) (lf 981890277923520576) (lf 68725987057741) (lf 68725987057741)) (node (lf 16846315739) (lf 1098999268176199772) (lf 16846315739) (lf 16846315739))) (node (node (lf 119309428072601) (lf 100066497314856) (lf 1098997068280528946) (lf 119309428072601)) (node (lf 16711622809) (lf 85768349777948) (lf 16711622809) (lf 16711622809)) (node (lf 16443547813) (lf 801715506838388744) (lf 16443547813) (lf 16443547813)) (node (lf 8657838145) (lf 972886380290555912) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 10000375941) (lf 3326259) (lf 8117513225325939146764) (lf 10000375941)) (node (lf 6509830169) (lf 107214866743354) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 6443073576) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 945860936114782244) (lf 16040943823) (lf 16040943823))) (node (node (lf 86321394720907) (lf 3178845) (lf 7453232293481722200100) (lf 86321394720907)) (node (lf 32438747504683) (lf 79170474672144) (lf 32438747504683) (lf 32438747504683)) (node (lf 118211661586583) (lf 819750796135940142) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577880279) (lf 1062954527768805432) (lf 16577880279) (lf 16577880279))) (node (node (lf 10182981046450943836164) (lf 837759150552727568) (lf 8707809049979369701414) (lf 10182981046450943836164)) (node (lf 16443138197) (lf 819738701508034584) (lf 16443138197) (lf 16443138197)) (node (lf 778327) (lf 119852807913548) (lf 778327) (lf 778327)) (node (lf 139105067245789) (lf 8559919828922833928200) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 131954482479144) (lf 8117513249515194957880) (lf 12550643867)) (node (lf 9224227823600260169882) (lf 8855301932278463594524) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15503777959) (lf 1044909887320743944) (lf 15503777959) (lf 15503777959)) (node (lf 3326211) (lf 8707908112678497615880) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13355901063) (lf 3375425) (lf 8117306064141126238228) (lf 13355901063)) (node (lf 1368227) (lf 13086916684) (lf 1368227) (lf 1368227)) (node (lf 16040714443) (lf 864786790262095916) (lf 16040714443) (lf 16040714443)) (node (lf 16175194345) (lf 891817740720455718) (lf 16175194345) (lf 16175194345))) (node (node (lf 13892722831) (lf 3178861) (lf 9002812838871671652388) (lf 13892722831)) (node (lf 59926403964965) (lf 9150404794865009737744) (lf 59926403964965) (lf 59926403964965)) (node (lf 67626072694859) (lf 837769592691966006) (lf 67626072694859) (lf 67626072694859)) (node (lf 13872528070710125199416) (lf 118760813355082) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838921751) (lf 837759151089598488) (lf 8117396148228301717546) (lf 5838921751)) (node (lf 101717107859607) (lf 83569326784536) (lf 101717107859607) (lf 101717107859607)) (node (lf 13060808272824844976162) (lf 113256140800078) (lf 13060808272824844976162) (lf 13060808272824844976162)) (node (lf 1056879) (lf 8117306057544056471560) (lf 1056879) (lf 1056879))) (node (node (lf 86322065875085) (lf 117658683621420) (lf 8707854103567829532742) (lf 86322065875085)) (node (lf 516143) (lf 1080949679992864796) (lf 516143) (lf 516143)) (node (lf 136355549880548) (lf 891817738975625228) (lf 136355549880548) (lf 136355549880548)) (node (lf 3522833) (lf 7305649320498383061004) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1106053) (lf 3522847) (lf 972870987395973132) (lf 1106053)) (node (lf 778273) (lf 963865988708352046) (lf 1062970472834891868) (lf 778273)) (node (lf 5839118407) (lf 95663149137960) (lf 5839118407) (lf 5839118407)) (node (lf 68727060930605) (lf 747678908379611156) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1006739467) (lf 3195211) (lf 7748461254658811691028) (lf 1006739467)) (node (lf 56628003266567) (lf 117660831187030) (lf 56628003266567) (lf 56628003266567)) (node (lf 12470512453668838203410) (lf 963875879145439276) (lf 12470512453668838203410) (lf 12470512453668838203410)) (node (lf 16577880243) (lf 990896932791222314) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 3424633) (lf 1062968270321975332) (lf 10805715085)) (node (lf 16174817455) (lf 83565836828696) (lf 16174817455) (lf 16174817455)) (node (lf 53332555817037) (lf 1080966172667117626) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854496202495295672) (lf 127557845901416) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84122774184073) (lf 89620667269148) (lf 9003056036550084984874) (lf 84122774184073)) (node (lf 11511056563710617518104) (lf 85768349745180) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 7047258149) (lf 105014501302310) (lf 7047258149) (lf 7047258149)) (node (lf 1958079) (lf 972875385174114312) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1409359877) (lf 3309867) (lf 8560117989505461846028) (lf 1409359877)) (node (lf 1826971) (lf 963877534855512118) (lf 1826971) (lf 1826971)) (node (lf 58829979623499) (lf 102260219002920) (lf 58829979623499) (lf 58829979623499)) (node (lf 138554573168868) (lf 1044957719029415956) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1155085) (lf 3293523) (lf 990910675210174484) (lf 1155085)) (node (lf 57727112241189) (lf 684626314640162832) (lf 57727112241189) (lf 57727112241189)) (node (lf 64327672045589) (lf 138546787287084) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980582645) (lf 1062954527366152242) (lf 16980582645) (lf 16980582645))) (node (node (lf 14161191059) (lf 3441023) (lf 8117369124431514189862) (lf 14161191059)) (node (lf 12550856883) (lf 83569326522392) (lf 12550856883) (lf 12550856883)) (node (lf 51132995575837) (lf 1135012667535818816) (lf 51132995575837) (lf 51132995575837)) (node (lf 16846119099) (lf 1099005860212703327) (lf 16846119099) (lf 16846119099))) (node (node (lf 7969822190145161576596) (lf 107215269134376) (lf 9003074055346641010738) (lf 7969822190145161576596)) (node (lf 32439015923739) (lf 783712102170083356) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047274535) (lf 891817738707189768) (lf 7047274535) (lf 7047274535)) (node (lf 17249018097) (lf 9002902895471056437256) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 1105927) (lf 3473719) (lf 1062968268711362572) (lf 1105927)) (node (lf 10805813401) (lf 107215269298240) (lf 10805813401) (lf 10805813401)) (node (lf 59929625469003) (lf 113255335444520) (lf 59929625469003) (lf 59929625469003)) (node (lf 1974385) (lf 990896932388569124) (lf 1974385) (lf 1974385))) (node (node (lf 79174300680324) (lf 3375457) (lf 8707610890496253411364) (lf 79174300680324)) (node (lf 58827831894059) (lf 1134986279256391696) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798002144061571222) (lf 837765194645454894) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577650871) (lf 945864786217418822) (lf 16577650871) (lf 16577650871))) (node (node (lf 10537312403) (lf 981891930814890000) (lf 1098997067475222566) (lf 10537312403)) (node (lf 16443187365) (lf 837753098675372056) (lf 16443187365) (lf 16443187365)) (node (lf 1827023) (lf 138546787287116) (lf 1827023) (lf 1827023)) (node (lf 16980599005) (lf 7748299118475156291592) (lf 16980599005) (lf 16980599005))) (node (node (lf 12550627467) (lf 95668450738220) (lf 1044953873154637880) (lf 12550627467)) (node (lf 1532061) (lf 85767544733724) (lf 1532061) (lf 1532061)) (node (lf 8121098345) (lf 1098953083654496264) (lf 8121098345) (lf 8121098345)) (node (lf 3260681) (lf 6272559594774731063308) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1140924423) (lf 3506497) (lf 6272640663966070390804) (lf 1140924423)) (node (lf 24741763391493) (lf 131954482479180) (lf 24741763391493) (lf 24741763391493)) (node (lf 16040714383) (lf 1135002771930857516) (lf 16040714383) (lf 16040714383)) (node (lf 17248952557) (lf 118760074952742) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892706439) (lf 3285391) (lf 972878685588095012) (lf 13892706439)) (node (lf 1351139264859291660) (lf 864770299735310352) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 138003542139091) (lf 8855301946572114755638) (lf 138003542139091) (lf 138003542139091)) (node (lf 136905775456441) (lf 1044957722653294666) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429659287) (lf 963859940656201752) (lf 7453376411968333201450) (lf 14429659287)) (node (lf 7010591510958326464662) (lf 927825092565123096) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876163) (lf 117654187327572) (lf 1876163) (lf 1876163)) (node (lf 1007711) (lf 6272640657369000624136) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230797) (lf 10939531308) (lf 9003074066341757288518) (lf 121506572230797)) (node (lf 1564847) (lf 95660598984744) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 945860934504169484) (lf 7315742763) (lf 7315742763)) (node (lf 3326229) (lf 8117306059743079727116) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3260709) (lf 9002776796880513089548) (lf 1597573)) (node (lf 188431) (lf 107214061436974) (lf 1099008065946943596) (lf 188431)) (node (lf 118211393151111) (lf 1135002771930857512) (lf 118211393151111) (lf 118211393151111)) (node (lf 110016824881924623630630988) (lf 891817739512496148) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 5033287691) (lf 3342667) (lf 8707691946493453205524) (lf 5033287691)) (node (lf 88859811084653856798556166) (lf 1135026965952036954) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 981902380672499858) (lf 1116998268757737516) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9224480056519836713138) (lf 1098983323848310826) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1187977) (lf 3539321) (lf 9003001990056021557284) (lf 1187977)) (node (lf 16107700398) (lf 83568521183256) (lf 16107700398) (lf 16107700398)) (node (lf 68725718605909) (lf 9298239979323086733370) (lf 68725718605909) (lf 68725718605909)) (node (lf 8255332443) (lf 129756868477023) (lf 8255332443) (lf 8255332443))) (node (node (lf 119309428007063) (lf 107212853477404) (lf 9002839868166017318962) (lf 119309428007063)) (node (lf 12953526455) (lf 819740897712635932) (lf 12953526455) (lf 12953526455)) (node (lf 958565) (lf 860268901815189512) (lf 958565) (lf 958565)) (node (lf 8658067569) (lf 7453313342881852227592) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 2483134469) (lf 3408175) (lf 8560181039900245147660) (lf 2483134469)) (node (lf 1564815) (lf 1080963977066709046) (lf 1564815) (lf 1564815)) (node (lf 12175328519691929477130) (lf 105558217064488) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 7449960527) (lf 860278799299035172) (lf 7449960527) (lf 7449960527))) (node (node (lf 24740957921293) (lf 3424599) (lf 8560280123490093989908) (lf 24740957921293)) (node (lf 31338833158153) (lf 7084252365015470014480) (lf 31338833158153) (lf 31338833158153)) (node (lf 12618104422856248672278) (lf 131948912312364) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8121147479) (lf 945860937456959544) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161240211) (lf 878287698908119056) (lf 972878685722312742) (lf 14161240211)) (node (lf 1515699) (lf 7084333434206809341976) (lf 1515699) (lf 1515699)) (node (lf 105180088500219139439820828) (lf 1116998268757999680) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 70926889558125) (lf 6051162634893771505672) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1269787) (lf 10939433000) (lf 8560181064089500958776) (lf 1269787)) (node (lf 12550824107) (lf 819740899189112860) (lf 12550824107) (lf 12550824107)) (node (lf 16040927463) (lf 945860934235734024) (lf 16040927463) (lf 16040927463)) (node (lf 3162371) (lf 8560235080896750436360) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4765048839) (lf 3309881) (lf 9003001976861882023948) (lf 4765048839)) (node (lf 12953329817) (lf 105564055797824) (lf 12953329817) (lf 12953329817)) (node (lf 6241755149) (lf 138546787287080) (lf 6241755149) (lf 6241755149)) (node (lf 1657386792662171752) (lf 1044957720103157796) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1171471) (lf 3490145) (lf 7453250307880231714852) (lf 1171471)) (node (lf 129205167055019) (lf 79170474704912) (lf 129205167055019) (lf 129205167055019)) (node (lf 16644776150) (lf 9150449847353957941294) (lf 16644776150) (lf 16644776150)) (node (lf 66528440393785) (lf 990900776048754758) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537312389) (lf 878287699444989976) (lf 6789203553321033809962) (lf 10537312389)) (node (lf 16443023509) (lf 9297996766251510611992) (lf 16443023509) (lf 16443023509)) (node (lf 12987084341976450695200) (lf 1080983764853276748) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249050861) (lf 8707529810309797806088) (lf 17249050861) (lf 17249050861))) (node (node (lf 1286173) (lf 105564055535660) (lf 8707854095871248138296) (lf 1286173)) (node (lf 2072769) (lf 1116978477548535836) (lf 2072769) (lf 2072769)) (node (lf 108807751488355205487820840) (lf 738667311078342668) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3260685) (lf 972858892767887372) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1677860873) (lf 3195205) (lf 8707610881700160389140) (lf 1677860873)) (node (lf 88255274378863047984037892) (lf 963883583041880142) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1687696) (lf 100061195714604) (lf 1687696) (lf 1687696)) (node (lf 1974505) (lf 1044940128051331110) (lf 1974505) (lf 1974505))) (node (node (lf 10035172900632860393480) (lf 3457393) (lf 9002839860469435924516) (lf 10035172900632860393480)) (node (lf 61026049810471) (lf 79171280273424) (lf 61026049810471) (lf 61026049810471)) (node (lf 138003542139035) (lf 100062001201206) (lf 138003542139035) (lf 138003542139035)) (node (lf 136905641238745) (lf 1098989372571549770) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 14429642887) (lf 1080971123154092056) (lf 972888581595545642) (lf 14429642887)) (node (lf 9076653868811560468630) (lf 1080947480969609240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892547) (lf 138546787385428) (lf 1892547) (lf 1892547)) (node (lf 2105595) (lf 8117315064743311228936) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 131954482479148) (lf 8560280153176907939914) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 5100634152) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 990896930777956364) (lf 16040960235) (lf 16040960235)) (node (lf 3473689) (lf 6272640659568023879692) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1597575) (lf 3211559) (lf 972875385442549772) (lf 1597575)) (node (lf 86441664369572614215221262) (lf 1135002774548742190) (lf 9003074085033454960744) (lf 86441664369572614215221262)) (node (lf 1035945575395639430) (lf 100061195714600) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 110016824881924623227781164) (lf 945860935041040404) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 11476770955) (lf 3408207) (lf 9002902902068126203924) (lf 11476770955)) (node (lf 127005875298439) (lf 138549404860512) (lf 127005875298439) (lf 127005875298439)) (node (lf 6241820755) (lf 131948912148524) (lf 6241820755) (lf 6241820755)) (node (lf 13724936103172250681444) (lf 891810589130145842) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 5570207763) (lf 3391869) (lf 6789167522324991524902) (lf 5570207763)) (node (lf 16107700368) (lf 1134990677302902808) (lf 16107700368) (lf 16107700368)) (node (lf 68725718605853) (lf 1080969471202000960) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599027) (lf 1044956066809110620) (lf 16980599027) (lf 16980599027))) (node (node (lf 119307280490633) (lf 10939105320) (lf 8117513246216660074546) (lf 119307280490633)) (node (lf 136902151184567) (lf 927827290380140572) (lf 136902151184567) (lf 136902151184567)) (node (lf 16443580645) (lf 860278797419986952) (lf 16443580645) (lf 16443580645)) (node (lf 8658034785) (lf 8560117987306438590472) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 303109) (lf 3162419) (lf 8560199054298754662412) (lf 303109)) (node (lf 4362346525) (lf 1135014320695902262) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 1080969471201902632) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 860288694903832612) (lf 16175194347) (lf 16175194347))) (node (node (lf 80999653353768227677749252) (lf 3391835) (lf 9003056024455457079316) (lf 80999653353768227677749252)) (node (lf 10920724715757726105608) (lf 79167790317584) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 119311441748119) (lf 1135039055815114796) (lf 119311441748119) (lf 119311441748119)) (node (lf 16712130803) (lf 990896933730746424) (lf 16712130803) (lf 16712130803))) (node (node (lf 10182728842672787832836) (lf 783715955024183312) (lf 9002839861568947552294) (lf 10182728842672787832836)) (node (lf 1466517) (lf 9297942723055982067736) (lf 1466517) (lf 1466517)) (node (lf 138553297944732) (lf 9298276011418640646208) (lf 138553297944732) (lf 138553297944732)) (node (lf 14020102025499227553884) (lf 7305541231908302716936) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 3959644171) (lf 10939531304) (lf 8117477220718175928376) (lf 3959644171)) (node (lf 16845856939) (lf 864776895462899740) (lf 16845856939) (lf 16845856939)) (node (lf 16040911047) (lf 990896930509520904) (lf 16040911047) (lf 16040911047)) (node (lf 3260675) (lf 1098997065461956616) (lf 3260675) (lf 3260675)))) (node (node (node (lf 13355786375) (lf 3440955) (lf 6272631656766815633428) (lf 13355786375)) (node (lf 319523) (lf 1116998271643877440) (lf 319523) (lf 319523)) (node (lf 1695823) (lf 1117024657037197352) (lf 1695823) (lf 1695823)) (node (lf 132507192107241) (lf 1098968476817285156) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154239495) (lf 3260771) (lf 8560054952304818077732) (lf 3154239495)) (node (lf 1053937981793255562) (lf 783705505637187600) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 136354006220952) (lf 95663954755630) (lf 136354006220952) (lf 136354006220952)) (node (lf 13872528070710259515496) (lf 1044957722384859206) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910023) (lf 107212584615960) (lf 7305739408983605051434) (lf 1677910023)) (node (lf 65424767508531) (lf 8855301930079440338968) (lf 65424767508531) (lf 65424767508531)) (node (lf 942181) (lf 138546787385420) (lf 942181) (lf 942181)) (node (lf 16980549853) (lf 6789140484234552836104) (lf 16980549853) (lf 16980549853))) (node (node (lf 10478164982626875818004) (lf 113260637044780) (lf 9003074058645175894072) (lf 10478164982626875818004)) (node (lf 1564735) (lf 85768350105628) (lf 1564735) (lf 1564735)) (node (lf 1117024664621465828) (lf 765688908842614796) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3408145) (lf 9002677717688710758412) (lf 3408145) (lf 3408145)))) (node (node (node (lf 84122371432583) (lf 3342661) (lf 972870987932844052) (lf 84122371432583)) (node (lf 1368103) (lf 1080977173353726030) (lf 1368103) (lf 1368103)) (node (lf 1966224) (lf 864793387331960876) (lf 1966224) (lf 1966224)) (node (lf 7852679219) (lf 1098983323579875366) (lf 7852679219) (lf 7852679219))) (node (node (lf 1224996691971784712) (lf 3178869) (lf 8117477209723059650596) (lf 1224996691971784712)) (node (lf 11142328850567594819598) (lf 702645107438092312) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 138003407790235) (lf 963870382258569270) (lf 138003407790235) (lf 138003407790235)) (node (lf 141303956185273) (lf 990907379560972370) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 31338296188949) (lf 89620667007004) (lf 9002920928561263624234) (lf 31338296188949)) (node (lf 66524816023607) (lf 9298239960631389061144) (lf 66524816023607) (lf 66524816023607)) (node (lf 1925283) (lf 1080981565830070358) (lf 1925283) (lf 1925283)) (node (lf 2105535) (lf 6789167505832317108232) (lf 2105535) (lf 2105535))) (node (node (lf 10537312397) (lf 819750800632234030) (lf 1062968273408983122) (lf 10537312397)) (node (lf 1581217) (lf 119852807585832) (lf 1581217) (lf 1581217)) (node (lf 16040943819) (lf 1044957718492545036) (lf 16040943819) (lf 16040943819)) (node (lf 3391773) (lf 7748380185467472363532) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 155655) (lf 3359007) (lf 6789167508031340363788) (lf 155655)) (node (lf 270363) (lf 107214061273134) (lf 8707908153360427843666) (lf 270363)) (node (lf 696397) (lf 837765192095219752) (lf 696397) (lf 696397)) (node (lf 9224444023324234301610) (lf 860277698713649172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 83572548509830) (lf 3424585) (lf 9002812830075578630164) (lf 83572548509830)) (node (lf 56628540153895) (lf 131954482479188) (lf 56628540153895) (lf 56628540153895)) (node (lf 12470512453668972429395) (lf 105558217064492) (lf 12470512453668972429395) (lf 12470512453668972429395)) (node (lf 16443662547) (lf 945860936517435434) (lf 16443662547) (lf 16443662547))) (node (node (lf 88520417976457) (lf 3252619) (lf 9002956954059747770404) (lf 88520417976457)) (node (lf 16040452263) (lf 702645111196188696) (lf 16040452263) (lf 16040452263)) (node (lf 9224371956382669815962) (lf 864793389479493690) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445854497302812229816) (lf 1098993770618060882) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10330428896601853558792) (lf 878301993364799516) (lf 8560280135584721895466) (lf 10330428896601853558792)) (node (lf 66524816023593) (lf 864776894657396764) (lf 66524816023593) (lf 66524816023593)) (node (lf 7315726437) (lf 105012488036360) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 8707628889501600137224) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1597587) (lf 3522857) (lf 7748461250260765179916) (lf 1597587)) (node (lf 1269911) (lf 107214598144054) (lf 1269911) (lf 1269911)) (node (lf 860169) (lf 1135007169977434152) (lf 860169) (lf 860169)) (node (lf 131957302051044) (lf 990873288258060308) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13624369291) (lf 3195219) (lf 8560235087493820203028) (lf 13624369291)) (node (lf 8486322024707295297670) (lf 7084234350616960499728) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 64327135158293) (lf 6443139116) (lf 64327135158293) (lf 64327135158293)) (node (lf 139104933028083) (lf 1044940128856637490) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10134659219) (lf 3359103) (lf 9002776811174164250662) (lf 10134659219)) (node (lf 11289920815357227327522) (lf 927825091356885016) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 53332555702301) (lf 105559559405632) (lf 53332555702301) (lf 53332555702301)) (node (lf 16846315707) (lf 1062977062656868447) (lf 16846315707) (lf 16846315707))) (node (node (lf 119309428007049) (lf 107214597963816) (lf 9003001997752602951730) (lf 119309428007049)) (node (lf 136902151184537) (lf 1080949679992438812) (lf 136902151184537) (lf 136902151184537)) (node (lf 1099008067021611172) (lf 828737102455177224) (lf 1099008067021611172) (lf 1099008067021611172)) (node (lf 17249050873) (lf 8117459179931387346952) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 11074117765) (lf 3359031) (lf 9002956940865608237068) (lf 11074117765)) (node (lf 4362346513) (lf 107215269232704) (lf 4362346513) (lf 4362346513)) (node (lf 6241755211) (lf 131948912148520) (lf 6241755211) (lf 6241755211)) (node (lf 16040911055) (lf 945846088077295652) (lf 16040911055) (lf 16040911055))) (node (node (lf 86321394720901) (lf 3244381) (lf 972868789983297572) (lf 86321394720901)) (node (lf 32438613270539) (lf 79171279978512) (lf 32438613270539) (lf 32438613270539)) (node (lf 135804116066455) (lf 9297978763947629002798) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 1062950674377728056) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182981046451145187332) (lf 864780748316999696) (lf 9002956955159259398182) (lf 10182981046451145187332)) (node (lf 1515685) (lf 8855256894083166552088) (lf 1515685) (lf 1515685)) (node (lf 778319) (lf 6443139148) (lf 778319) (lf 778319)) (node (lf 16980599029) (lf 8707493781512778776584) (lf 16980599029) (lf 16980599029))) (node (node (lf 14698127515) (lf 136350381572136) (lf 8560235107285029503032) (lf 14698127515)) (node (lf 1581243) (lf 9150449837458353291292) (lf 1581243) (lf 1581243)) (node (lf 9076870068535266164902) (lf 1062954524547579912) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3350935) (lf 9003056017858387312648) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13356032135) (lf 3408193) (lf 8560027921910960783380) (lf 13356032135)) (node (lf 1400995) (lf 117660831105100) (lf 1400995) (lf 1400995)) (node (lf 13893197967) (lf 95662612267052) (lf 13893197967) (lf 13893197967)) (node (lf 1974511) (lf 909832139229970470) (lf 1974511) (lf 1974511))) (node (node (lf 11745222795) (lf 3244397) (lf 7305739405685070168100) (lf 11745222795)) (node (lf 59926403964941) (lf 7084387473004291375120) (lf 59926403964941) (lf 59926403964941)) (node (lf 104576584825608357357961242) (lf 864791189114060854) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 118760812568650) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10268893331) (lf 864780748853870616) (lf 8560118005998136262698) (lf 10268893331)) (node (lf 135802102669479) (lf 1080947480969445400) (lf 135802102669479) (lf 135802102669479)) (node (lf 1892581) (lf 963883576398102606) (lf 1892581) (lf 1892581)) (node (lf 1056863) (lf 8560027915313891016712) (lf 1056863) (lf 1056863))) (node (node (lf 10537361557) (lf 117660831105068) (lf 9003002008747719229510) (lf 10537361557)) (node (lf 1581247) (lf 1134992876326617116) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 891789698409218060) (lf 1925227) (lf 1925227)) (node (lf 3178773) (lf 7453223273088327909388) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3178789) (lf 8117333081340843999244) (lf 1138821)) (node (lf 221207) (lf 963877534318641198) (lf 1098999269853921372) (lf 221207)) (node (lf 47834057990151) (lf 95663954444328) (lf 47834057990151) (lf 47834057990151)) (node (lf 62129722466349) (lf 860280997248581652) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 2885787659) (lf 3244363) (lf 972878684514353172) (lf 2885787659)) (node (lf 56628540137479) (lf 1135024766928781398) (lf 56628540137479) (lf 56628540137479)) (node (lf 12470512453668972421138) (lf 981890277923356716) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 16846315731) (lf 1044940128319766570) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187981) (lf 3449251) (lf 1098997067341004836) (lf 1187981)) (node (lf 16174669969) (lf 819738698689347608) (lf 16174669969) (lf 16174669969)) (node (lf 68725987057755) (lf 102261024522298) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056315) (lf 127557845188703) (lf 2056315) (lf 2056315))) (node (node (lf 119307280507029) (lf 107212853379100) (lf 972878686527619122) (lf 119307280507029)) (node (lf 11511308769138242404392) (lf 1080949679992406044) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 7852630117) (lf 14497079391) (lf 7852630117) (lf 7852630117)) (node (lf 9445859000902036996286) (lf 8560090965708674318344) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 2483101701) (lf 3326251) (lf 8707691942095406694412) (lf 2483101701)) (node (lf 1237135) (lf 981884785264377910) (lf 1237135) (lf 1237135)) (node (lf 12175328519692063703115) (lf 102261024309288) (lf 12175328519692063703115) (lf 12175328519692063703115)) (node (lf 1957999) (lf 1062954525352886292) (lf 1957999) (lf 1957999))) (node (node (lf 24740152582155) (lf 3342675) (lf 1044953870738718740) (lf 24740152582155)) (node (lf 31338833174537) (lf 9150269686876188377104) (lf 31338833174537) (lf 31338833174537)) (node (lf 7852433429) (lf 117654187327532) (lf 7852433429) (lf 7852433429)) (node (lf 16712114405) (lf 1098983324385181746) (lf 16712114405) (lf 16712114405))) (node (node (lf 12013723795) (lf 3506559) (lf 9002812839971183280166) (lf 12013723795)) (node (lf 12282388627) (lf 1080947480969183256) (lf 12282388627) (lf 12282388627)) (node (lf 68725718556701) (lf 981890278326222912) (lf 68725718556701) (lf 68725718556701)) (node (lf 9298289549712696230074) (lf 1099005867393450088) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 7969822186296669536392) (lf 10939367464) (lf 7453376419664914595896) (lf 7969822186296669536392)) (node (lf 67623924949035) (lf 783712102706954268) (lf 67623924949035) (lf 67623924949035)) (node (lf 7449927719) (lf 891787499385962504) (lf 7449927719) (lf 7449927719)) (node (lf 17249018049) (lf 8560199052099731406856) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 2617319431) (lf 3506487) (lf 1098997065730392076) (lf 2617319431)) (node (lf 10805813393) (lf 963875884313002048) (lf 10805813393) (lf 10805813393)) (node (lf 51132458688525) (lf 6443139112) (lf 51132458688525) (lf 51132458688525)) (node (lf 70926084186217) (lf 990882084351082532) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 85771571798154) (lf 3408225) (lf 9002758795676143108132) (lf 85771571798154)) (node (lf 90067113590792198824411146) (lf 819734300642869264) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 9076798002144061472918) (lf 864786791067549742) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 9150697582724241866934) (lf 945864779774967878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 86321931657349) (lf 89619862126608) (lf 8560280133385698639910) (lf 86321931657349)) (node (lf 1351829) (lf 837753099212242968) (lf 1351829) (lf 1351829)) (node (lf 1585337444088922204) (lf 981902372551442508) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 141304224719069) (lf 972858892499451912) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111115) (lf 107214061027372) (lf 1062968271664152632) (lf 14698111115)) (node (lf 2072763) (lf 981870486714155036) (lf 2072763) (lf 2072763)) (node (lf 66528037642281) (lf 860268902083624972) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293449) (lf 6789068428839538032652) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1140924421) (lf 3522881) (lf 6789149498030877360148) (lf 1140924421)) (node (lf 55528357437477) (lf 136352529055820) (lf 55528357437477) (lf 55528357437477)) (node (lf 8781650092016033906830) (lf 837769590141796396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17248952557) (lf 118758396649510) (lf 17248952557) (lf 17248952557))) (node (node (lf 13892968591) (lf 3375473) (lf 8117396144929766834212) (lf 13892968591)) (node (lf 1351139264859242508) (lf 9150449830861283524624) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 121510733439131) (lf 9150449851752004452406) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905775325369) (lf 1062960575552520266) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159251) (lf 963877532842246168) (lf 8560181056392919564330) (lf 12282159251)) (node (lf 9076653869361651925158) (lf 83569326850072) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876131) (lf 119853210615892) (lf 1876131) (lf 1876131)) (node (lf 974959) (lf 6789149491433807593480) (lf 974959) (lf 974959))) (node (node (lf 14832345243) (lf 13087014956) (lf 990910678834053194) (lf 14832345243)) (node (lf 1581121) (lf 100059182366760) (lf 1581121) (lf 1581121)) (node (lf 7449960491) (lf 945832893937762316) (lf 7449960491) (lf 7449960491)) (node (lf 3375385) (lf 8560027917512914272268) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1138823) (lf 3309861) (lf 6789203536828359393292) (lf 1138823)) (node (lf 778263) (lf 1080959579020197934) (lf 8707908158857985982556) (lf 778263)) (node (lf 1035945575865442498) (lf 837769590141796392) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 110016382146554406048989228) (lf 891794096455729172) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 5033517067) (lf 3375437) (lf 9002839851673342902292) (lf 5033517067)) (node (lf 88859811120682653817520134) (lf 131952334995552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1089988771729391762) (lf 1135012667535654956) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2007157) (lf 1098971775352168490) (lf 2007157) (lf 2007157))) (node (node (lf 1319057) (lf 3187075) (lf 8707908128071660404772) (lf 1319057)) (node (lf 16107552912) (lf 83569326489624) (lf 16107552912) (lf 16107552912)) (node (lf 51133398294557) (lf 927847081589702720) (lf 51133398294557) (lf 51133398294557)) (node (lf 8255332411) (lf 134154915668084) (lf 8255332411) (lf 8255332411))) (node (node (lf 88520954912905) (lf 1080971123422527516) (lf 8707755013380910923826) (lf 88520954912905)) (node (lf 12416639129) (lf 837755296490553372) (lf 12416639129) (lf 12416639129)) (node (lf 7852564517) (lf 666607518017028104) (lf 7852564517) (lf 7852564517)) (node (lf 8658067553) (lf 7748461248061741924360) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 106501) (lf 3440943) (lf 8707754992490189996044) (lf 106501)) (node (lf 8191210140627507527822) (lf 1080971125167358006) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12175328519692063694858) (lf 927847081589604392) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449960495) (lf 747687704472633380) (lf 7449960495) (lf 7449960495))) (node (node (lf 42333143965709) (lf 3473751) (lf 8707854076080038838292) (lf 42333143965709)) (node (lf 57728185999397) (lf 702640711807500304) (lf 57728185999397) (lf 57728185999397)) (node (lf 12618104422856248573974) (lf 136347495694380) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147447) (lf 118760075100216) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161436819) (lf 89619861667856) (lf 8117396146029278461990) (lf 14161436819)) (node (lf 12416606373) (lf 783709903146827800) (lf 12416606373) (lf 12416606373)) (node (lf 139103053766813) (lf 1135012667535917120) (lf 139103053766813) (lf 139103053766813)) (node (lf 68727329366109) (lf 6124949611188743929864) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3959660571) (lf 13086916648) (lf 8707755016679445807160) (lf 3959660571)) (node (lf 12550824091) (lf 9150404801462079504412) (lf 12550824091) (lf 12550824091)) (node (lf 16577798375) (lf 945830694914506760) (lf 16577798375) (lf 16577798375)) (node (lf 3187075) (lf 9002956938666584981512) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9597689991) (lf 3326265) (lf 8707908114877520871436) (lf 9597689991)) (node (lf 12953329809) (lf 107215269396544) (lf 12953329809) (lf 12953329809)) (node (lf 7315496973) (lf 131948912312360) (lf 7315496973) (lf 7315496973)) (node (lf 1657395039200723052) (lf 1062954526426628132) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 3514795) (lf 7748398213060121411620) (lf 3154255887)) (node (lf 129204361715851) (lf 79171280011280) (lf 129204361715851) (lf 129204361715851)) (node (lf 14564376728) (lf 95663954690094) (lf 14564376728) (lf 14564376728)) (node (lf 70926621122617) (lf 1004423676470984774) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 702645114753925252) (lf 89620398538776) (lf 7453286339975785627690) (lf 702645114753925252)) (node (lf 1098979476094877844) (lf 864774696439644184) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1585337444088922144) (lf 1135026961187029068) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 17249050845) (lf 9002677715489687502856) (lf 17249050845) (lf 17249050845))) (node (node (lf 15944730714125) (lf 107215269134380) (lf 9003002001051137835064) (lf 15944730714125)) (node (lf 16980123805) (lf 1134992876326453276) (lf 16980123805) (lf 16980123805)) (node (lf 136905372803303) (lf 860278797688422412) (lf 136905372803303) (lf 136905372803303)) (node (lf 3293453) (lf 8117234002149041668108) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2751602697) (lf 3227973) (lf 9002758786880050085908) (lf 2751602697)) (node (lf 10773348921001831055364) (lf 981897981551394894) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16107815056) (lf 100062001020972) (lf 16107815056) (lf 16107815056)) (node (lf 2105585) (lf 1044926379995160614) (lf 2105585) (lf 2105585))) (node (node (lf 10035172900632860393480) (lf 3482023) (lf 972886382169604132) (lf 10035172900632860393480)) (node (lf 11142112669538808283150) (lf 79171280338960) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 138003407855819) (lf 1116992771199696950) (lf 138003407855819) (lf 138003407855819)) (node (lf 136905641238713) (lf 1098989367538212938) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14429905047) (lf 1135014318682636312) (lf 8117477213021594533930) (lf 14429905047)) (node (lf 1515577) (lf 1116976278525444120) (lf 1515577) (lf 1515577)) (node (lf 1892515) (lf 1117024657037197396) (lf 1892515) (lf 1892515)) (node (lf 2105591) (lf 8560036922513145774088) (lf 2105591) (lf 2105591))) (node (node (lf 10805813389) (lf 136350381572140) (lf 8707854105766852788298) (lf 10805813389)) (node (lf 1441222253865320480) (lf 113254932512808) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16846266603) (lf 990868890211549196) (lf 16846266603) (lf 16846266603)) (node (lf 3490073) (lf 6567788564747913576460) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204363) (lf 3375401) (lf 8560090967907697573900) (lf 1204363)) (node (lf 1319067) (lf 1135014320159031342) (lf 1319067) (lf 1319067)) (node (lf 8486466157489704943750) (lf 963870381587218472) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 139104396091627) (lf 945837291984273428) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624254603) (lf 3440975) (lf 8707773011286746021908) (lf 13624254603)) (node (lf 819750800901554310) (lf 138551552344160) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 64327672045651) (lf 136347495530540) (lf 64327672045651) (lf 64327672045651)) (node (lf 13724936103172250681428) (lf 909832140035276850) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 3422740499) (lf 3416479) (lf 7453250308979743342630) (lf 3422740499)) (node (lf 1466419) (lf 783709901133545496) (lf 1466419) (lf 1466419)) (node (lf 53332555767885) (lf 1116998268757835840) (lf 53332555767885) (lf 53332555767885)) (node (lf 16980599019) (lf 1044957723861254236) (lf 16980599019) (lf 16980599019))) (node (node (lf 119309428007061) (lf 13086588968) (lf 8707809056576439468082) (lf 119309428007061)) (node (lf 136901614297241) (lf 85767544471580) (lf 136901614297241) (lf 136901614297241)) (node (lf 15638241445) (lf 747672311309844488) (lf 15638241445) (lf 15638241445)) (node (lf 8658034753) (lf 8707691939896383438856) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9463472261) (lf 3195187) (lf 8707773006888699510796) (lf 9463472261)) (node (lf 6509830173) (lf 878307492936286266) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 1116998268757737512) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 891817740586237988) (lf 16175194343) (lf 16175194343))) (node (node (lf 81000833945388945089052676) (lf 3473755) (lf 9003074038853966594068) (lf 81000833945388945089052676)) (node (lf 10920940896786378440712) (lf 819734300642836496) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 135804250415303) (lf 6863008546213539004462) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712130791) (lf 990893079467360312) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980732527781374738436) (lf 878297594512916496) (lf 972886382303821862) (lf 83418980732527781374738436)) (node (lf 2007219) (lf 7084369463003828371480) (lf 2007219) (lf 2007219)) (node (lf 16913244316) (lf 113255335444556) (lf 16913244316) (lf 16913244316)) (node (lf 14020088513050675347548) (lf 7453115184498247565320) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 6107389979) (lf 13087014952) (lf 8560199078488010473528) (lf 6107389979)) (node (lf 16845856923) (lf 864776895999770652) (lf 16845856923) (lf 16845856923)) (node (lf 16040911015) (lf 990866691188293640) (lf 16040911015) (lf 16040911015)) (node (lf 3285391) (lf 8560280116893024223240) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 6789140490831622602772) (lf 11208351879)) (node (lf 352291) (lf 1116999922857476160) (lf 352291) (lf 352291)) (node (lf 12322920488879339945998) (lf 1135039055815114792) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194349) (lf 860280998456541222) (lf 16175194349) (lf 16175194349))) (node (node (lf 5301985295) (lf 3309923) (lf 9002776810074652622884) (lf 5301985295)) (node (lf 1053944578863022218) (lf 7084369458605781860368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16644776088) (lf 1135002771931168814) (lf 16644776088) (lf 16644776088)) (node (lf 13872528070710259515448) (lf 1062958370959122502) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 3691192343) (lf 783715955561054232) (lf 7453313361573549899818) (lf 3691192343)) (node (lf 65424633258023) (lf 9150449835259330035736) (lf 65424633258023) (lf 65424633258023)) (node (lf 876647) (lf 1117024657037197388) (lf 876647) (lf 876647)) (node (lf 16980484317) (lf 7305649318299359805448) (lf 16980484317) (lf 16980484317))) (node (node (lf 10478164982626875817996) (lf 113262784528428) (lf 1044953874094161990) (lf 10478164982626875817996)) (node (lf 532543) (lf 1134992876326518812) (lf 532543) (lf 532543)) (node (lf 131957033582820) (lf 860285394758287372) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440913) (lf 6125057699778824273932) (lf 3440913) (lf 3440913)))) (node (node (node (lf 684626317392527492) (lf 3162439) (lf 8560054943508725055508) (lf 684626317392527492)) (node (lf 30239724216359) (lf 1135020368882270286) (lf 30239724216359) (lf 30239724216359)) (node (lf 1728595) (lf 102259682132012) (lf 1728595) (lf 1728595)) (node (lf 7986896947) (lf 1098969576328912934) (lf 7986896947) (lf 7986896947))) (node (node (lf 1224996691971768328) (lf 3228021) (lf 8560199067492894195748) (lf 1224996691971768328)) (node (lf 11745452199) (lf 702645107706527768) (lf 11745452199) (lf 11745452199)) (node (lf 9224371956933029675210) (lf 1080963973644025910) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141303956054201) (lf 990907373118521426) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 31337759285257) (lf 107212853051420) (lf 8707809052178392956970) (lf 31337759285257)) (node (lf 31339772715033) (lf 9298275989428408090648) (lf 31339772715033) (lf 31339772715033)) (node (lf 1990851) (lf 9298276023513268551766) (lf 1990851) (lf 1990851)) (node (lf 2056439) (lf 7305676339897124077576) (lf 2056439) (lf 2056439))) (node (node (lf 121506572181645) (lf 878301994572759086) (lf 1098997070428012626) (lf 121506572181645)) (node (lf 2105537) (lf 6442811432) (lf 2105537) (lf 2105537)) (node (lf 16040943787) (lf 1062926485121916940) (lf 16040943787) (lf 16040943787)) (node (lf 3440925) (lf 972868788372684812) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 155659) (lf 3473695) (lf 7305676342096147333132) (lf 155659)) (node (lf 270359) (lf 927848737299611694) (lf 9003056058540317540434) (lf 270359)) (node (lf 1459221260487196676) (lf 864786790262095912) (lf 1459221260487196676) (lf 1459221260487196676)) (node (lf 1941613) (lf 738671709124853780) (lf 1941613) (lf 1941613))) (node (node (lf 83572548509828) (lf 3490121) (lf 7305739396888977145876) (lf 83572548509828)) (node (lf 30239724199943) (lf 136352529055828) (lf 30239724199943) (lf 30239724199943)) (node (lf 12470404365078758055954) (lf 927847081589604396) (lf 12470404365078758055954) (lf 12470404365078758055954)) (node (lf 16443662515) (lf 118760074985514) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731940489) (lf 3375481) (lf 990910676283916324) (lf 9731940489)) (node (lf 8781505959233624260750) (lf 8855139800492854706200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1810525) (lf 9150449853951027707962) (lf 1810525) (lf 1810525)) (node (lf 9187586568371679461560) (lf 120960776134748) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10330428900450345598984) (lf 837759151358033948) (lf 8707854088174666743850) (lf 10330428900450345598984)) (node (lf 66524816023577) (lf 85767007567900) (lf 66524816023577) (lf 66524816023577)) (node (lf 7852597349) (lf 105012756471820) (lf 7852597349) (lf 7852597349)) (node (lf 2023615) (lf 6789203534629336137736) (lf 2023615) (lf 2023615)))) (node (node (node (lf 7158066364012550996100) (lf 3162411) (lf 972878683977482252) (lf 7158066364012550996100)) (node (lf 1269903) (lf 927841589735833654) (lf 1269903) (lf 1269903)) (node (lf 180326886850568) (lf 864793387331960872) (lf 180326886850568) (lf 180326886850568)) (node (lf 138554573168874) (lf 1044940126843371540) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13624500363) (lf 3227987) (lf 8707809040083765051412) (lf 13624500363)) (node (lf 31338833174565) (lf 684626313297985552) (lf 31338833174565) (lf 31338833174565)) (node (lf 7852499029) (lf 131948912214060) (lf 7852499029) (lf 7852499029)) (node (lf 16712114419) (lf 1044932977064927282) (lf 16712114419) (lf 16712114419))) (node (node (lf 10403094675) (lf 3383707) (lf 7305712385186817523750) (lf 10403094675)) (node (lf 11289920813158002606098) (lf 83568521216024) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 68725987057693) (lf 1080969471202066496) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 1062977070374420584) (lf 16846250203) (lf 16846250203))) (node (node (lf 6789122479188201341064) (lf 107214866432040) (lf 8707908135768241799218) (lf 6789122479188201341064)) (node (lf 1116998273120780440) (lf 1116978477548273692) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1892455) (lf 860288693024784392) (lf 1892455) (lf 1892455)) (node (lf 17249050865) (lf 8560181037701221892104) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 11074183301) (lf 3408183) (lf 990910674673303564) (lf 11074183301)) (node (lf 6509830161) (lf 927847087293972544) (lf 6509830161) (lf 6509830161)) (node (lf 7315497035) (lf 136347495530536) (lf 7315497035) (lf 7315497035)) (node (lf 16040911023) (lf 118760074936356) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 3277149) (lf 8117315080136474017828) (lf 702640716170477700)) (node (lf 58827831877675) (lf 1080943082922639376) (lf 58827831877675) (lf 58827831877675)) (node (lf 9076798002144061571270) (lf 837765193303277614) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 1098979471933562936) (lf 16577781975) (lf 16577781975))) (node (node (lf 86321931657363) (lf 878307490117713936) (lf 1044953871946678310) (lf 86321931657363)) (node (lf 1515669) (lf 9150404799263056248856) (lf 1515669) (lf 1515669)) (node (lf 1827035) (lf 131948912214092) (lf 1827035) (lf 1827035)) (node (lf 139105067180253) (lf 6789068426640514777096) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627475) (lf 138549404860456) (lf 9002956965054864048184) (lf 12550627475)) (node (lf 12953542813) (lf 9298023790048298139676) (lf 12953542813) (lf 12953542813)) (node (lf 1908841) (lf 1062924286098661384) (lf 1908841) (lf 1908841)) (node (lf 3178761) (lf 6051198665889813790732) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7305658333200028598407) (lf 3440961) (lf 8707601874500905631764) (lf 7305658333200028598407)) (node (lf 1466531) (lf 119859854393420) (lf 1466531) (lf 1466531)) (node (lf 16040714439) (lf 95663149137964) (lf 16040714439) (lf 16040714439)) (node (lf 16175177961) (lf 909818390569893926) (lf 16175177961) (lf 16175177961))) (node (node (lf 13892706443) (lf 3309933) (lf 7453313358275015016484) (lf 13892706443)) (node (lf 59926403915789) (lf 864770298393133072) (lf 59926403915789) (lf 59926403915789)) (node (lf 104576584825608357357895706) (lf 864791189650931766) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775554777) (lf 990902975072010314) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10268893319) (lf 89620398833688) (lf 8707691958588081111082) (lf 10268893319)) (node (lf 135802102669463) (lf 1116976278525280280) (lf 135802102669463) (lf 135802102669463)) (node (lf 1925349) (lf 9298276019115222040654) (lf 1925349) (lf 1925349)) (node (lf 1007735) (lf 8707601867903835865096) (lf 1007735) (lf 1007735))) (node (node (lf 121506572230805) (lf 119857706909740) (lf 8707908146763358076998) (lf 121506572230805)) (node (lf 1564859) (lf 9150666010240467468316) (lf 1564859) (lf 1564859)) (node (lf 7449976939) (lf 909832137485139980) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 7748371178268217606156) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 8560054939110678544396) (lf 1204357)) (node (lf 221199) (lf 981891932828155950) (lf 1062977069904658536) (lf 221199)) (node (lf 12027736550504854511622) (lf 1080959575597105192) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 68726792429613) (lf 860285395295158292) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 5033271307) (lf 3260747) (lf 8117396136133673811988) (lf 5033271307)) (node (lf 88858040197222780681601030) (lf 119859854442586) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 133605361377491) (lf 105559559241772) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 1044957720505810986) (lf 16846315699) (lf 16846315699))) (node (node (lf 10805715081) (lf 3473785) (lf 8560280132286187012132) (lf 10805715081)) (node (lf 16174817425) (lf 864774695634141208) (lf 16174817425) (lf 16174817425)) (node (lf 53332555816989) (lf 1080966172667281466) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615707) (lf 127558315868264) (lf 8389615707) (lf 8389615707))) (node (node (lf 101715094462601) (lf 963877533110681628) (lf 8117396152626348228658) (lf 101715094462601)) (node (lf 11511308765289750265880) (lf 1116978477548240924) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 893029) (lf 860264503768612872) (lf 893029) (lf 893029)) (node (lf 2105473) (lf 9002812823478508863496) (lf 2105473) (lf 2105473)))) (node (node (node (lf 73733) (lf 3391789) (lf 9002839847275296391180) (lf 73733)) (node (lf 1564823) (lf 100066497658934) (lf 1564823) (lf 1564823)) (node (lf 12175256455500821782538) (lf 1080966172666970152) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 7584211023) (lf 1062930883168428052) (lf 7584211023) (lf 7584211023))) (node (node (lf 24740957888523) (lf 3359063) (lf 1062968269248233492) (lf 24740957888523)) (node (lf 57728185999399) (lf 702640709391581200) (lf 57728185999399) (lf 57728185999399)) (node (lf 1761367) (lf 119853210615852) (lf 1761367) (lf 1761367)) (node (lf 1135043461982863588) (lf 891813887665029176) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 14161207443) (lf 13086556195) (lf 7305739406784581795878) (lf 14161207443)) (node (lf 16308953267) (lf 1116976278525018136) (lf 16308953267) (lf 16308953267)) (node (lf 68725718491165) (lf 8855419045659984740416) (lf 68725718491165) (lf 68725718491165)) (node (lf 2072701) (lf 1099008064269221996) (lf 2072701) (lf 2072701))) (node (node (lf 7969822190145161576584) (lf 13086851112) (lf 972886383511781432) (lf 7969822190145161576584)) (node (lf 11585104751532957909018) (lf 9297942725255005323292) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7986798631) (lf 909832137216704520) (lf 7986798631) (lf 7986798631)) (node (lf 17248952513) (lf 8707773004689676255240) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2617368583) (lf 3211577) (lf 8560280119092047478796) (lf 2617368583)) (node (lf 12953329821) (lf 963877535526600768) (lf 12953329821) (lf 12953329821)) (node (lf 59928551710733) (lf 131948912214056) (lf 59928551710733) (lf 59928551710733)) (node (lf 13577380161132323242088) (lf 1044940127917113380) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 85771370446980) (lf 3440993) (lf 6789167521225479897124) (lf 85771370446980)) (node (lf 90068884478223274941366282) (lf 864770297587662864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 9076798001593970114710) (lf 864786791604420654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 118760544919622) (lf 2039929) (lf 2039929))) (node (node (lf 10537345173) (lf 107212048171024) (lf 9003001991155533185062) (lf 10537345173)) (node (lf 2007205) (lf 837753100017549336) (lf 2007205) (lf 2007205)) (node (lf 1585320401457348640) (lf 117654187327564) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 17249050869) (lf 8117233999950018412552) (lf 17249050869) (lf 17249050869))) (node (node (lf 14698373275) (lf 100066497314860) (lf 1098997068683182136) (lf 14698373275)) (node (lf 16980074653) (lf 85768350040092) (lf 16980074653) (lf 16980074653)) (node (lf 7584161833) (lf 666609717040283660) (lf 7584161833) (lf 7584161833)) (node (lf 3178765) (lf 7453151215494289850380) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2751537157) (lf 3547567) (lf 7748380189865518874644) (lf 2751537157)) (node (lf 10773096719422698307588) (lf 138551552344140) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 16174932113) (lf 864791188308672556) (lf 16174932113) (lf 16174932113)) (node (lf 1974509) (lf 990896932522786854) (lf 1974509) (lf 1974509))) (node (node (lf 7600842263877932630150) (lf 3408241) (lf 8560118002699601379364) (lf 7600842263877932630150)) (node (lf 1433647) (lf 9298023783451228373008) (lf 1433647) (lf 1433647)) (node (lf 138003542139083) (lf 9298023804341949300790) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956283625) (lf 1062960569982378058) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14429642899) (lf 89620398997528) (lf 8707755008982864412714) (lf 14429642899)) (node (lf 9076653869361651925142) (lf 1080947480969510936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1925351) (lf 131948912312404) (lf 1925351) (lf 1925351)) (node (lf 909407) (lf 7305658325498614562824) (lf 909407) (lf 909407))) (node (node (lf 88521223348365) (lf 131948911886371) (lf 1044953874362597450) (lf 88521223348365)) (node (lf 1441187619047669792) (lf 102258474057768) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 8255266859) (lf 118760074739724) (lf 8255266859) (lf 8255266859)) (node (lf 3408153) (lf 8707601870102859120652) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1204359) (lf 3326245) (lf 7305712370893166362636) (lf 1204359)) (node (lf 516111) (lf 1080971124630487086) (lf 9003056064037875679324) (lf 516111)) (node (lf 963883583311200390) (lf 864791188308672552) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 110016824881924623630434348) (lf 909832138022010900) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 9597722763) (lf 3457357) (lf 8117459186528457113620) (lf 9597722763)) (node (lf 100617059360903) (lf 131954482479200) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089990970752647314) (lf 5637767212) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867123) (lf 860288695843356722) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1204243) (lf 3219847) (lf 9003056033251550101540) (lf 1204243)) (node (lf 131954281660560) (lf 1080947480969150488) (lf 131954281660560) (lf 131954281660560)) (node (lf 68725718605901) (lf 105558754033728) (lf 68725718605901) (lf 68725718605901)) (node (lf 8255266875) (lf 134154915053663) (lf 8255266875) (lf 8255266875))) (node (node (lf 119307817394325) (lf 1135014318951071772) (lf 9002902918560800620594) (lf 119307817394325)) (node (lf 16711622839) (lf 864776894657429532) (lf 16711622839) (lf 16711622839)) (node (lf 827429) (lf 860277697908342792) (lf 827429) (lf 827429)) (node (lf 8658067521) (lf 972878683709046792) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 2483200005) (lf 3457327) (lf 972888579582279692) (lf 2483200005)) (node (lf 2214830105) (lf 1116992774085738550) (lf 2214830105) (lf 2214830105)) (node (lf 129207314800843) (lf 105558753935400) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449927727) (lf 860280998322323492) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217707533) (lf 3490135) (lf 9003001981259928535060) (lf 42334217707533)) (node (lf 57727112224777) (lf 702640712344371216) (lf 57727112224777) (lf 57727112224777)) (node (lf 119311441748167) (lf 138546787385388) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798647) (lf 118759604609080) (lf 7986798647) (lf 7986798647))) (node (node (lf 1220629) (lf 107212047712272) (lf 8560118003799113007142) (lf 1220629)) (node (lf 16443187379) (lf 783709903683698712) (lf 16443187379) (lf 16443187379)) (node (lf 16913244378) (lf 9150666030031676768320) (lf 16913244378) (lf 16913244378)) (node (lf 14020102025499227619436) (lf 6272523563778688778248) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 6107144219) (lf 117660831105064) (lf 9002902921859335503928) (lf 6107144219)) (node (lf 16845856947) (lf 837755297698627612) (lf 16845856947) (lf 16845856947)) (node (lf 15638257863) (lf 118760074706952) (lf 15638257863) (lf 15638257863)) (node (lf 3219847) (lf 1044953869933412360) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10134560903) (lf 3359035) (lf 9003056020057410568204) (lf 10134560903)) (node (lf 864779649611399312) (lf 1080969474624847936) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 59929625468941) (lf 136347495694376) (lf 59929625468941) (lf 59929625468941)) (node (lf 1657395039200723048) (lf 1062939679261450276) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 5301739535) (lf 3539297) (lf 972870989006585892) (lf 5301739535)) (node (lf 837765199679471754) (lf 1080943082922672144) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 136354006220952) (lf 1080959575597350958) (lf 136354006220952) (lf 136354006220952)) (node (lf 66528306077753) (lf 1044943978019749958) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1237015) (lf 107212584583192) (lf 8560090984400371990570) (lf 1237015)) (node (lf 1499191) (lf 864774696976515096) (lf 1499191) (lf 1499191)) (node (lf 843877) (lf 131948912312396) (lf 843877) (lf 843877)) (node (lf 139104664527069) (lf 6125057697579801018376) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143888187405) (lf 5100634147) (lf 8707908139066776682552) (lf 18143888187405)) (node (lf 2072733) (lf 927827291588378652) (lf 2072733) (lf 2072733)) (node (lf 136905372803301) (lf 747674510333100044) (lf 136905372803301) (lf 136905372803301)) (node (lf 3326221) (lf 8559955859918876213260) (lf 3326221) (lf 3326221)))) (node (node (node (lf 2751668233) (lf 3260741) (lf 6789167512429386874900) (lf 2751668233)) (node (lf 10773348923200854310916) (lf 113260637192270) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 16107815056) (lf 1080963973643681836) (lf 16107815056) (lf 16107815056)) (node (lf 1990771) (lf 1062954526560845862) (lf 1990771) (lf 1990771))) (node (node (lf 1224988445433233416) (lf 3506545) (lf 8560181053094384680996) (lf 1224988445433233416)) (node (lf 11142328850567594852390) (lf 1116971880478933008) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 120410684874907) (lf 1135007169977614390) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641107641) (lf 118761350226002) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 7896026202252887867526) (lf 89620666974236) (lf 8560199070791429079082) (lf 7896026202252887867526)) (node (lf 35737953558569) (lf 1134990677303361560) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 1135039055815114836) (lf 1990891) (lf 1990891)) (node (lf 2105583) (lf 8707610875103090622472) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 138549404860460) (lf 8707908148962381332554) (lf 121506840682637)) (node (lf 1581241) (lf 5637505064) (lf 1581241) (lf 1581241)) (node (lf 15906726091) (lf 1044940126306500620) (lf 15906726091) (lf 15906726091)) (node (lf 3522841) (lf 6789149493632830849036) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1335435) (lf 3424553) (lf 9002812825677532119052) (lf 1335435)) (node (lf 1319063) (lf 837769597188259894) (lf 1319063) (lf 1319063)) (node (lf 860231) (lf 100062001020968) (lf 860231) (lf 860231)) (node (lf 139104396091621) (lf 118760074805268) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11476787339) (lf 3457359) (lf 9002920916466635718676) (lf 11476787339)) (node (lf 1035927981531652258) (lf 1117024662070427760) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132995624981) (lf 138546787221548) (lf 51132995624981) (lf 51132995624981)) (node (lf 13724918087124272316500) (lf 118760075051058) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 3422773267) (lf 3441021) (lf 972870989140803622) (lf 3422773267)) (node (lf 32439284424723) (lf 819738698689380376) (lf 32439284424723) (lf 32439284424723)) (node (lf 68725987057749) (lf 1135012667535753280) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599003) (lf 1062970471157170268) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349897) (lf 95668450738216) (lf 1044953872751984690) (lf 101715631349897)) (node (lf 12953526425) (lf 963856087935975452) (lf 12953526425) (lf 12953526425)) (node (lf 16443613413) (lf 860280996443275272) (lf 16443613413) (lf 16443613413)) (node (lf 8657969249) (lf 9002839845076273135624) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 10000343173) (lf 3277107) (lf 9002920912068589207564) (lf 10000343173)) (node (lf 2214797329) (lf 107214866579514) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 1135012667535654952) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 891802892548751396) (lf 16175194319) (lf 16175194319))) (node (node (lf 81000834017446539126980612) (lf 3490139) (lf 6272640672762163413028) (lf 81000834017446539126980612)) (node (lf 10920940896786378424328) (lf 864770297587630096) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 119311441649815) (lf 7084369475098456277038) (lf 119311441649815) (lf 119311441649815)) (node (lf 16712130775) (lf 1044940129259290680) (lf 16712130775) (lf 16712130775))) (node (node (lf 10182981046451145187346) (lf 819744752043212816) (lf 8560181054193896308774) (lf 10182981046451145187346)) (node (lf 12013838485) (lf 819738700165857304) (lf 12013838485) (lf 12013838485)) (node (lf 794719) (lf 113256140750924) (lf 794719) (lf 794719)) (node (lf 14020102025498824900700) (lf 972854494452875272) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 10537361555) (lf 131948911853603) (lf 8707773031077955321912) (lf 10537361555)) (node (lf 102816351084699) (lf 8043645193033766928412) (lf 102816351084699) (lf 102816351084699)) (node (lf 16577781959) (lf 1004423672310235144) (lf 16577781959) (lf 16577781959)) (node (lf 3293443) (lf 8707854069482969071624) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13355835527) (lf 3522875) (lf 7748371182666264117268) (lf 13355835527)) (node (lf 417827) (lf 1135014321366990912) (lf 417827) (lf 417827)) (node (lf 12322920488879339913230) (lf 1135043453861691432) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194349) (lf 860285396503117862) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956871) (lf 3342691) (lf 6789203550022498926628) (lf 9731956871)) (node (lf 8633913991695749628042) (lf 819734302656217104) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1794139) (lf 7084387493895012302902) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 1098987168514957382) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 5838675991) (lf 878297595049787416) (lf 7748461266753439596586) (lf 5838675991)) (node (lf 93696104730989123407855638) (lf 9298023787849274884120) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942183) (lf 1135039055815114828) (lf 942183) (lf 942183)) (node (lf 9445872513900345131228) (lf 7453223270889304653832) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10478164980977407000588) (lf 10939433004) (lf 1062968272603676742) (lf 10478164980977407000588)) (node (lf 516155) (lf 981870487116922908) (lf 516155) (lf 516155)) (node (lf 136355080093924) (lf 860288693293219852) (lf 136355080093924) (lf 136355080093924)) (node (lf 3457297) (lf 6272631652368769122316) (lf 3457297) (lf 3457297)))) (node (node (node (lf 684626317392527492) (lf 3211591) (lf 8707628896098669903892) (lf 684626317392527492)) (node (lf 25841275035655) (lf 119859854393428) (lf 25841275035655) (lf 25841275035655)) (node (lf 50033618231379) (lf 102260219002924) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 860285396771553322) (lf 7718199347) (lf 7718199347))) (node (node (lf 79724190736521) (lf 3277173) (lf 8707773020082839044132) (lf 79724190736521)) (node (lf 11745452175) (lf 7084252369413516525592) (lf 11745452175) (lf 11745452175)) (node (lf 8191345281055680184474) (lf 1116992771199860790) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136904835801273) (lf 1044950569250971730) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 84626873552489231146975240) (lf 783715955829489692) (lf 1044953872215113770) (lf 84626873552489231146975240)) (node (lf 66524279136297) (lf 85764860084252) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990819) (lf 1135026961187078234) (lf 1990819) (lf 1990819)) (node (lf 2056431) (lf 7453250292487068925960) (lf 2056431) (lf 2056431))) (node (node (lf 14832345237) (lf 837765199141748782) (lf 8560280157574954451026) (lf 14832345237)) (node (lf 1630403) (lf 131948911886376) (lf 1630403) (lf 1630403)) (node (lf 16846250187) (lf 1062972117002059788) (lf 16846250187) (lf 16846250187)) (node (lf 3473693) (lf 8560036924712169029644) (lf 3473693) (lf 3473693)))))))
set_option maxRecDepth 524288 in
private def p34176 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x47248e0812b24f1497639a84570c3103fe93d925d239a4a1407f52798ad615a42509278a50b4a14813845323924a2e33792878eba189a942c00d013a041c8dc80d1088a08048e4527b84e603fa938c75d07b1497694280fe8fcf1cd425586a08f7b15b42b382e325291ee612c803324f504462f4861481ff03fc08891cf0ad6159c938880d0f6a228c3dc803d007e409c846844908a612b48dc91c924ba11023dcd27110261ef43f380ff0f7243ac01d92870222473c2b6856b0aca009c08b928b211a12b40a0841f02f246bc03f841902121184813844923714a2e08b880d0f6a228c08891cf025204ac8c691c10cf6128424484af253949c63dc90eb00760964943858304ea09dc938916105c2409c93ac03d24e903fe3dc90eb007609649438111239e160c07f803d007e409c846926510f21f0440a926104ea0b84938916081ff1ee4875803b04b24a1c08891cf0b0615b42b5802711ca21dc43c87bd0f821f9c40a928b00764a6408b8eb51d720b8481380ff020e423406384ad03a6050a94cc25904ed1ee6943856d0ad6010401385a1239a04448e785832532409c22a803525361ee4472d265080e4234250812b23811ee62d091cd08aa15b42b58041004e045c8e785830ace21c443a87b50f7220ec4728339231a097c33d832907520b748b0929f8bd60b9430a529d8ad6159420f841b235d4a6e943856d0ad60104013864b022601f418d81492466094c0d55299a50e15b42b58041004e0424063807d029648cc94bc24b03554a5616e916081ff04140fd812501fe031a949c0c703c607bc11a529180ae01540058105251f0ee411a528d90ea4a2648288e4820b07d408280c6a50f016c20f91aea4eb041c0654827a4ea209a088d2870b4643ac01d82590b3e47342c1856b0aca107c21291af1f2e016c20c845b08c246e422385e902224a24945d16104ea49c62b68565055649c2944c5e9012a0b8c21892211112173c3da88e30c294a1e2cf91cd250b09cc941c44708aa46e404e902682234a0c846859b239615b42b585651d6a3ae420f8425235e3e5c02d8419007e11a40138125032a044403f5283902a1f0443c880d0f6a22242d190eb0076166c8e585830ad615a42b28eb51d724a0c8dc8447080e128c20f8425238246bc7cb805b0832106c261845b08d210c4216808f09be409c24b803d021204cc03f80c9049608d2941c59b239615ac2b2841f084a46bc7cb846100b6106293fd0eb05ce00cc8e782590b0609dc22a85830ad615a440688150f6a1f044448879080e499425384a1211a47248e0812b092e137c27491b9011e49f62f48432a4f70b9c13b52738d9605d41b74273a4f646e4053809d22c2409c13982e505c247342d090ea84e749ec8dc927310f21f0440a88750f721f4404e902724fe160c0448273017d49ee93f858324f621e43e0881524fa005400684251f2e4a060898080a4ff3ad475c8035007200bc813908d1f2e49a604c9268a4f7160c2b280890042005493d91cf0b3e166c2d191cd239643ac2f4841f24de46bc20c845b086222243da880d11c648842e78614a4f7160c20385690042007475a8eb924ca129c250908d2392470424b81cd24fe46bc210927b1f2e49a4813527f804215a400e8497039a137c24a85830aca022400a800d1d6a3ae420c84c308b6039c11a842f03e622240aa87b5032a20347cb842524fb472c2ce859921d6473412c926f04ed49ee26f8089083e10848e58f9724da16742cc80f121d6473493785e9017e495c21952738b0615a4010801d013a409c01a840724e646bc20f91cb0b36473c25384a1239249e68e084e9092d49ce2b28021002a49ca93bc88924eb24544385271a2660bf41504273813a409c01a80a722c209742b28021002a49c413990eb0b3a472c20f91af24e7118420c527181e20054006807501023e5a937c2e305ce458404d9026a4db00540068080a4d7222448a880ca4d300540068097021201fc933c195031608d2932c593007212b42035263894a046c0a152618b2a09da92fc6cb02ea132a92ec4df09d2470433c811b09151f6e39c80fb123624743ed525b9026496647587e6a4af222448a87cea4ab1b94377878ca4a7057c35981870dc249463fa88d51221021e04d80c6810b021c0058084a49f1764926c6e90df21e32924c4012491186e2dc836300c20a8a30bc61b0ab2185a925c5e908961862924c603014e10fa923c34f068a4252922c2fd05b5049609381250469490e2a5864908d949060b48395034d48fe48a888890fb1ed443e489791ea225a470c915104d21560b582348f8b1f1442a48a98f7a22a23dbc7b711c148f633385dc907f1ef441f487f8f6e21fa41ec59d04f1206e40d8917107948ee30c8889122a238a91cc917103548de33985dc91231f0444848299036245c414427984c209e240cc915103148d607e87df91a218ae47a87de818b0934062820282df05bc0b980268c4f18ac2b3862682db05c40b68026a467059c0b28026a4631c7c0e28500a45f035407d522d80ca0a8a10bc217041e1c441d8873b2457215c493891887eb0f741fa5229816603ca913c453089246ea912c1c1038a11028dfc44908aa46fa911c4a70936471a7d1c41f084a3e8a910c25904e5487e02e80610469482e90f904b08a6482a90fc45508a2411a90ec24907e5) (ReplayFast.packedGroup 6 0x12ce2a184b2896b150c25a445f8a8a117a9a2c53f0aa1153629f854c8a9f14fc2a7533584ca4cd2994c24926514bf613192fc99db0994676530588064c129a1c2470aa548763d1921ca5a717c496952a988024aa2955c40125554abe34892aea4df100493747b98b221ee294ac401252948c629a9230860f0fac183446d8a9611b216bc26505ad0b6e13282da85b3099416c44fd8a8e13f2221c401088510f6200843c8877100421d436d87d20db21b8c3e906e10dce1f483728923100c24843c387ce0f0a151c26305450a7e131829e854b098c15242dd84ca0b7224cc4030931124e2018492853b098c14e441b87fe106a267c549099d13362a484cc89971524265436b87d20daa1b7c3e906dd0cc6133833085bf099416f441987fe106220ac3ff0829105e1ff8416887f100421f44418802110224bc403092d131e2a484c68993152426445058a8e1412280c5470a0113fe2a384fe8a07151c281522588024892995c39d26554d062d0918ca5f7100c97d52e584ca4b9292fc54924bd49ce1f492728c37098c30d533f864e4ad40a1533d919e1fc648687f08543170c150533b8a3e4c6240fc90d103d22de46a88b690932434424533980ba08d299bc69f20eb21e4480506fa0de41d299ac2ff013e0b6a999c7e912014cc62e085b90e0503a607480e5004d4cbe009856b04f14cb62b9801b25354cae1f486c102d20dba994c53f0f461542850c4a1095a4282837c4a1095a41ba993c52126314c96130804125fa159413c532384c216e441e800b05454c860da81daa63f1e6c2a1931708fe22e445d8927123a232c4588551040e12ca98ec5990bbd4c6e11e88d703b6200e4378802a63309249835317837a1c6423f84e4a62b09440d345558a7e1552989c5b90bbd4c4631e863b0b014c3e1f4816906d52cf6467890b921a242a586cb3d261e2c3c1bd8b0ca61f0e1c1c08c16967b0e241bf838516794c3602c930b807e01f2984c2fd05b1480e2d08278a28b0c143318312a07f111c22a903e96bb42dc25192028eeb1dd43be875e968f2d745a35075a0ea128c8a253078a7e1e8c2a891cf07e933b620086030b01308e10e8225034d20b62f5808d0ac60b3c46f886110592d765ae838306f2308a5aecc3d06fa33b25a3cb4716320ddc5ae53058256125a981c013003601f2980d2f925f94bfe00b807ca5fb016415152fb8a8e152424852f98b8216f43c6432784be0c9a97bc24b034d1256201812b09294bd697a905f0936418a97ac4a9094644023e0c7a70f814bce20184948f9b23243e652f184a206ba977c9b112d20e0c52452ed807e066c04152eb87fe16dc20c52e984c616e414f52e781aa0bea972c603014e0b72166c25d011a0b32971c25d011a0b42967c2e5259d4b86212842123b94b7e813817d1fa540e681c92df088e414296fc445207340f42289038a5bb23843e752db8efa1dcc3844d539aa6357c2868d56a5b31e4c39c52d7806a4b4296ac21d044a06a2969c25d012a0b42968c58f080d4b3e22a858f0bd60974046803505a2209c2034879919221e2966c21d044a06ba3f4c8c90fd119c633886630f194b2e1c4869ea59321ec3f5c8610fd53ec67d884a11f814b1e22884531e894b1696284ab093e3ed2962cfb1094a3f02961c56f0ae21cb2960c5670ad21cb2916c5c324594afe2cc85b901a14af648d891d11dd4aee318860b0ca94ae63cb83f28aa714fc3cf8552a56f16442f5825d011a1ee416788e110194ad641d87e4a56703443d2878c883b0ffc2a5854908391bee37586fb0f194ac604a82ce9077245441d41b18362182c3068d5a836332643048cb6835b06b410f81b0a55f04d424c435f87c20d7a90ec3dd24394ab61ff805f01da1072150c26300ca0c1415052ab813a10f2954c1c5038210f2953c54902de009c0df82349063249c41852a5919a1fee48e87faa53b094c0b581ae8e371ad447240d18e3a1c6c2c040cd819a0034068529b84c60a8294ac09d087d48b6131922ca52317fc21f843b003e1c8c2c05283841e03e293fc1b709cd49e63188656a4df027422052458b3217dc31251cf90d6234e46a88d2a39316748c6c04504f123961f0827d0c620bec1098360911305a41298399035d1f261f387290f8318ec3c647bd8a8e0f9c395878c8f6b12b408c81428b070e0c1be8ce484ef162c13a4273901e245c3e441058212020207fc58301fe472c2ce90eb04b200ec139827701fe472c2ce90eb0b3247342cd8273253649fc813856d0ad6159c75a8eb905c649bc92287bd22c244cc16d83b905520bfc7cb803d020a4a440838235246601f2139c0ff239616742cd8599239a49fc81391c901fe472c2cd91cf102a1f0443c9283231a19ec40687b5111220ec2ce8599239a43ac01d82590b0615b42b585690ace101c4728273094249e48e091b9092e17a426f8433000e0254194916107520b72941c0ff239616742cd8599239a49fc813929d2393111c22891b92392080494180ff239616742cd8599239a49fc81392951f2e4a8e01e92a18212032294ec0ff2396166c8e792650676423294ac56b0ace108494a91aea53703fc8e5859d21d600ec12c858304e903fe07f84251f2d49162b6856705c649bc92291608e171c843c647078e161dd4383529588c210fa942c7a70ebd49ee9448810a4f312b425384a1211a)) (q (ReplayFast.packedGroup 6 0x1f7c07c4807900e03e2a24c24727a34f4407d5447807a031aa22c073030d510e30082dca88308f4948543f8e1e1ceaa1ed42d03b54b6628f92d8a877227c46854398a3e090ca19543782ea133296cd2d9263e4d0aa1ac16b099950ae28f942aa8674d14a18d31f0e71085e1618216a6931e549a453e18806100427f52b78f2608e430580b3256d22769f0889ca85f05a40d3806901f54d6e9ad80faa6a303ec9a881daa85b200442e53b7836a1c449db81dca857182c9c7527f91a21da493f480390061ce2272c1b709c950a640f82bca84f02fca12c7d710f5508e3b4873aa84300fc9808026a83f4c7c9a2541d8fe2219c1f9541b8b7e106aa0cc1690355505e2b382daa7f31f7c9fc483f917623323ddc3f503ba056e400886a82b3056c0ac8327107e1eeaa0ac1bf0382009aa09c60d0ca950460ae8186a81f1a1424a540d846a0da418348078c56201a44dc8bb11351f8e2e780750fc5502e0c393d701f5502630c94078fae23a29ddc79727755016361878ca80710a4a00c63908b91a2e345878ca7ff18e417c53fd8f6e203a9fdc2390d6e4a429fcc0d501f14fde3c28306a7eb1e549a253f391a223cc31588cb10620354318927912360ac407d53f1836a4fbe38883b0a7db17e416c48558a9221529f5c79710cb0fd439d88ff10c94fa644384e4a7cf05340a38026a7cb0b0c1d853e39142237a9f0c8b309694f7e03980faa7bb4da432a53db848e01cc9ecc555267a061a9ebc7f10fb94f5640b887aa7a701cc07e93d18fbe15529e7c22d034d4f3638c842909cd4f2e1f99367030d4f2606e845ea78f149c9bf53078476149c98353c58e5614129bfc23d01664d0c9bf88d1041e18ac07c53c388161ae49e0c16309691ade38881b507be149c3ca823d0a7e232c46688570ff623fc1d883af03b6077439d873924c202342f5867b023202d430a88e311c220ec46c82cf064e1adc31b88daa77f05a41b753bd808603229ddc3f5271203e29dcc8f90ca94ede39d88039006248a805d00b05ce46029dac1bd09cd4ece0b48370a76316e49d7c05925354eb63ca85230c224d229d5c5b925354ea69c483f4a74f1e5c1fa4503838a140a9d2c07501f54e8e2e1841aa74306dc28d870f09cd4e7e2c8939d85ce1ee49cdd27b0c314dfe11e937ea733083c9cbc2e107614e3e3c9938f26854e56388892d0c620b0c9b2c8ed1062215c9b282f8842f1c4439d8217123220c417c48c1839e1cac28147f78272076a32cc7f71181194e32c87630ca54e4e11d9390a71f233446888ff11e64e3a9c8c7a107e94e3e39d87690ca94e36318938b85860be29c4c7e110d54e1e12493858f460fd49c1c86b11a615529c0c7a307e94dfe9a192a503b94df631580faa6f7166c2ef537991e6195a9bbc1b503b94dd604e80cea6e707749b8d2a526894dbe38f8502a6db18bc205845e91f321b447c536b8f6621c23f7c7fb0fdd4da69ae8554a6cf1fd44355365841e0ec29b1d30101014d860db870f08fe13929afd34526bb234c47b535b91321f629acc11301094d5e2e79278a6ab18e417d53538b724bf23f1c0fb0fc6195a9a8c62b0ffd4d3e4548876a69b22cc259534b845a06ba9a4d345268f1cec98fc8ff11994c5e3ef80faa613236c4655235848e02dc91a9344a603015402b8234a5cf1efc40452d78b32176a95fc21301f54a0e94181dca57748d49a152b98436237a95bc0f90caa1f8e3f188f8a563005403e529381ae03ea948c7950a4e4d1293fc8f30ca9217e42f88d6a4c31ce42c6873aa4bb010c949482d84ba20b2914c6b3263d2d1e13193008e370dfc38d45518f361542496c79325751f9e2c687e69257163492e4929847248a2493c541262d249622a92d68f831c743e0491d84c64c2248dc3e325cd245e5868b46922b098c95f490d87ba4ae2482c2e7256d23d62f892b091ab150493f48c9806e498213bc25904ed22fe20092908f6b00e43da4323807a041212fc25f064509be12c826e85f30f8c17c42d184ba0b42167c25d059d21be122922e86c30f841b0429584b60a52148c25b05210a4e12d8292851f096c14742fb87c60bea17ac3e305e90bde1f182f684eb096413a427184b209c2194c25f06510c9612f832487e70f741f943f187ba0fc21f7c3dd07dd139e2a084e688bb151422e480590de2012436c86f10d9217e437885e904b21bc41247f790de1fda3f1c86f0fc5086e46a821a9003235440048a191aa2282443c8d5117d1f8646a87e090c3235444347f591aa1fd2004c8610011205e43088168faf21843eb484390c2210a3dfc8c90f7d1f5646487d49157232445548f391ea23ca44fc8f5113d20de47a8836904323d441048b3921a22ca442c90d110923fe48e891a9177247445d4859923a2162417c91d105d236e49388da8f87249c3e148b9924e22e2457c927115d2266493889890af249c42b4845924e2112475c8eb11fd231e47588c690a323ac42848c5920a2312446c90511191f4648287d0909f245c42748d9922a23623d9c9150f65228e48a88a28ee324a43b848df925a1dc246ec92b0ee1236e49287708ac7236c2b148d991b2158a405c8df0ac5202646e85628437202410d4807900e086a402c80b04351f0e402821a80131f0c00447bf8f7e00223ddc7bb00111ece3d98008875f0f7c1d743b187be0ec2272c54109c9) (ReplayFast.packedGroup 6 0x205494c94991cba0b8418881071ba90d6ea598e330b2e534c01b87e910f2050c20384511cee1d64a6c40d9a96638cc1ad8e730b16301c669803729a64a6440a87e910f252fc73794d51cf6539c0a180d90a5e101aa73ccd3297e53962548e6ea9c7050c350872f29b152fea5f8e7b29ab301c66984ad29a952fea5f94e184020f9c1f294c98eb60f62a60c69b0e5e14f2a5fcdd529823974a598e3306b639cc2c58c0719a600dc94c8811251220543ea87e929a60f9c1f583e518c631ec16594bf1cee532422984491cde39943ae85f707b218a40e9859f0286537e2568e7aa99352cc719835b1ce6162c6038cd3006e4a6440a87d510224a24a608e5d07ce0f9463d83eb18c60b2ca5f8e7710f24994a578e7b03a61d641ec54bf87ce0f9422a8619297e52baa60d4b31c660d6c739858b180e334c01b929910224a2440a87d507ce0fac1f294b505b20b5c73b85e5011211540608619297f074ca644cd39c120d1c6694d07856e366a669c35119a52cce1f483eb07ca32fc1c08b3299a752cc719835b1ce6398415a877b0f0e0f9473d87030dae30f2603c35b1ce60f9c3bd878707d60f94a4c8e5d180e38241a383511cc239ec38186d71a0e0b0c6694c07a96638cca4c8e5d05c237541f583e52982534ca598e33006e526472e835b1ce6162c1f583e51b360adc13a880d107652fc1a483331cf6397c31b83290586301aa5fc35b1ce652cc7198d9b056e04dc117822307ca39840d394be86b752cc71983eb07ca0d6ca4c8e5d05c6532c73b5499a96638cca5e94b5293153660e994d187ce0f941ec435b86b6340ea5985971c650d6ea598e3306b600dc1f29299102a534473d94df01b2536468194ad87ae2e5a681d4b31c6600dc94c88112512340a6c5c4e90a71340e3ac875b1cee39bca56852b0c3103663f494d3296638cc01b82591b160f9c1ed83e907d60f940a08143046e34ac6818ccf19ce1aac0da815d1a52519c426821b01b603643df54df8e5e5366a6894d91cf5537634286aea9b7166c73586f30d5e1a142518e68a9b339aca6bc59b0de61abc2b885dea9ab0f9464454d18c6e52cc719835b006e4a6440988eb102a1fa425694d08c6f19ec31b8e5ea9a30d6ca6983e907ca534467354d38236046473494cf1cbd534634f94b31c6600dc0a094d107023982a68d4b31c6600dc1f483e50d3e05043678179074d533e1f383e9299b04d43488330a9931cbc1ec463787ce0fa433b8679066204d4734435b9c12533473b94b31c660d4473d85950c6e0d6c6ea82e7299118de1a88e7b07ce0f94397873507b207fc737435b9c12533473b94ad0676397c1a88e7b0cf652cc7198595068e39846c5878307ce1dec1ed83e907d60f9405581fb297a0f6472e872f0ebe0b8c2838c6318f631bc5cb83ad07560d6c0ef87f90c6e1a6c481881728d700ec94c46378b2a096436a837f11b609c431b946aa99b0fac1f294cb8cd20c4aa64d4ad296638cc3dc8455273552b62f594ad1cb9531e3e880bea96752dca5954c58b4609e2a60c107062152f61f383eb295552ce1a28e6107ce1dec3c383eb07ca0d3c73d94c1296652f473987030dae341c66982c31cba530e16c82d70ace003413c54bda96637541a68e0900620d3c73d83391cbe0d14730822f04460f94a5e883d0082164c6cd81a7259652fe0be8b0ea96737541a68e0900620d3c73d83391cbe0d1473094bf095a52caa60cdd5069a382401883391cbe0d3c73d83451cc20f94a5e94bf29664b2c5f854bf869e164c73d54bd869e39ec1a684ad1c1152ee1bb8b7ea973324c1bc8c78a96f0fac1f2810d062152d61f383eb27d952ce33d811929660c9c420883b0fd223ec0a083870d3d52ce1bd837929614b2e33d811929660c9c420883b0fd223ec9658140a9670df41bf94b182824ccc34f54af811a0302a56c3e707d617942f482df014e39923e8c7d1102152ae04d82d6a953050492d8276a94f00dc0a094a5a4b609d2a51c4b70929528625b85b70835527e33f81230911527694c869f293723ac40954999cee0b9c6ea54978cf61a7aa4ac1130621524e3398312a9230fac1f28113063319cc18c548f87d20faca46c0590539522e1ef871111b51a3e9ea92208d171a3c34554898e221ceaa43c0b504720772a42c7b30fca0502a00c0dd2801520e0b581a8a863083c07d52918f2a08f4a189290916b035c45a88af113e232c22f876328e509ce1398274a903090c0c187f1119e1552a3fc1cf0e561402a19c79528654e269c483f2a8fb06d4a3dc711075d51e63648372a8ef1e542869344a8eb1e8ca39c2470aa951c635c816306c151be29381dca8db057c35984b2a8d7205c405546982da009c196836ea8cb51940d88cb2a8c31c4411e852728c1519e1c0815d0d6a0d82a32c1b11b0618446ab54638b963152658d4631962143c5d454638a1a149c5d054618c164d2239fc60b0e7d517e0ba84cea8bb1c3c9a4545b8486061a8fad039089211548fa412f826604bc11a51f1a3e211248254be18a4614942858be0a8b351642918527160151665b485251611515e2368470a8ab148c292851d17b9514e3cd93d984864f62a28c39f034d513e1f381c304694e060399410a4ff09249c045e38a5e18243c9823d252249fc9a445e18bc215942f1528384721f844009282a89b02d411c944ba522))) (q (q (ReplayFast.packedGroup 6 0xfa41f28df71bd6046c251814102f237bc6c28e010cf22c3434f4d8582f20fa41f283378de6245a049c03b067610aca678d85021a361c6f58dcd1bbe024c19b8e008127024c13a4da787d20f940d286ff074d361606c82a91b0a37340838d929b0b36141998dde9b0b03641548d85020e369c19b8dc89b0b0364154803b299e494c94c81071b0a024c6d95253a97a036415483eb07ca041c1898dc11b3e19a41718dc4812719e4252811b01b2096c1ed880d102a204c45187e911d61224245926302821a7c35086b302be1c3c28d81b7046e1e44370925312220134443821b0f66024c2735499809a05f403c4ecb8ad215dc3144eb387ce0faca4c442b867610aa742c4a10d3d235602d94de8cb31b5c34f442ba99e0f9c1f4842b1c36373432c84a11c621a1c198800f002e10940828d928cb319642128d928cb30f9c1f4803d0cb238c43438331002e041232cd4cf1c3619e4257c03d007603641558277102623ac34f841f0dae384c70f8e110212016c0d2807e885700ec06c85ab0556533c12d83e707d209dc406881510261fa443c88eb1d0a12b49328425083e12bc2158db31d963bdc01e810900b601fc0bc81a502823acc08b86d7066219dc34f442b9146046c33c926302822364244848b0d3e1a8411b815f08561c3c28c88d50dae19640c344af9146036412d8deb1b1e378c08d867900b62364244848b095e10ac20b84611bcd3a1601d80d9055609dc40a87e9299e0f9c1f48e851bd6380408d84a30d0e10940a083311b1e05e4007801729b53a1601d80d9055609dc40a87e929fa52f4a6783e707d23a14749811b09461a1c0a184250662074c6cf800f003a4a82a7ec03b01b20aac13b94cf2a1653f40078017020a10946d9550b902a1fa406c85ab07ce0fa408d84a30286074ca858331001e0074a87c10d019154360848dc8aa1719dc34380d904b6203445188d9091617ac2f884df1e5e3754779550990921f72a83c2e7244124ae2f5892aa4f71384219427184e2382693d861491cf3824473550580b25302704c7d51cf536ae34292f281b303647048daaaa0700ec0178d96aa031bcc2ec54ff823653f61f383e9299e0cc43438f04a9f7046408d8e39299e390aa7cc381070e31baa7bc00b04f136ae6d580d8a9eb0fac1f28310a9e719bc18954f183fe0f62a75c56f0c41539e2cf86af0aee1882094c3e707d204a419854df8212530601f819b00fd33e61bb8cf8a96717dc94a54a9894612b42548e431cb2392c342859f0eae1aba9fec3e907ca245c1d38e3a9daf23ac34f4e5da7fa174a6d5ce5d1b563b5ca4784211b81526604d82de9cf7023405f4dab884a397420f948f1b5539de30180a705bd22de45b88de9ce700b413b4e6f8be210c2735c7b3101a09d2734c56f087d399608c94a89cc7116c0788e618c9611d272ec3e907d6170c03282a49c673ad478a86d71e1538261f483eb25d137562fb926e9b3701fc349c015019103663498e6f01b211442298e771baa18de1f583e50cde0d6e086831681b31a4c737835b1c12036425394e681b352cc719803b0b2e0d6c70480d9080e21ec43b881711d609d41a383511cc239ec1c286370d3d1a4ea4c835b1c1252cc719822f0f0e537c739859700764a6440a88792982398c7358e65080e10846cd819b09aa133ca6786931cb93996a6f8e7306b63824a608e6b1cc6399409584211b3600fc0cd81ff02a9399611787871cd2133c25084d30de639ea72ec35b1c124c1472e84e91cc91a4e1ad8e09293252cc719803b0b2e4a64735881311d61e0c3c3867729d639ec3498e5d1cca13a429b85390e5e053c34d86cf09b953ae11787870d0a1bcc26784d2a98339ac1ad8e0929d65264a598e330076165c94c881311d6528c25b86770d0a134c26a8e7b0d9e053ca6054ed8b3648daa75d4df1ce61e0c11494ed25d61184732850529d553b6a6f8e730f0608a400a94ed0a0a1184a77c67308e153b6a758e6508c210f2a75d49906b63824a598e330a72074c0fe85970076375494c844929d3023c40a87d50181537ea6f8e6aa9cf0d4473d54e588c24922a6fc35b1c1210946cd841f007e066c731805b29b7044c03f4e5d86b6382422384491cee37540fe875d0a790d6e1ad8e5d29bd5366274926e9cbb0d6c72e94e4a9a712dca33c05b0835397673594d9101a48fc1ad83e707d6128c73486850eb6536c739841f1cc612dc24892f309be13a400e80171cca106c2b782df1cba101472fc0950be210ca681c08f01810d6ea6994b31c6600dc1ad8e6f29b2203440a881310761fa447581430282340c72f8e7b0eb6539a72fc0d9047618dc350869f0f2e0e1c1f98e6110ce0ccc4248e5f28ce0c9aa73d4d3296638cc01b835b1cde536440a87e90286538e0e9853ca9b35264a598e33006e165c94c5499a96638cc1f383e52932397417182e11cee3754683c75d19a708041ec435ba96638cc01b825907d60f941ad8e7b0b2a334c46482752932397417182e106220c4c73b8dd50cd2041c6838e7299a70d6c73d8637296638cc2ca94d3006e301e40a88130fd223aca71435ba9a652cc719803706b6366c66988150fd205040be8c0699a7366ca598e33006e334ca598e330b2239dc2c58e7329ab1d64a5fc6690c4d334ea598e3304ea0acc603c3491cc10d6ea598e33006e0fac1f2859706b6) (ReplayFast.packedGroup 6 0xd7608c85970076036412d83e707d619ec1ae88c904ea3304141828504fa332416282c725cd0d7633d8119101a2054409883b0fd221e4475832706521ed40a084070d421a7c1ac835d075608dc297879103ba1b8448587fc895f38c433d84af1c4e33045998e1719c20b8c71686692489338666080d907ce0fac63f8c67063e0b2467044af8b2e10942578d929667165c01d80d907ce0f942f88b33080e111c2228e2d1a0e388a599c5970076096c438887b11b2205c14282748dab1b545998e0f01b233041ac83491c212cce2cb803b01b20f9c1f28b331b120464660835906923b0c3ac83d903a608040a18ebb24b2111443b840699c3165c01d825b04fa0a1c7354cc187ce0fa41f58ce119820b0c6394d898b2e00ec06c83e707ca3aac3ac83d90692080474b8ea3054e111436982749667165c01d82e3088e1f9e203887b102e4a6236ac6d50b2e00ec74e8e1702321f9c77682e3253220543f483490286050475881d302f205f40498dae8fcf165c01d80d907ce0f943ac83d90692074c6c48eb08dab027459987e71c5a3aac2cb803b01b20fac1f28d970daa046440a87e906920f5c0a08ec302fa4a8c6e24d978232165c01d80d907ce0f941ec834903a63b0c6c4c143054e52923f3c7590fcd201e091880699a7165ca354b3385c6165c01d83492532205443c840708a22b7c06c83e91d463aec1ac8c7295bf0804480c75b0a79201e33f848a8ff3111c2f48618871f0d641c747e78b3e1f1e2fb86288f8b03641f583e50dab09d494c82ab24a60c42369c81510f2101a192c86d122504a63ce83f2823f009408f8e3b025238e2147c45125a104a66e8812907ce0f941a383491c0a396408c80390cf60a3c48087e90286074c19283d8851f164c01c83e707ca1a8439783d903a608040a18e4b24b21f9c43b8e55080e11143138e410cce02742fb8e4f087e107c14743259cb219ec2c98039023237446c480d90f061dec1ed872f0d4252f447d8901120638dc41d87e910f20c9c19481430282101c0ae83ab046e033404887c30ff2077428384450ebe3904084809d0bee365c21f8421051f118471e409184b60244027800882530d1c1a48e05095a396208fcdd1023e04a41f383e5051e38142548cd2851f0f9c1f281fb07b104a6397828f1c860f5c0948351100d04a60948e3901b20d641ba8e5906aa164c33d869b008604ac723890302aa1f140bc819b071e0ab46cb428f8942126c72c875b1c9504a671c80d906b204a40bc838716660fa41f283e719be52f463782c31c6d04a64038043025239542c78e3901b236241a88e590cf6128425386d50da6390c7238e4b025607f40aa819b1b2e540c02682ad297a38dc2f5828f00f203c4066428f81b20d6412d87c70f96206441d88d910a20a3c19385ad0716047419280d905e20f6c1f483ab075a0b0c46f8b930476086a403ce05095a12a472c94e11c9504a6367812929523812094c3e707ca04a472c84a71c9607f493841298b3e04a4721849b1c961d5c76586ae8253167c34287590d5d047e71c80d906b2047c2ad858f0b2639540948e588c6f046401c8141256a0c9a094c3e707ca1d641ec835103a6381408c8039267d047e71c812901b20d646e88d890c6e047c08e810d07b60fa41f583e51982339c56f80d5048a201a31bce051ba2043406c835907d20fac1f283511cb219ec193883b11f61a846608adf19ce035412293ba825338e406c83591ba2046401c81291c8604346d981410fca496441d8877064e101c33b86371caa11442238e4b1c8213a424b8201085536ce0bc817d010a365a455c2910abe0c9a094c039023203641ac867f064e21043f481430282074c0bc817d1b2e024e0848b0c804b024c19c8025067a3962012c0930672374401294bd1c6d009604994cf0672390c33c8db31ba2128445581291c0a0f9c1f48331001e045c00e8039004a099c9fe926f1caa375426f848b115a1fac931526f8126533c19c8e430cf236cc6e884a1115604a470283e707d20cc40078117003a49bc350872f07ca1f9c66953fd9c86128433c926f0d3e1b3c16080d904b61e0c3c58e410be24ff42b194ff0b4e16ac302931d1c9d4ff6367803924b205040bc93fca9ff036412d88770ac649942d385ab088e160472785991ca949be01c84a112021fa4931c1431d67074c06748aba99e390c25086790aee15a47598e3711563954931950b0d4223ec451848b09be49bc72085f129fd542e3978ecaa9ff036412d88d90b56393ca7dc6690c4922ae4559263a9f6498aa7ec46108e922ae455926386763812455c577299e390c250867911562404350872f24c522ae33c88aaa4c70f9c1f2873519a7334c72548ab894622ac43c848b24ca137c223926f1c81370640c82929b67164c0498589067a396470091c91e51024e2cb809329e9366e2f586149b0f00540654d858ae215a42ef4b0d807a366a215c00f003a032219bc407251a1852049c33b012604346e6409381b2024c15380f1007610aca678275102a204c3f487cd11d652645868d85066e128c0838db2866f361c06c803b01e20a9c13a88150f9a52643f483370281361e08b94fe866f041c0bc83e907ca37046e483371b6d3616a6784ad020e36cc08d867902821a7c1f483e507020e1c6734b0d81b200ec1538275102a204c47587e9299e)) (q (ReplayFast.packedGroup 6 0x4f4775844703fe0f547158e631a8a4c6468b48ab8a92152c709441d8a92151c4558f0108064abc71b849325f638b47548e2b002e15c433b8f2d083a3b6c4958f1d095604f47758d610a9611142058d3c9257151c25685370a721cbc0e985930d424ccc3da48ab9e4e22ac4958f2d027a3bac270849d1b2d24ae793892b1e3a04f477584e10936365e09e8eeb0a8e11146a1492b8eae151c29b48ab9c2e3c723bcc449080d110e172892a827b15242a3813d1e02152c3bc8443003a124a3c0c8ab10f51de609e8f010aee4bea09ec5470a9604f49558dfa827b3a5c747813d1c56386c7938d9705ca394c78e877906a63cb439a849d19551de609e8e2b1c36394c6cb87810ef239fa729c13d1cca38aa6cbce53027a38ac70d8f270a8e365c22b8d691e39365e70d8f271d2e3a3c6cb87d5102a1ee274bc5470a96029c30184429b2f00cc70d8f2705ce152c6cb8e7a9d27205c3dc413d827a386c793413d9d2600c408d84a3027a2492749c1d91e3a074c2a385389d1b152426a4e8b8ec64d12347c03b0d1e101a73fc3530ebd39ae22984069af303749ff4d618a92151c6b08e6b1e3a39fc6bc85111a9d39fe78e85490a8e14742848d4c9cd735847358e658a8e35a60ff85389ac3358477585491cca35026b0c5470a9235a42a58d6108523502739c23d1c964d12735ce631c5504f6964813c9ccb151c2a592ab1c3637ec22a8f269cc712b42518f2d1c5a3c0272cc54b08e138f671e83f29cab1e7c9a18e4ba6ba195a721c10d1c830fdc18d4e3da6f221a271cc059010538de2a485471c4d38b634292fa9c4f04ac2494e238082480a70dc5470a9617dc21d4e178a8e1d7429b4e1380b6105a432c7970e1e219219bc58f066d384603293a29c1f14fc28f86990aa22cf436e4e0d8f561c22385c7a70e15381609792f29c03014c1494df78dfe177a6f9c08f089a49ea6f5c859075d379e1708f849bc71c7c27e4ddf879a0b726eec5f90c49376633786249bab17dc21f4dd185b615bc94d4dcd8c0611026e4c2fd2535341e2f4844f180e341c6e2c08f089e02fa6ddc905231536ce26e8d8f0f561e320d1c1a3032608d26d7c537038a14f26d3c5370a7a36860e285049b2f03c42394d8f89ba1afc26a4d8b856e39ca6c4c72f29c5341e731861499c314dc1eb8538980f023c2f48c06998317ac17292e298db108c8ef4c07889e10c2599c423232d158e2f48ed70ac522ae3f5814090371b2ca2f47c58ace159423084190f77005421f44af811e17a4227923b08610d769a7840686b748e440742cb8b2e00ec3e242c987ce0f9468342918de61d6433494e682b7056c40682750ab6155c193881b0521056e40c883b1155047e16382c50505024e08f802501b200ec2cb80931bba373408c815b1bb20b246ef8359054e09d4406881910760c9c2af86770cfe0a546f5804b00a6378c6f783e707d612dc20d92f30ade007416f42c9859212b416542c985920b2e1a48e00859300946ee81190b2e00ec06c867b180e09d415582a91bee52446c7428384b60a0c14292e682b704642cb803b01b2096c1f583e505920d6c6ef83491c0219ec1ae82ab0b56399413a880d102a204c41d88d90fd221e447583290286101c35082cb046e14bc0ad8cce86b703641ac8cc0859304642cb803b094612a42568deb1be637bc700868505920d246ef42c981b20d641538275101a206441d923f064e097c2b0855f05220a54164804b00a6378c25b84170922116c26f84e9086a379a049c3e707ca024c2578e0f095212b4751835b1d5912be0498597007603642578ce10f7612a4253849b1c4e38c470d8e1f0b361a1437986af06921cbc3ac8e111c5a0a9c17185eb08a24e6c13a47bb812612bc67080d907ce0fa41f28d89094612b45998f231e323bec783859b0d0a1bcc357834907ae1d6475d8f1f06b20b8c6368c6f172631e41d5823b0f3a1eea599c4ad0946046425785970076036412d8201166609d440694e11e523c1478a83551b4e372402687b3012a362c7794b33840203641f383e5055253245998dc89b13036471194e11c6236241548b331b25362670f84a11c36165c01d80d904ea365c406855d0b4e16c491f8e13096e105420d845b002e124c26f84e91c2e025421a4ce199c236247118d9f84021b526cbc5970076036412d867b094209d470d880d11b217942f894d91c2d362606c85ab0556165c01d83e9094e38c41a48e1106b209d4406881910760a4414a800504be0b0c2028c7099c3036415585970076046425484ad04ea203440a88190fd21b540e9820102763c8c0bc834901b216ac75d842506b236ec14a803d0096041c03f47fd84761eea36ac10d019912bea5e83e707ca383425484ad1d163a4c1adc2012991024ea5e8597007603642578e7f1c1a04641ad82ab1cca09d40bc88150fd2050c21281d30126367a1add4bd06b63a32257c4af0daa1ff4752835b87d60f94339835a9667041ca7a47fd884a107c6d08e9f1d3200f4084805b00fe06941aa44af8daa165c01d80d904b612bc08c87fd055616ac732827502f2203440a881310761fa443c88eb0286101c21281d3046e2ccc33d86a10d3e2364194852f0f2217ac9db4b339b92543458647fd8daa12bc1ae8f290daa1ff4670415b864e0ca41ac83ab03ba056c48647fd87d60f9417194cb1e5d) (q (ReplayFast.packedGroup 6 0x4e42a7933d0301567e0098021019d56760e783d8ab37473422a9026a9f3010c0aa54b9a9f252e2accc26708061a442c0559792b2256c2c049ed93d627b42c0559586f65172ac9c169073a4bc2ac8c32f277d43de21090f68dc7172c2e88bfe8dbf1b8c3b086deab1f0f145f7558d838a125aac2c7952b09562e0b584d1099956260e28202ab0f08f455955858a461532a4cc79b2931560e28e851f193d560604f82daaaff4bcc2825379a6c2226c9bc557d8a0a089426752a182ba4a82abdc7fb1e31227606e81631139507ea0f9488a8df0e1ca37489d88161ae444e55798486383c34c8767279955de29a85028fdf1fbc0bf557587660b62ab9c79b0aa955c61959272aadf05d41b9556d82c612ca98dd31b268955ae1cd8702aad3090c11f8ac4aacf0f1419883548c9f172c327489d913a117aab2c24d2405558e2938e36aac305749ec555f847a4ddaaaec6b30969556e3cf8554a5c31e7c2a64fa3a5c23e8a139c27300f1556601d8406aaaf1ad41c086e0aaab32ac2918c96aaa71e8c9ec5551a37e40b42239022aa9f3f0c7d6844f1e8555362d8840eaa97111c96841c7839e071c24b5251830e494436e47f58fea061aaa4c17506e1551e01d82749b83370440655459f8610848f34e018b623802aa1c84506c155068fb844920a954fe9078455209154f60978496aa7700cc73d87d12441543637f950caa733ee48efc42123bd49ae37f85e083c349ac21941df87660d520c4c1df040a07820c2c189040e0612a9bc20d03b51cfe2939441263e1cfaa9ac4ad0fcd54ce1d983d8a7971e749e54637895a0d6433d8636aa630e245ad552f80c20a8aa96cb1718760de4610552b9eb610948775529a3ae10947ce55278bc20e9404253cb84824f2aa81c0992a0543fe7f7844921fd54963cd813caa47182c68f5521839e0f0a87dd0fb21fe1114888551f80ca4a6aa7fc06129fd5476305860d1891546e1f983250dc15466693948f1add545e35a8e0e9f473e8c7db55159f56107c7e2551380c612fc20d523ba47642eaa88c7910d6a057495c550d8dee1692a85c79b2a0f090c2aa469380161a4aa65d4cb1eb5540e0f480c6905320a414954ff86c60a8aa7ac73519554ac600692b0a9c73d8421090f4a9c30cec93954cb88424392a64c37b163d193e3cc864ea95b241c489884510da0d8410383f2a9530ee416e546f848251baa52c38107122fb2a4cc23d0279524620584b4a91f0924a37547784020332a37c7a327074e0c90e546b8dae484aa2fc719261112660978498827b04f42aa545d8d6a1b8287dc44708a243ea975c05b25d5237646e86e08c9f1ad432786e1121623c27f2c455088e3f92a2dc09b019551463ea80baa3f347e42249058a8732ffc622861118b950de02d8418a84b19ec08c8328a80704647824e2d802a0b6a138c59104e138167168e04a7a708fc9e9482d85ca20b232cc5870cb13aa601c8ea8a7ff0ab4a4c4e0f8f22383a9fec50d28b91cfe3c9873ea7c708f4a3753cd8f2a50e29c0c23f27012d1ea478b46a4df16cc937496d847a25b23f3c5970fcd4eee0199506a76f00dc13a4eeb8b3e3baa3bcc0350ef11c2e1f3870a9cd700d473547f98b1e1fe29d3c3d329594e8e1299450a6f30374a015361837a4f329a8c51526c1154629f8550a6670b949994d618a56358299fc23b274d23d612e88f4919309644645339808220f2918c54724614cce04685eb059d4c362748440a5f71b2ca1b52e38b361bcc98952bb8b6616d43c6438f854e0e3a6e4c5b91b910d7e35a835ea56b4d14a1d845ea55f071428052a180ee0df4a2d527b8ae615ac2ec527180c6105a10fc225043e080a937c5f30b321602931c5bb0831494e02f8234a477129c25690b2a27f1094210913e9d7f036415582a71d7d48e697c82a302ce4ce2901c54b01c608d27c2c24103053cbe13183ff0b8603424b6c50f268925ae4b5896d0b01229e46288a69e5b190c2c04f2981ae18bc22f46878d0e1aba793c0a509e211023f3c03b0fcd3c8e04d82dc9e3f1e943804f1d874606aa78cc23d03b53c3e12394769e0b19ec1934f01873206aa77dc2fd07664ebc2b782d89de7167c2fc8eea820b00f402c81049dd71d643114edb83f64ef2761c3d701993aee02082789d6300f404d92a09d57129434f4ea989461de2752c2b504e93a8e33783149d3b026c16d4e99848e4aea74bc0452989110e2538443251a2492747c23926a13a362d5804d05620a4a73fc58b2441399601f92809cc71ad446d4e538bf20b7271bc2490f460fcc8e793289c574f8c22f448383364d62206c483081a1eca70dc00d05b9385e06b94489bf7044c9864d97822611e2455c8ab1da935862a385150a42354269ec5f90c45306e9ae8654967b1384403492ba95e509496848dd92162372402cc3706f2306a20ec80511ae153a000cf0f000205e4746413d967a1b82000c13d1dd610742f4844712563c746b08f0109c2126c0008d3d1e5a19e42458007000610cc93b92d09a7b3584780892b1e3a04f477584e10936107400088071d5234f41a18e2a8003111c2f488a71152223443b843300024b4269ec92b1e3a3584780849b027a3bac20e84470072046c69e4d6192563c7420e813d1dd6111c2a4854708064abc7548e371c5600e425481191a7b1e04968492b8a8e14e429b8507083a) (ReplayFast.packedGroup 6 0x16449dd55918d8a5642abbc71f2aed55263659548aa3f170ca8f540d87d650320acc15d02b15a96324863f062559fe1c18c8499eb59fc67a96a51a3933d61bb838519e95a961bf8ce4ad4705d426a560fac1e556ab19d1cb21d60aac899526388ce498a32dc65b2c6543f687e82b5055e431287ed109054e451a5b3d0fd2d462d9c68e56a3870a0e245aa51ed85ce433a823d047089247b2b50c2af056a431ab4fd13523a20aac8764b6787062d9ab4ecc7304fa319ab4dc2bd103e219ab0cd1152c324152b4cc05b24c55a5e3d18c3c9a4734945de850f1a454d9e0c3936707dd591602c9644ad2b101cb49c531118b231443a56918a3214946b6568f814a13dc0e8568da40e128c85d563bad1a58ec834568d894212b482f568b83b2050c00380bcaccb29a471b8a44a3031994b32500ba0164602b42d68522cd59d61c28b74acbf586cb264cffacea0ddc1c28cfe98371e7c60d92e0aca3597cb2882b7055245322dec5bd053d4d7e675837d16b519563cf935f0ca916ce2d996898b3a1772b43d0ef05c64592b42d0cf05ca3f82b0dcf3721ae586cb0e56839f060abc7b54f359e860abc79a4c19962230cc1bc8c18ad032fc4600837b17d959fe6238c3306f63062b3ecbf116160e1c6004f77acfa3f0c1578f76acfb0ae415691509ecf59fc878967d1ecd59feb3f967d054e3ddab3fcf9d055244e2b3ec2b3055a432a8b3d0f1205a0b848b350d785ce435ab3ccfb71ee20aac7b0561b85ca594a79bd6791e6d435e154961aa017402c86b82e51fd159ee6198e37188559e617282e71eb146068c0904b05c2442ab26d64d22a244541548fc2ac9b59347b382ab1eed593615b964cac0358049c85677884a3ce2b3acd3306fe33a2b39cc39183e0dec62b5671849208f45c2566f80ee061ab36c23d04862beab35c6ab09b959a65f8948f17f9599e25384069e773cec20f8f42a3d3109421091e8accb0f4c189864908e135d62e885cf1ae9598e6448e371949580647c96009cdf02547375661894e126c7da565f9ee63d8c1558fbcacbb3fb41548ffeacb70acc154913aacb30ab486652e780a64b9ab2bcf3505563d0ab2ad11709564192b29cfed05623f72b28d10f0562431a831d10120c61294889564fa4664c5287ecb11188e0e1c61950c3a1fa0ac4861564da1960ac488a508ba12a1284845564b870a0dfc6374f57a19259047b28f57055e3d6ab20d641056a0a9c7ba5641ac823e6a864d64b05720ab415990c8ac97592486082b121dd592615b82a9226d591e2c78589222959162de929aac8716f4182929aac830aac7b651c7895a128c8e3563f8cf219ec7c4563da2720b8c88d4f4bac7a3d2c2508f54ac7b12b42518fb4ac77128c88256398cf61a82b1bcf8305563daab1ac6790d4158ce2d996318b321772b17cf9721d60aa4899562d89ba134c0b584ceac570d340d6562997fa589e98c8bf0ac4b4c6461d5623a266472c1588f96ac431aac78f561f87a60c4a6aec5d10b9e3572b0ed61d05620adc85f561da1b60aa48904f379e6e0b8c799561b85c63fcab0cc2e12311379e7a28de71ecd402e171900aac2f41840be90eaabd348cc0d7539b85ce4e6a348c6912bd158562c88274ac270944b0354098bd60b940469409017d58467bd82e31eb557d61bd8e3695ff57d457f54b9a9722c82b07c79f1c9558362878d42ac1706d43fe5607834e06b40b584d2a99352e4a648b2eab8f1e7cb0353dd8f3e090c9ee4aff95fe571a6f5c79d1bd60fcab04c12f0925581e30693dcac0b556c2e58e4aac07172c32b50a38942428ab00c7a10ca957fe970935d0ca50bde16182f6a067108481955fd8f3e4f72afdc7a10ca157e63558702abef1aac382553b85c254eaafacaff048208ec582485fa882217c9f855f3844a08b40549232908f211c1af55f1848e57c28fac6990a3e50ca81cd03908a647d2af8c0b50a4a4dca6f5c3250dbd1fde29687f6908f37ac42355d98f3a5762a9bc5112a6d57be1248554abdb1e6c359813cabd707d412b55e9826a125aaf3c4211f3d5716ae284ceabcb053c97b55e38d6a0decae6554d80a65532af0c03d00fd577e3ca92b4abbb091ca9240678826019aaedd03108464122abec77f0f0a55f2aecc7911a69575e8d7841f2395507e293941eabab475c22a902aaba71e841f955d182560552ae7c79b0f3a34c2ae6c79d2a35037e06f806695ff092411e824315fd34b628a8d2cab9716ec20a55c9a1ea3d842119108a27b16ac89e55c796b208dc5e0443f8bf610fa8f0c42123c14a3e04c809704691e263c587892b62560494740ef8016003407755c580be1062ae1c5fd05b557062928c40ab7f028c11a55bd8a4238daad2d2332b4a009a9a6c505119e11f49a655bb86720f0aadcc4251e7d56de00e8154ab6b1c449e6490d870e2432ad9c0150831517e29f945f12d94dc6293937127c556c62fe82d8ab5f011404353c988164f242aa557b8b66177299ec521027208fc039854f267a2334106957aa79350ec9e455a58292069aac8c3952b2154de2a293610e325692486c139048214b4486886710d61fc4400953693cb100c1ff881b13c956b61b7836d02e24a6aad5c6b3291521063e68840ab5317cc31155a784c6099c1b65537aa6e060aad2c8bb0ee1568e2f986249e5b191479655a18f221a6436e533d8a42))))) (q (q (q (ReplayFast.packedGroup 6 0x23641459332ae8f0b8c3f354059dee12841178787099615942b397471e16167472394050fcd5d1e2128db7083e519c767540587ce0fac17182d91d0d15262a49404917b1a2c198489f81721ff2273c4290e3206f49b084e7117a082444f845ca96319e408d94b0adc30c0c94d56cb876a0cc207ec03f2dc103de07b820901f94d6e3cc886710d2242c47996cb0dc12dc63cb81b70a361ff25a6c50b0852139a59bc2451607035c9ad8f2889cf4d1441f84e6842f0f4c10b8aa907a22c0c5b68b4d16de2dc41858b3701aa51345b04833905e20ca5a6cb2716da085c55483d116062d84292937e842f0f4c5b8974706122cdc593830f16de1e4c318860b042e2d32ba4c34f0e055d1e1e8974716052d361e28b4cae8f149c5b65745a43e13543835743853e0a742b78e2cae8318bcafe573f85ca45a2b9ec66f0c4d54f607686892a7956fe16b809f2b7d5cee1c2921c87270e4caa4573987361b0438451c789d61242845d1c721155cde348881aa83b173415e4185830a0904a0e573582465b72b99c5f708815cc62bd856d0c5153263be84cea9735324a5c4d5d8b1e16242c9921a8fa3357462385cb188902ee01992990fa202ea8e0d1c109464232a98c3852a612de65bc83831a6d5cbe30686111aed5cb62ba856d0bb55cae2bc856b0c415ca62b785670bb15b0e13296c2ae4f4beca8f9548864f1b041b7411d806609bc40688e126660bc42f5859110224a2441d8819102e096ca9d8d9b04721e4c08e829500a25c9c405411d8abe16bc19388df023a086a1c6c7970f220e32b93c67d2571521612d804d02fa5212b92c46125d55c8e2c88e09277553261f694c8a6f71bcc9bd51fba15e128c8fd4aab848209145555543872a4ecaa7dc3952a91501e31c889c827b1e6c2e8837f04fa517409e8907040e550a30cc5eb0c313b565e58d4b0a4e35126dfd407295d22ae023883c800353ec0008ed5115636fa973c25b25cd22ae20f88aaa9f719cc2a58ed51b2e36fa76ac5490a9610942108001039a3b52948c5990bf253ea414c1fb021a4ef22aec5990cd2188a245c11b094a19e42454559861611d22abc08d0aba15642ab8829059d15769108dc1101a157447082ce9b83370491051cf8a4e4a4245dd6d5239e574a272c51509c922c645d88b08c8f0fac323878ca6e708f49b95721867a49ca0e6c5b7082907260e681c8add700f4b75571fae3e1cda36dc5cb0db55c7e491886d07e9200e29688030fed5c762cd86aeae37079c0aa41c98392009ab8cc4a1094e3be42748f08ae2f0e8c0d65715ad5a1e32b89c22d099d5c461138504ae1f1c7c28253c5839e4f12b86c7230e4e1602b85c81727755c2636792d6ae0f00440118154ab6f0034adb46c38b6a1b0c2c057058a8a14fc6b1570385fa547ab80c045018d5bfe2538f08adfb231c299465f8cbe1e32b78cded2de237946c8857129a637c2b7dc5450a8202542f88434adf315bc31256f78f561afc38056f585de0c52b6fc0432dbd5bce0e980cc885f15142a0842eade337b46e78de5294637c2b77c4ad027d5ba62a0853f2dd15bb62a085430cf21212453c5410a8619e424e96ed114e1212b76c5410a7e1cd424e8530add70274013534f8a82150c2508679269e4b42b74c7350a614d3e9a78484adcf15142a085e908595b9615a93b6885f023c21756e38a82150c08d8486adc304ac01356df83f64dd2b6ec67f064d01ee03d92f0914318bc2908e72899b134426640dd81ba2282b6dc04100b20202796c6a50d523cb2a43c3e90d821e326e6c0a71b9901960329486adb3175c2ea8580a43f1afc38142a5a43e0a9287bd031083e41227b2cf65084a43daa43c5c308313d967b2841f1eb9510e1dd94428bbf15bc2b385dea85b06d49f8942d290d52762ca949ca87b06d4a1e93f08d131a34344878ca6ab1b0c3c6868d099d44062509100a45716e41514683a4560ec2340c6830d021e320eec2390166077275cc0dd26a93ad675c8eb504694e0e3d08249270551b635e86bb0b014e061228379283a4e027c2c2451f094e261d185e0a4af0e749d94dc59b8a495c6034f85a71203ea36ec15f0d661e741f988670fe222cc4858f8528da129436e555d82be55729b4d36924f1511611f9444adaf1ea41d095f8adab1e7ca3956d3887211b2b68c7a50ebd5b3e0d5803f2d695b363cc9473119e234448588f30db65b2e3b68656ad931a9478f44c38986018c20d44cd8d7e1332495c45512555b1e2b78577092e005c20c56c5882a572caf3c5bf0f194b5695d85d8a40f4b5410151b7abce46da0a6c49b094e481a0a3c14d028e0fac074823503824f9a91dd68d095a48eab61c263060d5b06008801901015afe9728306a7ef21b41f84373a7ee0dcab01c24507e950063cc9602914318e4a0088a105f55af60b481a6ad773844183525b806e09d492d813a9bd709146f556b98b961b829d4d3a901f95ade31793b8a9d71594a7556b580b60202b59cc510b96313ab58c5ff08755abe2fa8622ac0b1e64b0256ad8bae175406848a1914220e29dcc7a127720fc20a2c5970946046ca53413f828a000c09f5527aa4e0c6ab55c5b70bb95aa62cc856f0bea1bec2ed4e738f3e39cab53c79f0f2a34e25dfc5210a122efa9ffc5cf0ca500ae01593fea453142491456478b2e591aaecc79b2bb1573e3cc95cea777) (ReplayFast.packedGroup 6 0x519a45bc5230a3a314a458c63f2d31226e2f985f50f19201e28f8c488ff31ab42d247f5826a497a3e3c7850eee1c22352c6a50d5216023dad1090dae44323d9d46b241d1c4e3d697388da7092c0a381aa8da342bc25692128cfb4104250904c8cc3249401a94268c9f023c05f45ef8b2616248ec45ed957e0dec55e4217842e2d5a265c16b0d7e134426545d781ae4db4a1d96d48b5f16e424445ad8bf23c8a272c5cf0f3e4da2271c2472ae512260b4952e881b103455d80771545103603a807316150f6e365956e875b094cb5e434ba3b65cfc81742f186960d04939411d825e13a4b04811d097615dc178438d88c249c2179c6e709a50bc67938234859717fc277844085931184032428d8bae51b2145c11308f50a263448496850f0284232843c850313bcb58427f89e2079c29c42338ce617820dcc00b001a39a420c417b88c210620acc67308f50506342811d89d2125a08dc6c124ad030612280b32751014e35996b880a30e04327404f8f4a1984b8a402586f25042004c0d9045e08cc111822900123c4401294b51d0e013c01a808d00a6387c0608e9f02320d3c1a28f151d6a12b4a4280508183014c012822f04661dec111822907d21e1c1f28341066a3ad40d58705122d014e1a6802480a3388c6db404f80123c4401293411bdd0096028802506a2024a012ce4700123c44a5a8e8705c2165c01d9299102a21e43ea880d247e23840468051004a3a7c06c825b06a2387c08c87b300a6013c06085f10ef2112496988f51cde3aa421994af075a0bcc22f889b09c903063ac859f0f8e3b8a028ce471e2a014478a803b0b2e002478883e707ca52d474382e12532205443c80911e0e1d7406084ad29e2387a060c0091e22165c78a80251d3e00eca5a8e8705c24a6440a887901223c1c3ae881311d61fa4406808d0cf6036412d8d8d07b652743bc86a11dc61e442fb855d1e1638cc2d58659084a1b441a388d91c3e17b42f781190f6a050446f81d702b21fd2048c4a71cd50146723803b0b2e00247888def01260b24b6f8f071dc60b2c25384450da5009619d833d004a0024788822f04661dec111822907d21e1c1f294b506663a1c75a81ab0e0a0b84a5c400981223c540048e9f0682533c01283431c8e3bdc22a8e1f05ce128c3f34009a96e00247438def00a2391c04682e5006a11542f580911e2a163c6c680d9045e08cc1ed82230452046c4708cc126660eac1d682f105e61ee49ce881510221f5494480c1017e18541a482390f261f8c75a83590239046e406929880a302441a78f1480130fac1f38e771dc6111c0488f150b1e036412d83e9297a37bc01a808f0236387c08c800929a21d6c78381d909522eac5d98779050e4daa004c0911e2a0fac1f38e771dc60364a5e8def0236387c0048d8d045e08cc1ed82230452074c101875b06923ad41ac828100a20b9c1a78e4680a30d6408c808f006a111c2f4858f04b603043e787d30fae20ec91f88d90f66496442888e904be10cc60387130cfa0144027827f02761fe40de863902f60e3495c400987d60f9c73b811b1c3e0464a5e8def1dc6111c0488f1501b216c476781b90eb60024146828b050100261f583e71cee3b8c0478035088e17a42c780d904b6002443d88931d5210cc6038ef709be116cb6382d88503141c1f383e907d60f9465e8cc5197e1c446618249286506e670f8def01b2088c11483e907d6080c78381d917560a245d9411b81220d4478a40918b1e036412d8d8d07ce0f6c1f5809109423bdca678e9f0cf6046c723803b03723a1c73b94bd1dc637bc2f48447011e1ee4173939d101a20543988733247e23643ea8c070b6216bc2d680bf01ae38aa0dcc11b1c8e00ec04884ad1c3e128477b94cf1d3e19ec2c780d904b617ac1719299101a238441d88d903723c1400382cf05020fa45f641b981b208bc119822304520d641a38eb482370244256834d1c3d02462c783e707d602447438e771dc617a422394bd1bde00d4492808f10e221ec43b923f0fd623ac2198c0708b606e470f88a30bd2036412d8d8d07b60ca474f94cf1dee19e408d84892c6a138c20688d90d3e0504359955d0e6616b445b43299076096c33d811911b21ecc1468f048373205c06c825b1b1a0f6c3dc8e47067e3a7c33d88d90b6216ac2d785ad1d9e3c2c9758db7009a002409181b90d3e1a843c887310e6a4fa446f40918122536477b940508aa111c2288def1dc63c1c021809d03fa543a048c5eb0b1e363406c83db1c3e0ca422a89252e8e0244723974b1d3d0ca670f85eb0b1e363406c83db1bde024c01280451d3e19ec08c809124ca111c2288eb31dc63bdc19487e50f6a074c9ba432984b620ec45188d92dba0ca4403949f0b6216bc1d693b511624f02048c1190cf600e412d887110f621dc41d88d90fd602444758f05065216b43da81410d3e1a840da83ad046e5442759c67b008a17ac2c780d904b6111c2288ee31e0e0274274843d08c23b3c2d888d90fca3acc3da54d982565d3422a844708a237bc7718f0709d25364ba7c577092d5d36ba3834d1c8d5016ba38e472e963a7c33d847d02465014ba68925231a37baba6c5eb0b1e036412d887111c223642d58f0b239237bc0469333051600d43d9574b8bd6163c06c825b067e533c0128e1f1dee00d40468925023619e443887b311c2)) (q (ReplayFast.packedGroup 6 0x15f42b585790ae60c3c522879d126522562a8889514d924ce3fe931914d2237e05c89ec912b26bc4de879b198226722a8c50b09ce11742838403246229b44c989790f3622542a688cf11a2242c4798551132a17449ba86e08aa322542e686e124f20e149e4450b89ce11742838403246229b4285899312661e6c123934511ae21b41e98a452e7625e2285c50b0aa2237c534455194da252c3ce855092970f4c52284e708ba141c52a81b314da252c4a78e37070a24da4a5c57d0ad615e42b995f124ae27b2285c4e714aa06cc5368a8314c625243cd95f089cf29b4273850b14fe2a3c4f48a670f3614744d5894b048e28942aa8a0f11ae285c20e49ab861e4b4a285c9ab0a161542512c24709c602dc9fc450ba63214242858a62942f21b4b0149ab9506101453448df87a650fa23fc47f2ad915461e98a4489cf11ec54388df13561544273862f0c72285a273c89709ce29fc5478a910a3a4b8446888f3282627a24d5c545112e0f7c53683ff0806298c5348a6b1fca299c91485090e32299451292e08aa32a1c46f8545112e0f7c53683ff080610744d58a6314d229ac7f28a6724520924284871914ca1544512c81b1196398c51249ab883a2a1c46f889714e2139c5478a910492571c4f444e79356142c27349ab87be29b44d59537150529c63b4862f152e2a4412481bd1699237e44b83df14da29c453c8a7b14ea14fc91485090e3229cc2a686b511a6237c3188a072bea1072543c3ff08064f843c2962d221929b65368405150d50fe9938a44a877100420185051b5e13f2a13d31f287d3e967d2841f1f7950461c2948ea80b17441bf95dc94b30ffc20084030efa1dfc52c53e9880240e453453e187fe10049a4496d8f3625b29e4c41d13014f0e318862f12be3c544b44a4b87fe100c3598a4a9487100420188db29161c3c52153c18586217a9dac6312c094ea631c93c8a73b0deca475379870a558a9bac38526e70c3c522537187a229124d5c3ff08061acc35a89aa81eb1f6407a52eb81ae03549754a7387fe100c514881b14e5292e35a8a4aa6db0ffc20189b71036269244ac3ff08061acc35a8894a6d71e8c3cb8a9ca6d308940d5535188e211ec9a4c0e308d9290e54793c514854d0e317863125d729e478a8a12a5a74c645224cbf836e32fa8b4d0f322d20b8481752b987ee291292bc0b30ff9490e4c980c1129d08ae115878c86bb00ec2cb835c967b0b9c813435d888a0d7459e4e858cde0c6a481c5972a8d210e2c9867b2e6a210c4818e84a3e31b041b6448d8a86150424650a18d9e0e3a347c5970d1d3c7681e81131e3a40f2823d0a123e140de81b9046a143111c85051fd88924122886c1132079155e0198556a06f11142299036a1ff1e549b850a188aa40da820c9b7081626c230ac5e9088e185281ec56b0ae60ffc91b8fa29fcb18c43178a051e2a2982787c77d0ee61c1274cc7a52bed3a2e29e90389bc71e7cb6a862f1c95377e2708e5e953f0fb418d4a99a14242c425191fc949728ec40d8a8c925b27244d089c3125a2672522ca4b080a291252fc6312b8d2976285937894b35c4c2364a558802100cb87483f8a4e08f43ca9351107e4d1220ecf15083a0c342384a518b9e195a527c60b2bf9292631588d1268928f61b282a29447594c15b965c93ab0ffc201815d02be26ae518881b1515263e30594889313173473949858f36153220ec41d06163c5423c49478a4214244998f051295225e44b8a990f3e2a7a44bc7990f362a5a44ac9851036263a22ec4010806378a22cc4590a5a149c5414459931a147c4c9441d883a19044d5441d94aa29642838947148a091c20e8a5f0f2a4d1446688ff0806100422c8a51278a28f4a44861113a91076201840108b229449e28a3d07be151c52c8507128e091c78a8a49148a26ac06b854507d61e9c918871f13121e340da841d14ba1e6c66089d4883b521c35f8a23149e058c20e445994b2141c4a382471e2a292452280d70852377c303845d08b202dc4ea445d912a225c44c88d11d1611726efcf15149229142148947004215e4009840113aa032c99780b71d5240f417186112012377c52f4a59948a26ac0108013019610043379038935726ac78a8a4914b2251c74c8a5f1fca3c3c52a4fe580ea251a74cc94700ea296478a8a4901ae3a6452a4f1d8036004c0404e999d32294412380fb0c5623449a1850914953a6620084032aee1c7c4c484fd0a0e291452a80b51d313c563248f149e1f035c12380fb0c5623449a18f0f2882141c5288f05131122d620588b527853c561ff840101da11b2788d1ff094642ca785d1d1084a3e62783c3ff080218fc2364f05838a4f8277bc5290a222a4a776c4012072298a662c56b0af210046628a629dc703b4921423187361b041f4836f06da08c40b896430f193b3e360836d266256b275ac6090ca93ace125944e9d533f9487f4e9f84965622743c52d179d39de1cb95709c8f05ac2688f1c9c67003c00681ed03a138ae3c684f505111d1e3a887470f19387e121824916b537be35687069bab11846ea4db79b1a0dc2077c46901dd36362df86cb28cd3316312903899870e64987413d8d6a04f2660c1b50a4a02e49b94cbf847a143c98d4bd98a16149428e8bd8997b5a745fb4b5788aa11247764aa38a4e08f49a448f589aa1c22474c5bf0d7e) (q (ReplayFast.packedGroup 6 0xc341ff846f037a24c4154827d141a281c205932f21c9237e034801b0e3215cc151856b07fe177489f82a9265e3d92387c01b0e3215cc15181bd07fe100446f870f12960c34498895b084246b444f866712f226ba498c1bd07fe1084897470f91be01a481e80c90dfe006c38c857305460ffc498830d227e1c3c4adc07712be09f44b0493192e601dc4e148df91be24c44ab471981920e5c38c48df80ee01cc49b47198e32237c4a5c9c312e606f400d856b0ae6004c1ff80830bba01dc45048df8e32256c06488df09ce4cb478a930307fe100c40d894b12da01dc498c0751261237e98183ff0806206c0de857d0ad615e42b9822d1e0e252c4c0896b126225a403a88de930301dc4b6c1bd07fe3e4420f86731f35252e98181bd07fe255c49b90411295256e38c896d12b525e622391b492b70ffc23781bd0036004c4ad89e5133a2774041807711bd25b606486c10f560ffc201881b0e323c744b686730e0525b6009801b01064cbc1ff846f037a032401085790de60c3416d932d1eae41047b2810d22b60b84810494b80e63e42499c1bd2aa5237e2058f9091433e4420f8f9a913f06f41ff8897884210948d9489584924ea2427d6111f391c6644a80c902360e749958719037a100c427833d21152256064886f86764caa427c1bd291e2a0a38cc41d265912c69c38a96837b06f44278971112a213c43784b10e320dd4064801b002626f49b583771462046c0b4932d061a02044a795e500ea490a44ac84f09621c64064801b00260ffc2018895099626f4545837714621aac08d932d15063c541868a790102253c20580751f5612847d04895909e06f44b8486f8afa15ac2bc857313d912c62be856b0af215cc258884f13d912c6258886f109e2a72437c56b0ae61774427871906ea03244de837714621b0439c44b18ad615e43978623109e1c643cb856b0ae617741ee81bd01920ffc20189bd12e22a5c26585cf2686182c54592052bf63c948f388ed0962290a427d3870e311ff62938e728e33006c0099281265e1074996856b0e3215cc2ee83751eae1c3a38cc013148a0c3c00d8081083a4cb499787190e1f26d420289ae837b06f4325886f109e090caad88d111e61ff41ba801b0ad615cc38782a30bba107452283d3265e3d5c496486f8ffa40f40bc83ff080621ba0dec7fd207a05e41ff8403037a21be40d84d4837b06f43878a44837b06f41878a3506fa270a427ca3106fa26f23fec11303791ce63d295f88e1f0de41c189a485bf035c9e841bd804206f42bc870f05be006c009817900fe0ffc18a8739134e24dc4d0899d00e60b0c7be841f0ce63e0a39cc70f062a4cbc996801b002605e403f871986ea19cc7ab470f8036004c0bc807f037a3c5420e83ed06f20e0c977936d126e102c0398b37138600842bc83ff05ba4cbc4ce8f7d1eba0b8c3378fa88d073cdc6f34551909e203a28cc42522d9145e3ef886e85f709ec17d41bd837a0de41c189a506ea0ffc201881b01920cac8f88179002638e426a903c89cf1b041b841bd878a2912064c1bd019228fc1e684e714da145c34c85188a2f06f453485170a3306f453745178a2e06f40648401080628fc9e28a668a2f29b4273851f130a233447f879b0e1e1ce2273ca63037b10140de4459a44e40a20dec9e114da11643ce81bd1512100c20080c914824f1453f84e7079e2632273c1b70a32227a22cc1bd1512032452083c9148906f60648a4114da1e44341840308024f1453f8517150606f4a13896c837b032452083cb1319032606481bd14da1e4422c84e71506148c2a886838c2227822a8ca83131a4dc4a44931f2651142e81f91f889cf101422cc50b019229b40de8993131a1a6422c87910e22139c8fa8739040a1a0a273c0c914da06f44c9898d09ce10744c082c312f9142e53681bd14c629a49b884e78e2209248fa445d8c624c220dec45d14de11741ff8403037a206c5468a6d1512139c54992291539139e22e8a890192265c38c83ff080606f440d8a8d0a86142c5368a4b07be154454e8a7d0f36153446588d711b621b431c8a1d09ce107238cc5071e0a3bda0dec45d147603244cb850b14da292c1ef81bd1e0a2a74283853f0f36154453e854d1196235c46d886d0c721c6450e455188ba03244cb84010806368452c84d31e3906f622e8a9d08ba2a4c0de8a3b0192265c2858a6d151214244c288cb11ae215c1d8855110da1c6620e837b2439154650e82c313f1142e20084030e1a1c646d08a9289cf48741c289c88193117406487110a15032622e81d30aa21ff41ef8a6d0042004c5258a6f15261c6454e879b12da517c465862d11724d8453e93e108f6032433784e68ffb1ff4297852b15111ff6537852d14c5154622e943b0e1a1174285c1d30ad600842bc80130a16032431484e788ba074c29e8a6d08024fa42738eec8a1711740e9853d0ad615e4285830f0c52567c52293e9264e3bb2285c45d03a614f453684012e56567c9f48cc509cf40e411e91f514dd117644a8a6d09ce29540d9845d0a0e142c2a8893324f62a1c44b84032462567c2b5857908024cbc31287fd06124cb445088df01723aa41fb8a230226590246fca6914c22814535863913112286536857d0ad615e42b989e113da27cc4ee85cd11411ff62be856b0af215cc52283850ffa4c6446f96649267) (ReplayFast.packedGroup 6 0x22762e780c88fdf403c1718fec8f230984132868289b30f6c26c473d9446595c79946db854e459a358c60d0c1227da163c0ed0c925b0a011ca11058e008c9c28a00858f008c500824914210b1629293188047272c4cf82c512ba0b1c4fd889f00460984132837d07ee0f44358892f29f245a2358c2c713f60b144ae837d0d620f444bf83d3143605741e289ff04c60d4450481390a5a41b415487ee8d630f444bf82c512ba227c13090f306a224c482e42c787ee099c13183db141647c41b686b1115e0b144ae8a1902be227c1e289ff0e221e441638a150db61cdc4e546db913e247c48586da858f0b144ae889f061e24ec4cf823f00e20e2492842c584ce098c1628cc313f50b1644f83c513fe098400f826300220b1c1d283d307a2286c4bf89cb0e2206d448c947d27e224dc49d80c7016624cc40089210e6e28544cf82c506b23f74171889d0e7924de1e289ff07a6286c16383a507a225fc48c947d139609842b6801f0af6098c2ba8265061e267c50a86230c163d9c95191670bba0d642e7915092330f144ff83d112fe06d41e98a1b0e22272c44f885d10ae200448c893312760c3c50a87378f26182c39b493381664f8c50842c787ee267c50c889f04c215ec132837f058a2854b9685cd21de45948ec8eeb23ae0b8c4e542c5878a27fc1338261003e098c1328011061e272c49d83d112fe031c0598ff7200a40547f082c7058a0c8418f826d04d60a0a498c1391411227e44f83d112fd24b633985da913f227c457c3d31435227e0e9889f115e24b2497c26704c20d52496c69504ce0984b8383a106a922be44f83c513fe06d434a826704c20e94504852d06aa272c09b88af1002248446f8a15061e24b449d476d89a21db2496c1b51422280c3ca95f091bf1e4c4c748af9e32284244fca190d3228223f7c2370fde4c82240c1cf090122762968a08912b1e747c2476d8d7e50d40b58253061e0e94b67929c88bf0b0c31893650ca1013e009804e8817102c44c88af08be1db4a4845178a2e51d241ac79b28b9202625b8e108ffb00e42c992ca8fe70ac415b90c48f7f0bf418947198dce1bc43c6470f813a4ef232ed4df021249a402b805524b918e632e866b0d0118d66c693b28c4312a425191c28afb1af42e24579856241ba2b9c0130e4a1ca4b6c456bac7e3e3c33f8fb48ac716c497344b58a2a14b42908d7e896308f411d823915d5120613382650e560f0a23fc5270e75107628284ff0e3e14f2201c013045a039c07581af01fa06aa1ffcc4d171230dcab18c5284b7137497d41bd861e0e9a064c7a11c7901ae2cc862080370cf438140138ad615cc00d80130afa15e44f64021a9b63d5a00dc01300d6006c4e68631270e29141e883d3133a25f44fc85cf0ff9006e9c3841c8027096c0649387148a0e84010825b048601acaad88d111e64e1c20e932d148a004c2b585730c96177499790c907a624b2009c02102f201ac32581bd003615ac2b9801307fe100c2ee80831141100e95c938704b700840bc80130036020c2b5857300d6192c2ee932f037a03241ff8f65137a4d0c12d80770b9e04347cd8f4307420b9c9dc8a44804300844b88f1d00d6192c0de80c90ad615cc20185dd137a2a0c2e783a3238a227c2518f9b03364242010c47f270e1074522806b0c96032418a83a5004215e416d856b0ae6177499781bd07a6188c089889f109d11fe03593c3270e29141e883d312a625d411e8a4e880343ac8e682e322c10a163cf948084b727540de894f25d601cc11f940a824340ac036c41f204101ae142812100da01ac38c840104b64e1c4a7425b88de0c3412d848104fa11fa240d387142511fe9c38a13037a03241ff840314f23ae441a87f1109251c454584cb0d7e133c4b881570482061a200ca45083a006c2b982a30192004c1ff830f1282020449e903d12da09f437f8f6f083e3dd2142c12100da006c38c8573054603242b589510bba0a142588a45074a4cbc0898f56850b1c6451a806b12e6252c0ae8285148a24cc54b428587420322090c0f100d6006c38c80130102048451a896d2572096e9c38a308243004c00d80f1010240f4036806b0e3215cc15180c907fe048437b86ff2a2a096c7d38f6f05564cbc7ae425b80d601b400d87190ae60a8c201841f1eea3ecc12d8285094210047e1866f150910062018fb3094219e42008fad0b2603243678562824301ac009801b01e202042b981bd0ad60ffc7c8841f246e3e6a036c06b00361c6400989c3134a01b449b8081019204844ab89bd270e29141d2896c824306f40ae9445047e1fcc31580fb2526034c78389b080db0c344d0806d12ae05740de89bd2aa64dca036c46f136218e40648403099622744db406b8e320324201870f099622544e189a5136e26d44de806b08de0c344d89407134101ae0b186b90a860f8449781bd0802100c49b88b500da01ac12389b11e2a3c1c4d080d3044e26bc28e854f119e232c46688b310921f0c47f84b5096611fc1b081210b6212044dc93c50a0a29544d3870d139206ec3ca948b0f7e498431a8808912b1c3c00d87190ae60a8c44a88df12be06f403a8931129e252413e893d083a38dc283894691bf01d44a0489581921c3c20184cb0e32237c237830d061e29144af895b146228ac51489fd0f4622524afc3a30191256e00d85730546)))) (q (q (ReplayFast.packedGroup 6 0x6dc187802107a627c404182df04c60fdc89c86b113b106de010808300460bbc18989d3123e25ec11d83ef10c620c4317418780460f2c1e68481078a25ec4fb89e713a608ec99f851b16e221940db886b10c62004443883103b64e8475c80311b8903e6010826304ce273c1ed89e30106008c17780190022061c07c893f13ea0e244a086dd062224e403e83f712bf01c47b646dd80420e2448f830f12f6274c11b86dd13bd250601089f50106008c177826313e20c4cb9685cd07ee44da0c3c57f0ada15ec2ba89cf01f2565a041c6db004609f4010826104c6020c0c38f56927f099c131839723e1020e00c8011010603e44e74791a1220aac82e46db8ce6033e2b680ce830f00841318267004609f44e783db13c603e44ac815f06ea0fdc1cb89d313ea09044a086b30562573207cc26704c60e549874021830e043401182ef0db60fdc189818700420984131826512d603e413e85db04c609944ba897681f30e541d18375004603e451b8a210f3a0fc443188311af211bc51346db8f22061a16fc56d0af60f4c187862281f3008c1618a1f01f20f2c24083c5130628b44b78a20830f008401182ef04c2007c132801106220f141fb83d105be031c0c3827d127e287c4c182c301663f7c1539004830f007c008802305de0c441e880c707ee0f14130826304ca1b6c4bc895f217e3f7416181868db7098413182650bb6098c13286db12eb0b8c1738ff28f2325ac08987908bb73f742ed90ca92d7008c177896b07ee53ca4b5c02305de3a8c08982610ada098c2ba923d1ead1e46086826104c63d9c4be82650f2225ac15689639fba176e17290be819f15d42ee40218042008c17780cf292503e650f83cd1471033e00c801129b60f441fb83d3078a033c01089790046099c130856d04c615d47b380f9061e176c8f8896304fa28cc3058a3892c7008c130826304ca430485f82c312c503e60118261003e098c1328011018e03e43c8896b05860ab485f40cf804225e401182ef00320044067831100fa0fdc4be40cf804225e401182ef003e00444ba810712fa0fdc189891f019d25f6130826304ca3d9c171897d05520accb1e497d84c609947bd82a71ed525d6010897912ea044c3c8497980460bbc2bd86692c3e157236dc26104ca1b6c4bbc26304ca25ca4bac26304ca0aa486b8973a2460b848004971ac3a58dc7ac402180460bbc01083f706220434010802305de0fdc189826104c609944b8961b0cde59324b8c02305de0fdca4a496f8476146c5b882e510c925b6120936692c7287c1be89628043098c00c8261002200824b5c26104ca5a124b4c3492ded25962e8949892c3036472782af1c75257e131826512be0ad41538fff05c244824afc26304ca2574170911b055645924aecff7055640aa115c22904551fde11e87f692b708f487f435d89360d724abc6b5280908c63d6823080a71e6402944e58486139245dc249117525562c58ea4927724ecb2045fd860217f24a1c243128509be01d826e92a71e8caf7468d8d1a471a1d6c1312d9502462c9809087330e641d649518b165b9203dc16700f5253e1248aaa929b1aecb64494b8f465a9a4a4c09b288503a600982ef004603a24a3c0312d15251611e931a8fef1e54a0f4789846e1fda2fec5fd0f11250e28e854e92830e1c9e5493d8d0a381249dc2b32c9124d6295969092671e74aca491f821a247c1eb826104c60994b9886730226597a48fc3d713ee27ac18789d3123e4c62309c58f0c2524c62b6857b1bb124be11e85528c5f3ae423789da8737099c131839b23e10b7e13382631985061e4c380b3128503e64a189d112c601c43c84023830e03e452983d3030e03e45298023058e29dc184894d01ae27ac1858a950c5e2a6c95b83d1132103e601182c7030e29dc00c826104c60044497830d0ce625344dd80d7048a0b7c05580f90c5602044348f5706ea0fba16fc931030e098c011892f061a26ec33982df0032098413280110102586a498c18704c6008c497830d137619cc337801904c20044040964c925f0b7c01182c7030e29dc1338263152a18bc54f8113021a26ec497824112de24c49dc837506ee4c3c5174931830e26ec130856d04c615d413285dd2c3524be3d08023058e061c53b862f05be0984131826527225804434961b11e624c216fc9eb030f0b7c011818701c25b0c3168309061a24bc4f889d30f3e49fc43488f314a124be16f8023030e0384b61826304ca0434089830d04c215b42bd85750bba586cb2691810c450b7e011818706124e1c4d44187830e24d41238933270a26a20c3c023058e099c00c826104c6004449782df00fa24ec7ab8375291e25145238965048e01c494987dd0fe2061c0ae815f14420f6c526493b925e24ea16fc92f05be24ee2e38673270e008c1638945148e378c52b42df85be098413196c107463d5a49bd0fd2c6524b615690c485bf24b4497826704c60b7c4d489c5291e51bc1ba837b12aa4c3c4d1492d8ada15d449642df925e008c163826104c65b047ab8375291e25145238a5b048e1e6c03a82de9267266c011830b126a270449b8932899b05ac266492f925e008a49bc3d512ee4dfc29089b29267266c4e3942b136524be185892e9263171c32b492f858e11e248fc51f13bd246606b8f84915f44e48eb82ab21e1227e89982ab2395) (ReplayFast.packedGroup 6 0x394a542c3b904692a0e1e692e494ff1d243a9878c94fb1bb437e878c94f74b5c4e285f514a929e61f5808314352876110822d143a069a53bcf3908424082262c063098929d623092a894e75514212841f1f51146653985191ef929ce20f84211f0529c6317870294df06340cb823494db56e48244a6bacee40aa534c5a11a7928f62e08a3c94cf02cc5dd4a5594aa188a532c17d215d298e0be907a94c31b2c0ba89e705bd296e20e853894b31b5c8c140f985461b7407c823483ef1df43b9870283d707dc0f5823494af092c42a4a558c5e05b2529c4bf082d29460cf818f0469293e0c881a10469293636e82349497042c08082348b0b292c7f785851fd9292e2c5859120a9291e0419296948b2c7c58e8b25280e2ca2521cacf159a0dec56c4a41aa660d5251fc595276d28ee5f68bf517f2501c5f5464f8066193a4d9c2e7136507862f481e09473029405089dc945728ac51c903505c245ba51cc2e305ce401a51bc6632af528d627c822a94670f0416e4a31ad360fca2b9c3e70ae61e32517c08f136528b67f090ed03b24172515cfe321f20b948684a29a1b23fac1729110944f463c08c908e8d2f157c34b85d2898b1314a0d4a23814a1102510c221279d287e1f4816904690bde31882f6943b05240a880e8943709440708234943310dc393971108d9285e3338a158b325aaa509c78d0002498a508c5972ab1283e0748306941b0bf44ac4a0b80c2017411a47cb872221443e54a098ce6044ca934a07877e08d20f1c1e3046928162228dde94071afc26887049403280424d84a72151280685190b68a1f143c71b49ff814608d24fec6c12ad527ee38891ce93f316640b796ae92d7585c7b04001800225aa369c0010da5197e000865e8cbb000432e4639800218e2027c001009d1c6600087189137000444d49f7800238aa144c001051127d60008eb28e8f00043a340138002004a4f9c0012499068e00081a293e30004adf48bd800222f208ec0010239191e000864693db0004b0449eb80024d524f4c00125a9051e000814693cf0004947468980021a22340c0010d01279600096c4854b000415249e380024d8a4f0c0012d51277e000948693bb000493349db800248e24ecc001257519c600086708e17000438549d5800236ca345c0010d15274e000944e825f000409741b7800206da4e8c0012819273e0009300939b000492e47c180021f024e5c00125f127260008b468df7000437d416d800205b24e3c00124a91f2600087c8938b00049274125800204923c6c0010f1908d600082349387092c10f81aa893300043448498938343841ac90c4883300044b584188a1f2f8428749bd806600c482e49bb8b6e534a4d6c113135926e60bc9358936f19cc9c440dd84fa03724dac3c505b126ce3dc8033298d151e2b885690bb9144e002925a8003144c000854719c124ae172892a87034994438883b023219eca01859324ca1e0443b83811dad26c61718618935f0f5418d49ad833202124d5c5952c7126a62e585cf171d269e2c48039080d1e0693280390f01269608683149347240c2cb93d52ab126861c28cf8932b164c99b95588a27144c1eb8994933f0de4679454b807a361c04045138a96151c4cf8d511ab6144c6a2499f933e147c2848d548a1f143c5ea850d1799267e6a5850d1a85143e28785271aa926562a58547132a26764ce85212c1926765e685091795266e2bb85690c49152e72c866f0a95265e0058d868a97152c22884451de1152e2a3854b255611442298dfe932b151c4ca8bdb179e14445ef49958a8e358449a8d4481eb08fc07a49938c92152c1f5953c93231e143bb86450c86263e4c2870492c33afc4b0498d8f2a4f6a4c4c3492e4111fe3c9860b08fd19b635c956c8cbf19b432f498787a20c4a4c2c6ad0d4e00624c1d51f25f5021e0fa808685f30be43b493e4930302cca2548db8c62236a4bfc523263125f6172911892f300444d68405136507763fd81dc92ef00444cd496f810606a24b5c06324a5257e05a92828aa7148c2a94959814e180c16d494181d6007a49cc3952831247e12391f4922b1e74499837b0d6a52b2205c7850eee1c0a07ac0d702be01cc20580f491b7148c75a48878b721772369c5bb2bcd004e00986d28d4b004c352428d80260a3207ec01301f9219600996ea8f87004cb8646c380261b0a0e4c01303911b7600994148d63004cb56462f802651b20a3c013028d16060098f2c8aff004caf4457b8026593a2b6c0132be5120600995a487c7004c93742df802651a2133c01327cd06de0099420830f004c988416f802624520b6c0132565058e00992a681a3004c06840f9802605b2041c0132465009e009816e803f004c013401980261602008c0830042008c177801904c6004407c8187062224e41fb801f13ea058c4ac807d06fa257a00fc021030e24e401182ef06220f444bd801f0022031c1fb80f90106098c1bf8ff7016a27620b1c021030e24e401182ef06220f444bd8239078a27440da83d313ee03541fd83f707fa03e41f181db13c6150c0b187c304cd061e07c80830042008c1f1857f0ada15ec2ba80f1030e27440db837506fa0dfc1bb959713ea274c12883d107a60ff4187897b13ee27c438886310f26076c4f185430d72236c133c8cb288227aa0edc6bf1c8e13441a88704836f)) (q (ReplayFast.packedGroup 6 0x1cb6277872c99df30fc1be8ceea07f3e648e882b721d933ee8618b43207e33ea864ce5d04ed430e0ae896ca1832c5461c8379183d42fe1de83d9038a4b02854cd171b0f4e1c6a24bd987b20cac6c34515933a35446a28515179d26765ec899ca147428c5c3851d1711428e29095c0a13b30e462b8c2d171642663ce960a8d031a0435750978a5e2e2a010c66f0041410601c8fc68d8f1b1c2e2495d92ba3f8281fc15f12d909ce0168272a07b2e3c5c1837b170940d683e918b095646124b9c97321950f0e1ec832b0785403e17182e7201d096e12d84daa06707a41da83d89ebf430c7af4f598aca15c4357457f9eb215fa818c2c318513fbe29d8ef187b20ccc7784cf38106007c09281aa95f7180416c48f5a00e1a0c15982ad12c63d9a3f7cfb90566442a24ccb13161e2c549938afa885359d45ac4325a43a0c9441a41bd9e723d6c1738f9c804304342148673004206f43d5846f02260c3c33289df0fde0e5c0fb82f106824cac360839711e910a60de80210f560c343328eb513bd06f608681bc81bb10a406e41bd8ce606f4089846f00421eac1868103061e199408a849912de3e4435f83452e91126692494c307ce0d3c1a68345079a0f2c90f853d207223046798499270e345c7a5842524753f8e7f682e521b53ece1a48700837b11bc0de81130ce60c3c3f74ed798b2294e9c38c3e8fdf3fac03287ef2cbe40820dec02108de0c340898673022a06f21e0c00114a608d219ac1f7243e27920dec7ab1fdd0086237830d0ce6199433a8021037a04540818113021a3b5c0ba86cb078225bc0328371066a0f6a1e0c3c129853b5e7c8834d2482136c7d141bd804206f41a28ed683731f140dc82789f23105420b856529ed3b5e08a8113069a581a4b7ce050a320b9453941bd92de0c3c08681bd09ba245c4f5d161239a0b94813496f804204540818113061a25bc1a294c307ce58acb03804714de09e4051941692df0c342379249022a19d418786730226043448b81bd1fc6554476b8f9b083e3ecc7c84021822a19d4332830f0ce6040c089830d021a11bc01083e912de40d44f5806529f640c4aa149eb82260434237830d020619cc18786650cea0454010896f206a287c80584d302d20fa4365881b13d61e340999032a06b137480550318efa2792800c3e92b22134c36595490f1a0194819496f92de281e50383e91d6a0ee47764ed780ee2d8ca478b5487830fa40ba86cb046a0f043c64a0787d20b644f886011dad25be1f4896f143e05a496689f109a60fa45034f37a2120ae47b04c6d9f7231b4907496fa4920fa44b78f37140f05d450392729e6f136c8238b67167925be92483e905b20b5c4f8856f002a05d494d84db1eae411c7ef4021822a19d4187867302260c34086846f20023cdc1d39031068e0084b2f804904f6019414f829d0b8203642b889cb002a005c505896f09a640ce11284cf09f2125a818c7ef2043310c9c38c329e6f044c08690070fde33d26f3cc25187e0dec62f47ef9bce3cdc22a84250fdd379e6f384252c31401e8b3900705ca47b2803cfe105c6401259ed1cd167a43aa800c1150cea19cc089830d021a11bc7f74fe3922e3f8a7f9c16b0d993fbe7d98fea9fcb3d5c4b08fe49f673ad47d983e70da63ecc1dc84189fd73d9453982e71c093f964e5829e9fc755447efcb111886311ca378c329f9f0ce41a2836e9f6b09447a193149f670b6416b856f2b653eb63a485f50c5133ce6798d4f19aa501c69f4fab93ce3b6a7d4d5b71db51b1636293be9f4f56ec1ec4fa1814652a2152cc232d7a0a923c0c4ad0f013e0e97285049efb007416b44c189821e327bac60500313dbe111822f034d3c1e78383d89edb028c16e4f6b8b323bda7aec5990c493d6602181ac81f316e450580f893d3166c3a289e89ea302742364f49a54a0622152c5b905493d0e0a884809e773cfc21090309e6705f40a24f2d86560f6278ec7850eee1c123fac7f524e51c961f3878d0f921c92361c6050d853c667ce842123692a1654289f09e2b293c9584e33877a13cc7194f0786660f0a782c7590b3e3bde44d86229d6b180475a4ef18e5654820bbc01502ed3bb611a8ed786ce1e3275fc00b01953ae69398e109d6b0eec16c4eb38d124bca752d0491cc71b5c82649fd8f5a27f272cc7ad2661393e000841a9c7b282c14e4e3b849a080a71cc9cb05492d1e3a58b46876f1df41db836e9c570e5c4c287029c1f46041ec4e059e7610948194dff83da40e26f1cfb9084a483a6efc6c1072e1ce26d9c7a513bd2af655e8aa09b1b2e1c42f8c289b0f0e549df4abd86f22af26bfc379184935e64e582a29ac308f411c8ac49aab0d943c64a01895228025aeca01095a2d72392c725003115262a486c70031350e7f1841f1fd934f626e8cf9a43e135248fc247123e1d9c7074ce1abb63cfa662c04528b5330e1218aa499831a942054be185ba2a3e2b78a8e979b13543d2921e96e31a245a6c12f25e52d1e3aa878c966f112484e4b299fb2111c7e74aab95562c9625484ad23a92aae9238a9f894e423a54eca9d1ea2108484c4a9d884a107c7a44a9ba12e10847a746c58d921b1400c4a9785ba2a562bb8330952717fc3c64a918c064b944c281de951f15dc3664a8da1de107c8724a8ba212107c87a4a899ec210948844177803a05da543c3b90146) (q (ReplayFast.packedGroup 6 0x43d461d51ad8ed24faa8c2c6311835460e3178e989cd31184734943696930e0c1bb8b48a1fb17cc7ae4d2b9a562d7a1c0c4ad070126ce591967f17e50f9e4d983e696f32de458b90fd18752de6a988b78a2df15bc2b385dc936726cc637837d164145b67968354a08300d482045c5a30217140b6516797c6173c5c54dc180663702783d1811e0d44de652948f19111c063be87730e0144be2728c76983332745918c8528de32625a0cc37291e31322eac5d51682339c1be82168b07160c60c51118c624f725f3c5690c4526a64d48be70ba22e32886cb8d18ba31543fb8c2ea1ff2e3c62b8c5f10be30c287ec38718b543d62e785cb187943c62b296f8a1c3003c97f50dba30229fa800d1fd23dd1a5e2c3869683b70e8c0ed44038442100a2abc2e10aad051e125814699f7149467d4a1b8042568a4d8c59113611ff625687fc943314bca16492b806a24aa321c6431431187e1f58a1a8c3b187c30e89790031036613d80d8900708dc4014fe5894a52c27e0c1130fe539ce2928e729f5f0b9cb9149e18496481a2f9c5f313c10b7ead382de878756741e14f759932523c6424be58a522f9279ecc8b19f62f6a6c9c38915d91aa6354967c905b19ec41648238fc2208a0c3c979030d26864d08ce706fe34a259fc3ad06a920164028c428b07160c59f4d359a6a34642948d249a7757643ca8d3a885310a46c94dff8ade36de00a929a885310a41c183891a65364e61c8c57070e2c526c6d1b108423e624cfd1e508423f024c7c99f16c504c60988234900b363462445d5900a2c4a146c5d50f560a344c74b3f96aa0ddc59f4b4187060ddc5a04bc58f561c0a5d8cbc506fe2ec26bfc4551f3933be6138c1506f630c25afccef16bd34ae6bf8b1a8d6708ecaf195cd0d66307267dc52b0a5e35ca0c3c1871ee928be2278a2e99f3147c68f4cbd84862d5263dc52318f532be6468f3d088e3d12646c45508923eba645d45519150a26097828899173b5428f852117a931ee3ca93472b0931e6291851d1a5515262a4878c965f12241288a0b14364a6a58fc355079a0cc252eca0b253529168728ca4940f327464c8c85193e4de45cc49e5992a148c64249cb89d614da4d9c38306ee2c7a4c1c383291d2456a478cb491cf523c59541539662148c591414b8296054c00f47f3acf21fcc8a382a922111b0e473929e88df1e741f8430f8efa1b0a186c1510292007a013c08d1365008618780210ae6272c3398675022a1994081810d022619bc2378027061e0c340108983122a0fa40b496bd143e4bc40929000922b25a448a49839306134406e89e526560cecb5e49e5940e3e4452289e5270e0ddc63a4a4594d6115453949cb8ce619d408a811308de009c187830d004215cc4e586a9122a2914a8f84dd1f4529167ab954909b63e44aeb49cb9306272c3608703067a5a8c19349cb9396281e4b08f571fca38f414f81f70e8a0ef496181c507b1272e1a78cf893071c1c70692db069e1b047f24969ac96324c1bb8c78929b547c6db490da1d6472c15b8f968d531aa46498383165d1aa61c28389164115ce5fe8bf32c52148c2928c0307ae2dfa1f3cbf116160de45f643c185660a9c7b840dd990a4e1c64c404f8c7618f44c2840a804f0084187830d004e1e9c354804f08de19bc08986650ce60dd41a38349079a037448a839509b903761ba83a31bbe037438f8a7d0ebe141c1e083e721e2364a06ec0dd291e318c63d8c87191a2974642443d84f60a7c06cc0d91395013e010830f061a013c128846f02260dd41a383a3072a520c486404f804e0c3c186802108de19bc0898673009e0e9c19989831f4649c421e404f86ea25dc02783492c425bdc3ba8507148a0f042b98cfb191d1aa61eb8026809f0fa4360804f1e3e25343a286a9030e36ca3e4c56f0aee1b343e4490d92d231a463a8cad280e3282013c02706ea0c3c1868021121a0e5448ac969191e31a45fe8c75196a09f42e8891492d3523c6378c9317e204f4631490d8746009a2b9ce3713c9037664c8c6917fa31d465080dd195d143e3698e4e887b547ca3c841487cf38dc86d8b2b02ba31d2013c375061e0c340108027074e0f9c0818665022a19d45038ef121ea143c48643e7861e009c1a383a706ea09341f4830f004211bc337810d02060f9c45f8c8a87cf080c87085070783072c71b8b2b00ee2ff20e5cb2100ee2fc2013c7ab004225dc187830d0cde009c1a283d906920e5c1f385730b4a072c376846f0206199408a8a7d0e4a0ef41e08e3d0af9072e0108977061e009c1ec857306921eac186870108de04343be896912b23bc478381cb087925a629e90371915009e3378113004225dc187830d049a25a41a4846f021a040c33284d5191622fc37f8347068a0e5c2d28049004e03642028cbc804f1bfc53e8eb5004d22fe9548dfe804f08d41e08e3d004e15f445f80a89917327c6428c992676325a4f2cc8b18de318ca038c8692d3044c237867312d21eac7d9877d0f0e27947d145738f56198c3758572a1c308d410181570a0e438287cc4ef0a6d243665b8b2b196a32944868ba29307260c1ed50f5991e324c5908c952af23222878cb21191204e45cb50e5ab065552870d0e121b6323c3ca8c94a1c3436c64793d91641436e71b896d165543660e484fea12f148c84b50d78b3e1aba868c1c91445) (ReplayFast.packedGroup 6 0x3c3c81087ff8f5a0fec50986bf1c9d1fd62148371001247248b787ff0fea3ee41718f8112923a747918301138e0ecc71647f588520dc426387ff14c245bc3fa91de94c347241e08903102621448b782e3021a1b3c18d83ed07a20f141c88fa91e46298a3ffd16f2392538c3fac6db021a11e418a831b132211a41e287fe8b7f183422891b318aa4c641e98c3a898f3e5c07f84210bba16dc8d74371898e33b4214800906e23e8c9168e1105421b2c53f862686e31fd42638ced085248ec7d1928713d6245c1b88461206e2d9a1b8d549082a49c42df837093d70f4c3134987817202dc55747f5821a10a4263831b0c4e0f5436a44c799da10a43fa84c716f2261c6ff8f3713d60d3c1a6833914c22c5c58c87b30c1a172c6c5498799da378c67687f5098e2de4746923b08520ce45368fa305ca261c1848a64930f0d3c188898707a60f14a6190ff14b329648bf4e8d99da131c5bc84290636378c21483d32365362e85692110702467a5bcc9b51bfe3cdc4f582b924be43724dac9b52c45131e0868ced0852131c214831506361fd4662842907a25c0404b83070c9211e24dad24f20f63dc23facced085213e48058b3d1bfe1fd45bc831105de0d6c3068b668feb1fd427c900b19da0024184825507fa0f1475a89f12b6226d43c647f589f233b421487f495131ed41738ea48feb402c6ff831505de0d6c53682e7151113e608684291fee0c6a263c31b07a20fec1e283fd062a0c141818dff00123e8c9168e1124e6131c3fa81750d9613e44e8435ba41e3ee48a4910b1b160d6c7464ced88521782614c64922d913e64f3878d09f207424b5cb111892310c62095b5185110a621486730e0e3afc1a78e0d0d7a1aec6f787070cde29b4486900b19da0d448238de305ce25ac5884ebf8ce610a470686bf0d7a3e8c610c41b002a3afa364c30b24ad10a621486730d9230846ff866f067225bc930ceb92459497e82482e522fd30863378c20a49f0abc1568fb6a0f70ae4156914698431b243398429247641ec6108f37055a0d3c1a68a6116321ecc53682e5084a45fa83dd23b1f460ce48198a65922e0db4262836a94c34b7c532817d05ca41ea364c673085200844bc8009231a01142b280ff0d92493c18889171f460a5c5308e10a49f008418583d10d264a6a530d5eb14c1437690782b91f711b26214918d01fe19cc86e8fa30cca447c1e88311122e1b24183511f8042033286ec02119893cde7dc8f3f05ca3e02610d11f22920b947fe4429885237fc610866f201524364868f37056a493a610c4291bfe19cc86e8311060619bc01080090802245c066813102ea191e7088fa28853008432385df0ce61fcc91d84290cde4e1c61e8b0f157e1e6c61045df80121ebc18585df0cde19948058eb507f60f143c689f1136b131467095c905ce31b22efc30b0cd2177c4da900aa2db03b41834647a1ba0c4432086730cea48ec48b8fa32a921b24183809b1d7e16fc4a486469d7f008475f841a95432a845648387157d43760108ff787a20332364d549045a4ab436483709e6b3fdc79a82b9055a3ffa50cc2c3143140ce1858e99878a530a6ffc2fd06220f1416c8dff05ad38b6085835494970bf4ba143b5802a074450543ad9b920bf471640c3a3920d5478e8f0f0b720eb40618e9900ba01843498a4b076a40cc345d25f0f5a1a2a7f8c59d110d25f67f8897d21b9431e15982ad218d1b9637292609def00bc01c8f468dcb166c37286ef0d563bda07cc5e122de460c03540c5a12641dc1728fcc81870f444c3820103ea07a418d8303018a030c07c4e99a39e45b491543ad87a63a646d9831b0d7654bc1d68a4aa23745947bd82b122353fde8158f3905623fda933d5231a35498678e85b4a4bf1eb41fd89df24bb04b4198400183a20002085c1fb0203010c7d481550202042c092516d8f5a45b292dc3d312430c6c4908310a4af0f1416b52558eb2539a490c103060d1ffe79183068d470d44383469d8e0e1aac31341898f26182c05c852f03121ffc40088f31242508c328455b8d46156c34e525390a20e42928c30b2a3d493e1598fb6a49b18346a25247a70e2c3a496c3012b850f061e0892ca1e718c473944c9acb643ca263d25f245a131c26485c12a5d490e35f8e0ca483008491ec40d1f2d48ee7cb8425239548e61f283eb0621431686283c105660ad491c8fb6a18b3d8415c82ad2212431491cc59b110d48ce3058652a463173c7cd52078f5a481a914cf990e6a3e72610c07327a63d841738fb8925b24b47b046239842182c61245b5a2de166431185dd0b6a29fa070c0e12b01481e3d5831aa3f319cc18d51b3aa3a50e2189c4611f450c46188802106252f9e2bb8be6a1eb518c62b45058a0a106a49ac93517b5237e47f88de92ff314c61b897f189935ce3cf87931ae5141696186d285d702e417541f983f207b411a41c9839214125aec74513b12cdea96860b1a5504c60fa81e9046904b60968130940328045ae4787a3f22c3a3bdc7870ef61c0a22cd22708b211148114b29a1ea46ca44dcb2908aa2cda3a0c59f11361d043115205946a0a228feca93088117ee2fd85ff0df65ca28fcd48f162947b63d28702a3cf1a9429d4a938bf62a4a8f2c7450e01473e4ef8d7898cb326464d8b2309ca31928e3c601146547168b7806aa1eb174487a8d36a367)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee061822f001206bc010807b25e253ac0b5841b1f4506be1ad81af0635131e2878fa286b706bc4f580c2835f19bc061c009098e002411787ff0b6a030c00481af06364bc40b4835b17fa30045ff8bf117da0dec9c1435b835e00242da831b035a0d341ad810d20150d6e0d7831105de008c00485b506364bc40b481ad069a08bc061857f0f7e0d6a0d7c5b5018600240d68137035e2ff46008bff16fe08f42ef8abb06124ed45f545dfadaa23343fd85df07a6300a2efc23d0a4e11f6990958e835f0f4c0d785b5018611f462b8b8f18b6317c259c5e3188d11f600481ad069a08bc1a884010f6a1ecc1718a5887fb1924b5d8ee2835f002412981af02ae4a7444480c3035a04dc96683fd17fa30045bf8bed17f21e6c11e86b508fa0c244ac8eb5197e15549a68bfa88fb1ad43cd8b7f026e2aec2718cbf119e2fec45984b308fa177c1e4871f1f05177e5bf823d058204dc6018527287a563a1fec00904ca15fc94e88890b6a08bc11180c3035a177c18483fd079256c416c8a8f0dc90ff600481ad0186088c11785b5253a094c132857f0bbe0c2475a83fd259a143c8d98c6c8bbf0f4c1a683510bbe315c5c78c5b15924f1c62f45df967a2a243d9457f8d3a06b43f7809b04a215fa2dac009035a053c1178009035a1a8c2ef8009035a0d342da8021018600240d6813720162ff46008abb16fe2fcc27180b50a4a3d222efc22f001206b435180090bbe26d418882fd018606b419d930f0dde00242ef89b506220bf40d682ef06764c3c1a685b5045e030c1ad49b58c7e088c34e825306161b940d78959116b131423645df8bbe08bc38387f500111ffe38387f586a206b22efc009035a0d342ef87f50b6a030c80585728feb00240d6834d0bbe0c4417e82ef0b6a08bc00480c3035a0cec98786ef06b72cf4b39835b06a24e1c5448c3c8ddf2ff46008bf1273a2fb22efc009035a0d3400480c300424a7444487f50bbe16d600481ad03f6447a117c22f0012088c2da422f845e19cc1198009035a22ac2e3869d01861ffc4da959300f648ac45a86ef060e053c8058bfd17fe2dfc5f990f317d526d634e831b062a094c32481af0b5e0c1a3ffc22f0ce608cc00481ad11561a7406187ff2b2601ec978922b02d622d4377900b060e28ea45ac10d0fff08bc339823300121a7418d831504a622240d7816724561bbc183422f80124b34111815904a208bc382867304661bbc03d81ad0d3a0994a77846d014e3d0a117c673001205ac94e92f10635088e111822f035d1fd65fe8bed17f22aec45a8bf4830f1df435d81868fdf0994021809b297a020c4e646e587fa3ad43c6469d84424d2a2f6c5ed1591131e0a781ac8187030c00481ad0d461b92061c009098e48e4966869d001206b445580c2898f1b9491c8009035a4b3412988890f5a131c38392db06a6276c7ab44c78012094c0d68889035e059c26347058b6e393a2dac6690cb616d2377cf1d0b3655ea372c009035a0d34119890c81f303e479c469d8b722cbc8fc467d98e60ddc6444623a1aa3f9c1729102898f22ac91580c285ab0b5418340f9a0560adc7f04009801203e4206cbf7080a2fca07cc40d01f21c1c1a7890c881b03e4004840d0d5248ea206c4c301f200242638bfd16162ffc600853f0f3e172ca8391cb1f6e232ca52840d078a0f4c1848bef18062facb9386312b562fe22dfc6491dc603b4b5f44c7898603e400489b5247616fc2e78fb7081a0c2426345bf965a0e2465c44c381f2002426187ab0f8e4b6c4ef924107ce008407c84c31c1a1af43d587c725b6277c38386ab0c96002418583d1053e26d41e284f993322ff455d8b7f18064fec5f744c38042002426186a92479130e01080f900120c2c26189b5098f547c7d144c3881a2ff45858abb2ad230045f5950b01aa4c5a214d5d51e6a35fc22a82b12271042e3d291cf124103e608586690b3200244bb80f886e318245f9410b8ce6151c8b785e1001225dc0ac810d020653bc4c884c3085220f42ce800d001e177431791830b7216dc1b8846d1242110416e87bd07961bbc29e84c728fe4bcc03b810b1f2d10a6214807709f23ee422a8f3e898700245ff8bf3208e1184a9c860918060f4c2b944298bc22c2c5968b230186566c2dc84c3218a0f9c2148f0f1b6513e607880c300ee37fc7dc8f3f1ec2009c7c044c7a4162c8a261c7ad06124ba436095ad067a1c12214c7ef0c122cc41c18c948783481411a43718f5a0d3c382410b8d7e552438287ad07cd030e1e0962e801310a406180090d3a0dc2004c42906e2030c00486e481870dc42618dff01861c1c27c834f2015030e2618dff085216e406196892015030e26185b906e210a400480c30d5a1772061c2630216030a261c3710852130c38384f9069e1c1c355923b136a0cf45368de323e20b9c4e0862289870dc42148009098e130c130883d115616741a7833900523c3c8f8916f0bba460c2db89d90f5a54e459b867d055a3d347dd85bf1f1519f6838914b225216fe2c784ad2595130e2148371098e1fd400483c1201609948b78fa109863ee48ef85b70bba261478787ff063604543e28e4f208e55242c144c3a01645bc7d0933504ca0024509803b0b22585417388151e7621e42df85b7080e261433e8f0f09861ffc11a81150635284e8b780091fd2538c22a85b7130a) (ReplayFast.packedGroup 6 0x48e408d80c3165e3acc00b841b153a25ac256951481870084061867c84bb05cc33987ab09fe1c0c35d8021098a006c00484d124723d5c325825307a20f4c1e29033069a2a94510825d169a31b488f8aad173a32945698cab27f631fa27fc673069e3d5a262c66f003605cc00484d10a0a19cc3d59239069a0d3c61181f7098a092c2878896898b141433984c5069e0d3427f80210c26364c2b946138ce605cc27f86cf14761fbc2568f47084a4242282c4ff0ce63d5c26295292a5629ac1738572898b19cc0b987ab0036094c262834d069e184c0d344c587a2006c27f867302e600247ab866506161eac01084c5031a094c18583e507a60f144f88b78898b002412983e5034e131438186e50986401c50e8bf289ff447c0fd801b223e092c0b986730012134491c87ab1846288427f8d7f112e252428744ff8036447c97b816702ca308c0b986730012134491c87ab07aa080433288971d660e3427f85048c271c0c262c4c5112d05ce00d8173029e184a282c7af078e1412309c01b02e6092cb0344439886201c620433f944a40f20b9c66f00122e2401084730ce62b2c19f8173223e110c7028a8919e9110e230903919e90cfe00d833f261e5524269833b03590cfe19f85070012134c3ad874b0ce605cc0108acb0f4e0f343778f57247226841a68b2f0cca12e43c641738ce6008419f8acb223e29ac44b817314da3c2c332952914d6192c5318f57069e28ec1a686130eea110c2f4870b22364b9452c41738a0e11cc23091bf02e52b2e1e9833e9513299454446ef8dde4274b38854f119a1fec677955f207905ce0b98c851c6e32620b9c3991c6e05ca531c0211bc50cfe337833e944b2ec41c28377176900062828015002e0002377c5510bda02cc81e433fa23e19cc01086ef067e298c5128a8995122ace56a80b517452896702847308c23a2a214c44720750cfe3778429223e19cc00d802106160cfc50e8f3508aa3dda50ecabb16fe300c5fe8cc117d51bbe5128429223e19cc00d80210622190455983d9143a0ecc9878bf50ddd2ace67a8f2d261d2896214911f0ce600841858aad130e2acc29e8a24956731245608b87188630246b08ab294c7327c5cc8c99260e32121cccaf301662f3a19fc35b17e64c3c1cc833f1ead28965318c5f1596304c5128c58955b3d5c8198aac9303091c4c046ef804240f42f686ef1bce02cc6954aab86724c3a503cc8b1d0e356a214d11f0ce600847048ced223e19cc010853d1e6a10a47ab8a07069a0d3c55580c299db447c339802119da0d347ab8e098a7a29b46f1cbf31b27261c5354d8ba47229ba6bfc3110cca0c1a695d03d0bda59cc258898112b7083c4ad4cf78622199450e4ced8036094cb03441988d210625aecb5d26f5330606a944c997f1e544a24c2b8c221a821bdcc8f196a0dec63a49ff813e27fa50eca1d060d302e1729002971355242694aa1831a28664f393bc91432b0c5c48c531816286461547bb94e611547024417882a105c2b787ba84470f5c1114897912e2282309cf0b1dee184c7cf842523b1184e25387350c25177e2ef8aa098e312e44fb4c6da1162cbe7a582ad20dd2ab67bb8f3505ca2a92533ca730a320b8c7b2474588ca08d2261c7450e3103ae4bc863b0c7a330200dc673155a1eac07591f10d82006a075d23901d505ce5338ae681d719cc55680eb098605cc5974bf594ca3cd24b5c2ad227d05ce3398aad004225e402786950d560d3c7ab90c102e6088c2ea851f048e50cc38687190011130e3378aad0ce6130c4b54805981240c4402496b8f562fd2261c67300420f141e983d10c961a541a78f5709f214f4066896b130e40e423984611c0903ae2618aad0ce603ac59747ef9eae28ec3f78f3506721634492887711d6525c3c3cf87084a4642075c673155a25e402786950d560d3c7ab80090e321c343c3802101d63b5c5a093cd1872307c557c7972701130e33784c3078a0f4c55683d1061619cc3d58aaf1a792fd669e84c296f300843258f57200e13e2557c02112f2013c325834f0e323d5c75a84f9155e10944274b5f9a3e33dc1bc8b68931f263c68c4b49992a523c65b4b379a3e523c6ad4b2f8f565d1255ec7972e3d061e35e8186930f261c5c380b3158105ce55e8abe80cf05cc0334b25aa9213523dac5eb0f692c6604b8f50866f115419b46138c264b42075cabf291e2b12033c0eb00cd2a7e5928a9f21292c5e6bf8f38956f2b3ca478ad4866f00d419b4ab381aa2602557d68723ad2ab626e84c2954b5a0c15c82ad22412a3e050823495134e1c5094a6d94da114c22a91d294db40b4228902894cb02dc05c8ab9270e2aca531c61114c3425c8284a59a37a44c41588f929477476489d82b11f3d284e5cb80b5159d276e50090a8939b0114a8195af1f4d184e9468612938318443888c7a936b02740654969802a0b2a3ffcc41188630cc9938b868fdf3e7489c82b123ad1ed62c88e0925311b8e34484908bbf177c1c18d928bbf2a941c28aac8b6b005c29c8eb3083915fe3ab86268ab3005c1da455192d25a02263c6e31802173c65c437197fe0dc4601435b993a2fcc1bf8c70845f0e442a8827484472d7c5a48d2a835f3b8c2ac40c3818602e405b8ab681872f2c0598af080f7036452e40098012088c0d792f1018601ec3a4875302d6094411792cd098d)) (q (ReplayFast.packedGroup 6 0x44dc2b98d35245a0c1431183f91de20a2450c4623879a1dd401080f1098e58b481a8bdb0c462fd42558fd720ca241485c4d35868a0c1cb2891811de212d24d4c0210d062ed42118a2b245a0c1c41a91811dae11bc5949563135134b61828d549a571d1c29e4d29a07242a267fcd2d17811a2ea8c868b1a4515d601083111dc611c21c6c167071a106c2ba856c99f3131c7028c79004d33de4028bf299df381427c8a730a3225bc2c68e7b0fae21ec2034ced8d06108451540279eca1464702802714e533167b2851905c23812214d541052610a2661ce11060e30a4ae54cc1a4ce3212658cc7920aa11448274c7988aa114c90a477394e63814a0485188e831df43b9874095eb2bd4b4f4c6d976a1a0c2118a2a952b0ecc54a9574986b47447cc8423236130761fb831097b72f6c88b4bf597ea413a27ed47f25ca0b7439384fc97eb443c90a8a2f23e5273ea478b2888df315c61c8c5508de172c9ad48358ba2173c4e746b3906a1accae79696906b1accb38948f165220d461e46b398ae2e2c61c8c550b961aca5efd48f21e92ed6b0c8bb51fc50bae30882ea97b7415c6dd921a976b403cb0c42c599262e9c64e82c519692bd688782a72299253e4a78af4906b1554af688cf183a242c41a4b89929e2e2411f8aea97630b8c8094b89929e2bd45ac4ae98f2a1552286cae915d614345774b7995ce38dc57949e5a91e2792597d07308aa3f22345d48f0d151bbe69a8c790dde345a590c15316551bbe3778d3495eb091c6614ad38a6e36bc6d384b72afd15e68728529196d006e7a5857900352b2e3378e4085bf14fc2a185451ac90a6e14d82de955b030c7de82b51ec50a969d882a4927f24fc55648658d262192093c1272e3528be1738a2e8c8b1e7c9ab44118c8a104216ac67324d5039607282d495230994548430f8f0a0c3a45fc1e9117d06e623081b893d31d3c4f442a59ede0a92556c6c11c552a9667f9672951f0de48614a638912069a25accb1096a2e8a52cc8eb0ab528ee845801b055e41ba512cfd520a6129482148bb811a52bc96e82ce862f30a418b47ff925a1e323bdcb9717462e9445d8ab0829b184c3bd87ff0299239e4738b20944702d45f94a1d9a52523c6b84a19803658ec15b8f4a85a70b4c547973281f303e481f49cf9b02523c69b40f988a603e24e6c2472b0d2686b308fb0933b3e7c2508f9486ff0e141bf8adc92ff01c49ec40a9838202a24b5c95f10d516f69168ee30b7925060f881e5139d24d650083c1897612e41e048f980b6498a432c979085621921fcc3f90f612286016807890a7156494d451598be315c2938b8e89831a242604511933a144428a45bdaa3e0a742de805d08d9201e07389408f4f188c23646c78076165494c949b1355104620886c68e8b3c9c3a241f3a332112480f41e783e6079c11a44c1a60a13ac26087ee8dc712dc37146138c261e9a3ffc2b72cc11dee7d887a7056e1dea3f7c68909291e9e88091128ef7485c25091fe8a0b1414ae94515933a24d428a470ba91e2eea288c5150a2214ac5ef46ef8a3a33e2353cc3504865d0226cc4d9074d1a2eb5b8d628cfb3cf476a4653aa3e0a7c71e85bd0b8208941139205099d188e099968e85633da488b82b12199184e253849b220916d605a80f68a0b23e432944ff8bee3c9a19ac3a326b10b4e2fb8a228527112422a91f682e70a5c0b4814725ed030e15982b9221d021e0f28c2280375a3425684a1214900063378087069a19cc0b987ab05a61c0c0008979009e006c00484d10186308c510829309fe0f643ba83350ae600841ec877528ee25bc972846d08e50cd63d587030d7a1dec19a841b08c216d227fc0870036288461181730ce61eac16981f70ef600844bc804f001213440bc81d30496143c27f8e0514e62a7427c84ad027e496443b892489ff01140658f5108e50a4e0b9867305a607dc04380010042006c00484d101860f341e589cd052615cc4c38e0489f347a4a8a439197b602cc57a42d3869e021a149cf9108c23a2c3ff4087800219cc0b9802112f2013c3d5801b00121344061811b0d9e591c3fc923919ee0c4417782ff07221c0c53886bd05aa180c1698573010e0d540cb818d029e28647a183d900961cbc4c390210a163aa401d8275101a204c40c88eb0d36157c33d82931fe9021e45e800f002e04b420d80871fd50e463558390898b028c5194391a04210144bf40018ce605cc01087ab0036002426880c30c960f9412983d107a60f1427c800120660d3c1a681f71846143c88f896e8003006c0bc81730d9e131406183ed07222144409885310f219cc004802112f20f4432583d3078a13e4129830b07ca134402787ab2c8e000438181f70d7613fc0c68fab092a27c43418903005e25f431184a11142101a27fc3c507ca288434583548003006c0b98673001200844bc83d10c96030c1e983c509f2094c18583e5009e1eac26886e70d4e0d443728c2314424e8c5338b4d071a1074000425d855e0ae47b940c38cde006c0b986730012134491c8f57004213143d5811b0d9e05e47bb858f09fe1c0c35d86bd04ba0c4467b82ff198a3cd4061824b2bca053c1e58b4d02ca544c6368331153a25ac01895151fca4b2c7c440c38ce63d5c1a6802112f2006c3398173009e1eac12e8cf71eae13fc3818cc51e6a1af4262800909a2) (ReplayFast.packedGroup 6 0x6c2688067081a094461181f724721e942878a830ae910361848e9880f313e454e8a73112e01e439a84ab03b22f721dac5731dae29cc305838d98aa4e1c61d4067803648e400c810300ce0e3453780a3125a471c38c438da472006c268810304a2019c49e8695003209940ce80212d7a069c6118a4b1eae0e34024857b014e107429c903917e62e1c6228c430e7e130c624438d8032292c37384d1247249c41c683090dca0f14ad8438da472099418883010e3215f4300898480cf006c26886cf24720064081819d04a200840788067031a29bc1ff832f0f7e3d5c08d812d2c8e028c132817907723e8481083d91e8615dc754850b092a1cbc025803b04ea205440987cd11d622842b5869a865f09441848a8480cf006c0ce81f70816134491c8019020609440108c2308e2019c18487ad12b2143c236406783ee48e452087a50e06143c2ba86bd1521006e91c80190206067400d82fd2c26063453780a304ca008423884d300ce3ed200dc0192472040c0ce8251003509fe2d08ddc8037581c0c68a848033008400c801b01bf1bcc2f0401b8032008400d925524721bc43738f048037006491c8103033a006c1a98a6f07da037c206827f0a7a030c52282d3991615e464c427f86a603c43978a731c0a1154b23862281bf0d4c1f681b3026e037c13f84610a7a103481c80c31916326213fc06508b9037e355835307da134c2068f57245a0d0c939401b80320d3c00d4027a8a220aa00dc019033a09440d396072472009c0b5804918da25dc2bd856d096a10e428885390986006c061caad207d009e0b5838d069e012200dcc0317ee2ff45bf8bf9107e2fea00cd2390206006c5378021018600642f08887004e037a12ec4fb0881037e2dc86e92472067412880df04ba0c241e2885284bb451485f89f281bf073c1ec833b06124efc9744027804217842dc92390206094409283d3228a27cc38f8721076a21bc151401980420064313801b00320d340619239020629bc0ce8021004e13443d2840b1c221fbc27f83d3198a15cc0a6861e804f006c00c834d018648e40818a6f031a0674128802109a611c401383d306223b8c16984f71036225c6628550804f134c15084bd14fd006606192390206006c53780191b5e0d3407880df09a238443dd802681bf008407880df18da33e206fc4d3245a547c25e830917b1006606192390206006c537819d096a0d3413180190f4a07dc12e40198b4a134c06f92730032206c8c095710f4d006613182c90542170c7978605065e006206fc02101e248b42de83ed004e381413f84c718f1030e91c8103003629bc0d9818d026e067401080c308de22ac8b786db0aba12d46148daf062214b47b394651916054435c80df1732326c3cf89448d73401c86386828a5b00846d78c2922de05441e28cf701bf40e423080df21a112d6010847088df0674061801b004211c4614834d0c4e3d5c1f68c0317e62ff45bf8bff17d608f446d413d98ce31cc09e8ca888bb3d5c1f68c0317ee2ff45bf852d197d0fb6341842517690ab6aa4811b09a5097620585a50ebe09fc3028a708217280469440c380420f4c8c089208037067412881a702ce5af4010801b018645bc915865b24b61572061c19d04a2069c00d960702ce008420581f70216189a03cc25d1f7a0ab48a6401b833a0944b0386cf034e05ac0b3816518465af491c810302f20084078801b0a8e48ac38292f3018616cc2ce827913e60c1c49080290e1a0fb41e983c5067201e42378ca5194e2e746518c7f18e632ac633853f1ae651041ef86b908b911be12896070d9e05e429e867d153611bc4cf85931fca20146298611240101e6845906f1e96013415687cb00f111be54d8d8d133e164c3fe8fe52335030e0ce8251034e05ac0b280210036151c979923918461c14b5e8355163e0cc41e2846f0a762804676861e80370944b0381a702d6059c0b28c232d7a008420581f70216006c244922d0ae239649798fa707b211bc29d8c6d0ae6187c25a903f01864b147a7401b804209440d39607081607dc367816b02ca308c91c817901e224841f687ad1d66143c4b78a731c0a115444b8e05153a14640188e7b19de1f4c00d9252821748e41e9810a8d1713ec8fe46239eca00ec3b944c38b02130a30fcca5270e322227fc4ff28ad11be29e947e877f31e4702412d814604b41df8a9687ff4b940e78dcc833b064c1cf83110c3e0e541d19239033a0ffc18083b91f420f64972856f0aee2d1c36684bd0ae90ffe128839f004206740c983110c3e0e5491c8fef079a46043a58755124235e49168017076a13c42ba419d86920d140c9839f0622187c16a8395074606741ba802107fe292c54380a307723e84a2183d925ca17943af872f0f1e1a2c23791370ae6131c39e964d08ae4e7cb2a446f80421a2c311846f0e7a593441a82e72ca911be237948f0a422e12345c02101e259445fa89cf08dd188e50e95190b964d6c1f88c371a4a339c5de86b512c90ffe1a4834503260e7c188861f05aa040c1ca83a3247206741ba80210c460ffc182868b226e24d41fc8774926b06743a9877584a224d4269468ba45a33121ffc60706920d141ba8021060e30a48c08e0f17ce3bc40e38a0107fe1a2cb284623833a0d141a48193073e0c4430f82ef04a20b540818395074648e41ba80211352))) (q (q (ReplayFast.packedGroup 6 0x9041c380c880a703ac5d3862d280223c448585cb0f32006457e95571726207c5bf807707125074029827b07262e7a075cba312f603ac28383a5174a0b4c31e863b0f161dfc3c286a50cbe5b421d2c51315fa006455882470eee18b43c2897b074a1334b0785c70e121c0c2688581173e175c5cd43a58a262bf400c8ab1048e18b41ba83a5172e22745bf44cd81d60b4e1698b9c81d7144c57e8019156218b40758ba509b23952075c51315fa13345d4856b0f462e5c1d2866301d515ae2898afd00322ac431f8b9b01ae19045c882470c5a1e149d492b5173e1024ac544cd8a262bf400c8ab10c7e2e6c06b86411722091c31687952bbe4ea420484cd173d144e5d18b9d0ada2ac42b58513174915b65bf8021174a1e7c31695070b9e392a2b5c79f0c5a5b5446588d1113218ac47986570ad62e443248b9b1c2e108c794456b848603549ef45139746090c010863f15622e6c06b8b7f00e203ec31588d112862e6226cc5cf16fd12d61858b7f172203549d244818c12148c240938f1561120600c8afd048600845d2830911b62e42239c0190042319222ec5f314a9115ea2187fe85a317ac168444d8bee3baa225cfcb1fb20b8c7e3441380764102208c4111a3209045b14411849232f21fcc68f21d50f6e12193b4877b1f7c07b43bb810a00220bdc5b702f50dce24d8a10828312a422889a2825f04bc0a0437180664882198c471004211ca163c1a526b10206007801701010396072913d23b90b16771846d044e088411694c91c71099e20887c28383499c3088330832737fc3f940bba3660dc2043c2c503a60dd400c802101e20f441a2833307ae0f2c1d3810d183a040c3d881c10a0e07e41b3836303260b1c39e964d089e021c18092e50f1a3d7ca21859105ce022405d4087860e586c3168267010d0b1e1ba819300421ec422e857323663b5c16383010f1a1c3439d8c7b12464fdc61c42c7803213648054193803200847ef81932c99070616283d707a2040c60e8345079600641d3810d06660dd41dd82c71c7607140e0821f00421ec400c83a706ea03c41b9836523fa0ef4010832e877738ec0e28019004230647ef83bb1bfe5944b268d530c162cda1ddc0210fa22ed2162c333068a0dd400c83bb07a60f341d3810d058a0b1e6ff92e507b6006401080f109b60cbc16342c5877604341e9834506ea0084162832f17690b1600c8021010e0b14263879926b60fc40e584dd1f6d0ef62098bf48777006401083f7183a040c08a83a707b20fe41de830107720eec77643bd80420fe41fb83d9022a11c461483631a5a0ef49014439995e0adc75444138826113422b91f6882740ec2259054877f2efc67f43318c1a34e2163d20f096a412214ac24314bd09ce5d19387172d099e5a4860904ce09ca13fc01909b909ce60d93b9191d099e9dc89e5191d094648a8c9283731afc78f41a989762d320c9d4651c6e3302072c5a90b62451a067c5ab0529021e00c8021165a32cc65c946f1921006691c801880cf099c0d5401982260062011c5e122de033c2cc865b238a18bc3a340198032002401093890045006601080230bc2151c00c82510dfe1bcc37486f9010e040c537823502ca059c50f922b07960f44198831106aa16cc0338306804f0f5418840238226043400c814f00465c5c00c83d10032064c0108c231c7611c4b52928704a25af401181d302f203c4013875b069e1c6429b964709de16f47ab90211d5232bc44d851304e5009e128802309a2064c51081a70032308c71d802108e25a940d48311058e0bbc943816703a603c40fb80e507960f5c29b8da703724b9421c8481005229cc702851912de17ac0468027059d03960fb82c704a2069c0b38019184638ec02485a514f203943d285370872369a072c1f7239e039453841a9823a2d3423685712a25064e1d180238042006401189e104a206a40d683d707f24a1c1a483f702ca520c23896a51d662a6413f953f2151008e1289607073e00641eb83450692064c1ba856b04a20064101831105de008c74f80210c4e1ec402486dd08e2264c269832f1402104c1df90a88ad70064128802103da480c238452d85de008c2be80e51309142e7b68306898716449cd93ba8033044c2618019001112d625a910889ff15e452244c38226130c010938889870fdc26144f38da6106a261c345068e0dd400c8251290606a40b4971700421acc3238fc0896b28bc8f7446f93420acc309445dab9e316c3cf8c5684bb118c052825d0455103637e86ed08da29f4052868a876b13cc29c432f965220d45ef427f9aea5aca0ced007176a0abc15a85da8033044c00c418dae6e49ca09ecbf7027a329200cc10d0031028e3a687430455006e7a982b720cd006600d8019020600840ce818d04fe1ba437c80a307ca0cba051d239062245bc5378301014628cc3c6427f804217820cec01b00320994081819d04a200840d38c231ede581c0b587050de61ba437c806708e201242bd80a708da3b8c0ef95b080f31834aff40678b6620f43c6800d2885006e00c81032472006c0338a8714dd019e0ce8251034e059400c96bd0036008413f8ddd0c4e266c2cf8b1e8037019c1a78067069a0674081801900361344033840d04a25af452592390042117429e83d908de06e41da80791e6911be460903913da276a22ec19d0032) (ReplayFast.packedGroup 6 0x12dc24985690e46073423389c4809b188c871804d2356164416788150faa05ec0788113021a3e3c80f842105ce11548cb80bf2a7653948ac417b8c46438c01d804d235616441678811251220543ea880d247e05ec80f82e71a0e46641188f8f062e465c20f91a9064f19cc1454317859e203491f817b203e188c871803b102a1f544089289009a46ac17385911a0e466422a94e508c2456423a864b253d08c621284212352465c33994fc82f7188c871803b009a46ac167881510f208c4005803d00863e3c842817b2332552c2549477234905ee2128421235205ec8cb42318c46438c02691ab0b220b3c4089289101a48fca2d915905c626d48cc84470c2a39bc325845b08e901363378089009a407c08686d50462189a026c31701e2013218bc31723520f3c7c7862321c60c9c8ac82e101560b3c40a87d5084202fc8cb8dd5002a05ea026c089225a0c9c8ac862321c60c5c8d483cf1f1e01342ab82ef1d450f3e33782cf101a2064044912d022628548cb96f51c010c5e33782cf102a21e418b4327859e205443c9291235219bc18bd1a30be6188c87185971cd610942548f8f083e106402d9196859f188c48190e2846308c41ea831708ed0a7e01f819b2ba108c62d680cd079e189a0f9c03d28b502fe80f862321c646640f9864e8113108c8d48089017e28247c740bf853e3ab41318305084646a42dc8089046246ac05f901f1c86108c33991a8846319a42cc845d2639022621191a90b720a7c17e9159060a0bbc7568231203e0c9c7c78009011246ac334931d13f227ca044c62321c6464c159802d0b220b8c2f59221101a2384167808910520d52193c231020a407a118c29f05fa456417785d71f1e01641188327235508c621191a926a6044c2dc8669263a0c6c4fc82308baf108c8d4829f060a3ab40348009046627cc05f91ab0cd227e205fc4232352115405f4319832e0c62211c423084a3e3a211c42300b20a7c17e915905de0c9a211c0592356175c9408623007e0d52193d2810c46438c01e8905203d0a7e14f91a9064e4d6414f91a904c6547c8cb84231f1e4ebca4685650ade1b140d291a28c771b048f643279f1e547c599431980322a8214fc29f203e19cc4d2429fa75601849d88f8f0b720a7c75680bf08aa46ac334931d21fa0c9a05fc5b9017e0a7c9d5831900c20c9c11940bf8c46438c32f91ab05ce00b417e863b22b220ac470808d0faa203405f807527750c6633183f70631198e31190e30cbe46ac01680f10c46438c1738663017e1f3c4708c1d0c770bbc17e863a8cc7023c0469199141a456232fc5b90cd258c2323c0412501188e32391970c4610847c746478c463e3c1a28647000210948d4859d2d55195e2db92368c8f0d1493046238c464ce48d446238082188a31dd33322b1188e08996b5083e465a309d4770eba008431345f3a50e46922edc59d0b6e37da2ebc113159510669769084814b029478a41f583ea106409845cd807a540c76d809713ba4ac22c0c54909e515ee7a5963b055241ba2bcc073158115d62a185411a9915b601e810913c506a60d482348ad72314203452f83ee1d7a019c03329d20dc2289c22d1169143e01f81aa86270c4c26cc66f08f50d96b4f96a115e907461e281d0865f0b848b2431382260024337862709b20c4491c81150206044c2cf85990ace0c4c38096210f4a1afc7d1850f1f42330a189c66f0c4e48e4086837509b2044c00c85a10b320e9c1898fc106ca436a189c01906623f7c19783132001142e6478d1901722f02284c3470405136608984cd87ee00220a3cc2908f101f601f814700f9132e123922e8387089c0e1850a896b14bc2928cb6828f062c0a343b782260e1e02096b484e7006423d40eb8cce3d72064c0210109014e5d1827301922bf400c8ab1048e014c5d48ae911a218ac1c384b51749014e1c38ba501922bf400c8ab1048e014c4bd8b7f076e03ac5cb830b172203542668ba70903138c468862b274903ae1db8b7f12a6523c4658385117203ac5d343b796fe2e4c1e98b9706ee523a1c3c3b7070e2e9c0648afd00322ac4123955b11ae21b45bf973b07a62e5a1dbcba9070e2e9c0648afd00322ac45bf85cd2d9a1a645ce438781922bf400c8ab1048e556c46b886d11a218ac46588570c960e1c5c983b7172e52ec3bd43b787a62ea42408b98870f1e7c0648afd00322ac4123805302d20e74995831d070e094c3d689df0e1a0edc5ca83af0676083ca17438781922bf400c8ab12c062e5a075c0c915fa4cac0298db30e421c7c5ce8b9517421a44284892709962e7a064c0c9174a2e8c1c38ba90f2a090ca8388d710da13645bf84e505a603ac5c844d9819211ea1d2c795074a2632064cba3070e2ea43ca950711a218ac0108ab100e6090c5bf8983172e0c2c064421391a2084c9be43f39b661ac44fe438797460e1c5cb898316fd0e1e5bf838715622e8c029897b00e20fcc5d3847b099a2e4c0ae92a106fa1fb4ab088450ec20d8413e830b172113363d489df0d62377a1f9c389070e2ac40388ba30f36514c1d2c21328910e1e1e98ba300422e943cf950711ae21b41218b9716fe0b4e1c183f282bf057cb3740eb86122e5a064d22f1721014e02986651749014e0758ba70c5a500447b88d300a62ac4b6a8ba280a703ac5d385cb0c5a006457e8053172e)) (q (ReplayFast.packedGroup 6 0x139465d44738bc6320c63b89fb28fa1a5418e8ece8727519465b8cb319021c443c9873b257a4ffa0a9c309003200845958b2d163a19142e7863111ee39cc469805325c20f540a94379861200841bc83d301750de601080f10bf22ff45f5911117fd0c6601086270f5243c4b18811300320fdc26687591a790ba601089eb06f20c2418c811300420fdc1e983d1078a0e4c1748d5f1a16355c5e893c119ad0ba61748bab198e3364a308cd485d301dc27294651ab634241748f9c872700640108b63166a2d9458086310b9e08f4b07437986120c640108c4506f20f4ca8e4379803200846218c0916224444622431988e62fca0d9c31902ff008468783d31a221e4c305817f0612332c3188c2d0f5a09545dc8019169e01dc2e7865111e223dc40f88010e86338c0d984c3022645bc004806b05b21bcc7678339021a1a0a0d9c7ad07ca0e4c4c4933114ba06cc3c48d0c863305fc00c8b4f177208dc0108d0f1a0a4e4c43387f10632338c0ae83790e990c66616838300ee0c644b6827b02ae139a0bfcbb906ea0fdc682839700322d3c671815d185a08dc0108d0f2ba6219c3f880770e8e05fa3a6c1830e8f04e4686474386fa09f415e473f91ca1d8493c47238ae25644151400f802e003c94047058b2222b4451881711f61c1494c471386ae500a382c6112c691bf622386070dfa0a4c81d47018cca11ea37ec10d019a114410091f28df714f46c78b468deb163433c84a5091622b4451881711f630ac46441e18b220782114c227045107f6a5b81fc8c2b163c30a42d384820b4a1fec0ed07f91976a5b865c83e704240f9405d80ba5b82289c7850a251bc607396d284ff253c5c441ef804209fa063c043018e078e0f794b703c51b961248aff0032273236dcc711d651b163a78b5c8c770f9437245f99616006455d42138426514a2eec98700a6288c55d4581944a1604019849f2089160624e84ab1fa10fae83183eb20d2127c88243eb893a12ac82f427f84fe0c4c6ee427f84fe189c1e68ef30c4e17742fc8f5d0c761e9490f858107d60064729811502ed1776313858106020fac3a48a7c8b0330742fc82db0b024fb4534853b1de60064adb81de8b034fb41e483108a770f5c313451b96ce377c2c1432f865e43ba0e8c3d103a1130e26a8712889f281c33e437186e21e843cb8d5e86e3346c3c98d1e861b0c3498542b786aa077ca664033a162160485e803308aa11447ed8d9f216d0a062308330806700cc83486db1eaa0a0421290bb0b3a17742db851a8067113c362844f01e21b6c7aa82b70b0242f42c784252a76108485d9081213600cc37842b785020acc15b909524d642ea019c581217a17a436d8f550b1e0b9c04782d5212a0acc0f08371098600cc85b880d0e5e074c91f853b09be49f236dc2810515034606889c48da71184a1b4581889e044c7aa8581050238c485886c38b3224c487895a314f5146e210909a889f0a0423d41e1889e023c9dd81e10bd2113c17380330a36130a353c58b112648fc40b88e31cfe173c08845d988aa163c361428185023d543398581884a42ea140c2810b02426a140c2810042176436d864b0da61a9c8348faf0bd617a484086f1a9ca427a36dc32721761a9c83482b5212a0b1c85842818042160484d805b11620a042eccfdb007a5ad2140c97908aa42f433582808b030c9c20f90ba83d702744bc803d10ca176404181ea850338c42298449216e427c3e285f708c20a042c046d38cde42f2362c10d1fb51ae602c92808d6727cc37d80088d4f0c9c85d804102265ad420f909a8d3700f44da468b821a5b6a331c66f0c4e04344d786d48cbf1184a5946238c7e27522f9d57d1b4211b43be971284cf099c2a445d9abc22c3402a805703d50db6ab88e1106d9175e7df842123c505c60b8836a8b5b16b491191d48b5b488c25091c28aaf35fc18d450f8952124e01c81432592101a23bc19b09b90a262cc94eb08ee1762087c289092e043c04044778df21ba47b5445f976a117620f8a2a845308941148a84884700640108423161d0bde2c986a085d31e4c30587110586117c15a82af05d220cc17b442398761a9c61c44198ce63fc20bbc17713fd0f3e33c8eaa876b1e741c2951a863301dc12087a10b9e5a6c169431781aa1202150d2db0f8e473a0fec1fd02030c640804275860e283c110822d0a1d049e110822d0355038e9328a5910ed00ae13a8127223a038c86980f1068a0d3c19c834d22ba45ec8aa907906b200ac4209402824f038c8698021084a3fc48bb40e381c645ac210827481c709d4093911d00ca038c1508e110b8604348048019004210948b99177101249aca8984bd22e24574159823120f20c5c1da868f09421374379917a876b0b9cb189178862f3a0c229845522ea45e40f38d2a84630acc7994127822609ec7bf8231024e45ec0109173084210948b591770b6e166ca80423180420c5c1189176862f10947bf42cf8dea178213ac1131efd08c69359172845717849898000824f049c2129176824f457407881cd102a1f3488e9173005641e443c842122d616dca8980191d0604340818115201208d40489175024e079c26e800b1b1e1be493183b5045507362ca802d056609d20bdc1132d69022615393b6809b188c8718089225a013415591a905523e3c1538a09232502fe2db812b2946) (q (ReplayFast.packedGroup 6 0x48e48fe41f9a47207e22fdd2390bf51d0691c87408f1348e45a64131a47204c22e2d2390b891e0e91c8a928ef748e48e74775a4723c123b9d23914fd152691c85488ee348e45424681a4721a023b0d23919e51d7691c8b468eab48e44f4474fa472393a3a6d239149d1d1e91c8d788e8748e453e473fa472295a39dd239141518e691c86388e3348e438c4733a47227da398d23913e5068e91c81a28e3748e44f846b3a47222f208ed23902391a8691c89e68d1348e43444671a472278a32bd23910a9194691c89d88c8b48e4338463ba47227520dbd239036d18c691c87c082db48e40b64163a472058a2fcd239138d179e91c89c4824b48e40924523a4721e3211ad23904691476182964487fb48e45b841a9a47206a21dac05b06450e766c2971c865b149c11e9441254a4dda152c4a90769076e11695c4823708fc9ef405d82d2046c995839d00320cb428e87ad04a6076c19e833b13fa39649d182a500ba3bec936830513a20c2c4ef81d109f60ff423c451da6560cf4360839d00320c6c3398bc4804b0904012429b8b820a6a289d2390d65139e5aa80711865133691c803f036e06540aa44c3848608dc5e744b5aba648746ab43f9a3820fe2239d23904962932009c1690025105e22887e687d3118420b43e5a47212dc49e43e38e0211b21edd239003206844f143cf85c6366a1dac4a70065008e91c866700450e4e188802706290e262e883b486f307643f587d7102e251c09f8071147d0c661f1840a85e7204c47583ce8277046409d40a38d0a528a049c2810662119c234831905e6134c26a8e1101461bcc37b82730002519c0cd805b149e15c43c180930eae003c569409387ca191c4b0809316ae408218cc33108d2119c14084b7097e12f40518a5b03f21e0c3ad8da68147028c6d742e993b21c2214ac4b71b550a4e3c8906c843701d403b8aa683ab167432b40bb88c24a52045c4ad007219ec08c8455017624943c084930e661cc44388877046e075441d88eb28065094a4b815d27e21ad442d885d10b2212410d877106c2022c2f38328810f00842f0808684b7006404383e507d20e9a12ac2450d6a0ed2104c4ad095248320dfc1bf09ee5d3c91241b38b4206262fb8dd882ff009c4904153822649b473440bb8b1a1a8483a892480f356c431d4051803234f2013c33107a60ba418c8153004e014405d83d100f204340898019004205fc5bd89c1078a2d420bfc0770486153c46687fb02fe02e4aaf8f450c220f14689417f97d2184429e8fbe80f3173c03c40bb80a2009c174830900320084291852501760f4ca2c8be909ca2eba05dc051004e054c1748309078e0f5428e80212e5e148c28e8019004235dc3cf93ff11ee23b446988312ab6541c1048b53271a2cea028c02702a60ba418480190042014405d817f0a460f546098c5d052a2c6a05dc05100420f5405d417f80a20f1c013815305d20c240bf8c0513820f54609417f804e461402883c7004e054c1748021185e27041ea8c5c80a3009c0a9831905d20434089830900320084028817f2cda297c5c680b90a4a153c46687fb2abe0f14617417f80422e0460780b90c1a3d14212905480a3009c0a982e9061200842e380511702303c292807880a3171c00c802107a602ec02883c522190146aff8a5f04865162013c15306320ba40868113003200840bf8b1518aa1834028825b004e2e2c05c904b1e8a0b54816817d03120f4c62c4027861230340108c55078e30b49ca802718b10146184815302fe008462a8c0d00a20f1c616939507aa3162028c29307ca006412a8309021a040c174831902a605fc0108c5500a2183460691670172404416183c503650a4e1f2801904aa0c24086810305d20c640a9817f0042315402887ad0c1a0a4c1e3916701720f2462c853d14c10a4e4ac89f115f656c4289878c84b70ba40a9802102fe31543068319021a0c2482a825b12b20a4a12dc17f05d2054c18c802118aa1834086905501722e2c1848c0d23120b0c1e38c2c80a33034318860d162a08cc62b85cb00a241549078c1f0172136c0ba8b8b13a60de4616417f82a60c641748103021a0c2412a801900420f9412d8b731672173c30693ff11e223b4424883102fe08cc5ba9055241e1c6c05c84db16862c140ba89d3169e0de64f882c3231105fe0a9801904b60c2459c801900422dcc1e983d116ee0f149ca817e84b7054c18c82e9021a044c184802107ca01dc1bc83890b9e183412d8fb91e8a4ffc4788885084e4b1c64684091f7e25642318ced13e620f400682ca8713044c08682e90632054c03b802107a60f44a328be301723d121bcc0770466096c6c083890ba20fdc7cd425b8b9e18347e1415386320ba408681130612006401081530466131c1bc8cb517fa2cac1c4807708e6553c7db846104b50de60a98309004203c41bc85f917d62ffc1ed8c0086f300840a984c704660c64174810d02260c2400c84b507260de403b954f1f6e0a0412d44b58612006401085230a4a014c1ea84c31641054e1fb815288e700640108cb318d22cac63a85cf00ee1d0c40e881f10622114478873e872700841bc82430a9e233c3f892a1225e31821bcc01900422cb458e92e126ba19120a9c2e906f21eb4184802102a60f4c1e883c500a608dc25a83930a9e233c46587f110ae4a8423984c398d6) (ReplayFast.packedGroup 6 0x228c46396ed0a663b840e980eb1d9210846d8829f044503ae16284a7012221c445196ed1dc21cbc7728ecb294502ee15986630016150429f80bb01d612b49458ee70122114c1f440eb8016198c15980bb01d6161c18c40bb9bd202ec44796fb1bb610be0f784d8817719bc46384ad0c4e1cbc05d92871be903ae2178df90b32199c07590f12b4617d42f38df0885f12b421784471dd10fa61f48876888f199ca5f872f058a4a1c773442f8b260a5a1f4c1d92df90c662568296856717dc331800b01d619bc313872f056637e416292871e350b162a0853f0122114c2539692856706243e2841f084a168c6d642ab883e3b4a14bc449085e49dc3bc4267adda19e445188fb0cb1088e2c98035080e21c491f842f1dc9028620f84251e123b4c0508dbc8353152413384ef0f8613ac2e181a883ab12dc1f4415982b2366415c8e5082b30ad41598dc28177150429f84450a61029625384ad1c49002e0528dcb00163cc43378421084a3b7c50a8f2a814b07547018113014a02ec708800b1e62285c79581591dea112478b866f010a13443e840bb82b23bd429f8e7d017607547018449188507560058f310212136205dc0bb1cb602940058f310556285c79541598502029205dc00b1c463cc2005c0bb0016396c0ea8f2b02b210946e541598176002c1db8e5a81773b7c05284211b9502960898296805b010435c400b814a002c2108ede8017002c70182e7014a00b42a282811dea301c6e2889300ea5c2a005c0a50016203491f80891dea04342108edf017611842ff842507d211d478b8f2b097a1912044c4472dcd002e0ac8f2b014a00b42c8810d0ce6002c91082b30589002e0ac8f2b0ce604342c882e304463a5400580431b9200cc73e8089058b39047634159884a02966e58113014a05647954297858a3b7a052cdcb052e380c22a82e719a6203491f842f1dea107c76f8f17014339a405080a4852f0a5c77a82d9807a04244da42c5883e0214795867304e50a5e01e81090a8a15042a185e9088e10b4445887f2d6a0c8c76f804b00b2103c2d88e7c84470b8ca2d8e948353206c162418192ae323a0bfc07302364f5c0c040a98a7e3462047c3d1062101e616c80790e3615bc2bb81691fe50046089808f00320dd400880a91eae05fc7bb80270e8e06a41f3417f804207bc2d08a1b02fd02a601380a902c7008429d40a9811e292c9168011021a00644b783e68023023c08680190042009c1f380110f7e221c91693230b3233b2008c02106ea002401385470032023c48b86f3002202a40f78319124102a60108375021a009c8b78019011e0f9c3a380a902c63d9c0d4c60b0445058e41e83cb1c3502a649085b311e9023e01380a880570234047802a815320a41888299052e0dd400481a92a26106c25e8fcf002220a41888299052e06a420d824d021a040c01087bf059202a40b183750012544c11a81e5009106a608183750012093400c84d5031a206c24781c5035120a600c83752a92207626a80088e8f0064010935f003200841c1837716890f1e0e2824b02d6195c3a284690be508b653394f514e5079e36b8e5d12a9059e5f0845681cf25e4005801502ce079c5234067849625e4116805501ce019a1c4c97908d2016c239432d99b60cb49c38cce865b085c56d8cdb18ce0e2466483d107a62eb41968cdc8713085c56d83c707922eb466e80b312b62602196c0b306590b4e1228388842f085c1698c4d00322c4c1208021189e4e4443588d312a50b4e010821700320b4c5b789831add0b4e00c82170e8e0b4c1c1938716d91d1e124824116d90b4e10b95d310d223cc43588d305a6254c92693fe85a7085c5fb8021194e1e8400c8b2705a621ac46989531949183639d8746842f009c40e8019042e349412180211a4e345c306955b11a223cc9ff8c36903b009c64446558c161952167c673059d201622582e505ce416a400d0af1fa60b9c83044e1a1ce43a427090ec8ffb0fac2c082e105ce1ff23ffc79328851ff683f9187093e45f21f1c3e30b47044c26c43e3858e1ffc020810707c629b4aa8935907b63c9c2b3827887c71ffc0838041058e044c9ac864707b65ad4936819b0342015440085670ad2168c40282af165e0f8c81c8441244a13dc27d947f20de11ec15692850f8219f489587fd229d0f8e1988f2707c520162b38cb11e4e10a2400cebb0ffd041e08387ef8f5249d23f6c7ed0fdd1ffe16387cf0a97041c2a547ed854e0ad48a847df8fda0a9c15a8ffe8f53025c04c87a88f9f1f7c3e787ed08aa1fbe88a82af21951fb67f682af1fb91f7e457845512b91f3e15382b50f9b3ffc22a91508df748e437d4087a472021a174d23905d11f2e91c8a508f8348e492e4267a472099a087d239021d1ec691c95648c4748e43114177a47205da3d4d2391e291b0e91c86c283d748e40f54289a4720a22068d23901a11e9e91c8a38817f48e405f45cda47217323ccd2391281040691c810083eb48e40fa40a5a47202923c9d23913fd15b691c856c854348e41504457a472115a279d23909e504be91c812e858b48e4162440da4721032096d23902591e4691c8d2c878348e41e0478fa4721fba329d2390ca51b8e91c86e2898348e426041e7a472079a36dd2390db51d1691c87448d8b48e4362407ba47201ea3c6d2391d65156691c85588f17))))) (q (q (q (ReplayFast.packedGroup 6 0x109420f8d911bca23e425b868d0e32134a011c00b0072008c6c8806b1bca02ec6fe8757005e107c6fc402f8b3e199cad4802e817703f46f4800b0a8214fc6f883311ada119427884ef0e9a1374231871880d7151429f806b1bfa03f4052c0bb1bd101ae00587572e7900be333839d00d617d42fc4023884237946f8801f8126002e017801f017e008c00584a709420294b7f8f211dfa0d3472681bf101a48fc210808905663b4a0dfc1cd068e3af2017c01f044602fc011800b0b2600bc10a81bf069a0a7c0f1820104ce3bbc222840703aa21ec40b81cc83c702fc00f802f042a088c0df8023052e3c820eac00b004608041a38ec4837f02fc00f802f001606fc0f18421247e228c15596ed042a008c00585450a820b7c1008f131e06075425b8eef088a5bec21685751d2217944608f2285bf008c7908f091dfa03f4159c1d51dcd078e05f801f005e0854005859300d2088c01187e5101a21c421284070842078c14f82ab05be3c847848f1b01fa10642ed82b31dcd0b7e00f802f00d2088c011800b0402111479283451dde1064159c00129f90aae011800b1da6080476e429f8046002c72682011cad078e51f80772de604fa0dfc023001638941008e2e817711846b1401f844602fc00580bb003e129c25080a52dfe36f477e94c1053e015c02a81e2803f02ec11180bf0046007c7908dbd037e38941a68e4d00760a5e07e8ee704cf07ec38741bf804602fc7908223007203f434d8ee6803f02ec011800b052e00e41008dc71e26008c00580390402088c00f8f25020a39e401e854104ce3b740a8888310fa22a4438848b24ca3c0c2228eef26b20f6c0df886484cf25e405f85410a7e5c944dd805b21b235b200fc03d001600e410089790046107c7898edd00b601fc0bc8191034a06843508ec5003e099c08b8f030f020b1415942978176088c011800b05be0aac18c803b06260d347108e2f08a20a5c45388c31c3a48fc20f80891c2a0b1470c43198046002c100841f1c5e371c78988d51db90aae011800b1e4a0aac01d820085bf088c05d82df23920c4e011800b1cae39247038d99052e5304a8288c300b638d443e81511c7d0b7e011800b007608047178dc70cba3c4a159c4451ddd0aae714834d1ca102ee0058223017e02ec0118dfd1bea364422884a7114e5ba410a88c3007200ec43e8dd32db6375c0a896f08447088c08680bb0565088e05f80bb0016088c15584a7021a37d2155c02f001603f41008ee70502108476942018b26080214bc4512dd1088e05d8023021a37f210ac00b0b2602ec0118dfd1bea0806228856b2dd107e66de84511b8d07ae43f8150817f02fc10086d5017d065e25b8d6a82ff04240f58465066102fe05d80bf1b9e02ec0118dfd0072002c25680fd1bd215041408de502fe37b4245934f114a1bd4210887f1ba636440a881132db6375a07ec08924ee552a05fc0bb004637f41a68dd301fa37b46f881971bd202244498817017d065e2748d6881fb00ec05d80231bfa002c25080fd269d02fe05d800b068e07fc6f0829f039a364205dc1970176115405f417f8a8214fc2748d6c81fb1c14b7640bf8a7e351205dc00b01765bfc05d8197017e002a075cc071d26224a05fc4ad1c4202fc22a80350b1a15142a0853f1aa25c647728c0711261f5c2578d891a0502fe173834d1c9102ee07e80bf0016065c2c68545006a11549a784ad02fe07e410a80eb0176386470a84af0842107c1738d951c524ce470342159d9a387421084831b6907e62a28281096e3b8470e84af05ce0d34722417f8a8614fc6a741518a8a150caa640bb801612b40cb845501fa02fc09583310a8214fc05d897902a2201c6c584ed1aa102ee19884d5096e03ac05d846d230214fc6ad40bb89ba082c10a82190a7e040c23580bb0f4a2ddc0bf8af8817f088c00580bf032d03f6111800b032e07e405fc0a5006a11549a78efd01fa02fc6de40fd822603f205fc421084a3b4c78d8673017d03f64bc829f03364ac43cc80fc83f3065c39785430a7e0cc429b81f909d2118c2778437052e353c3088cac852f1cbc29e8537066214fc1e3863b28c907e6397853d1b5e14dc198800b0d32065c2a1853f03f211546a78d590be613444e584bb0c461ec423d41f98e5e36bc198846903f21d349ac41f9866211a4397853d1b5e0aac14b85b72a2607e2155c33108d2202425b84d5034600041394297866211a4397853d1b5e369c14b84bf03f10a5e26a84d3034607da111c4a70015065e0118f130016164c01182231dba0aac78184b7058a3bbc14b8319094e38bc24a8f211c4e15c426a84ed032e1d3a162c4b708c20b7a155c02304463b74005859309420a5c1408eee8447008c20f8f2508420c9c6e340eb8a8214fc2748d5081771a243c79305097213ac2914023844603ac005859300460a5c25084a72516029477e89310cde03444cd8f1b29460aaa011c2230cc6002c16284a71bea008c33182230176373c6fc8483084a3642162c53f150203446fc842509b20ace0898d90844703ac331800b0446164cb7f82971be1088e1118ed1083e008c78642238016198c05d80eb1be2164c189829709423be4710866f0c4e568c3a884c081d702ec1598663001637a470c80eb25163b9a068c5990cce52fc87895a301a103ae2a0853f0122114c253887110ee) (ReplayFast.packedGroup 6 0x18e02f87ab026a19cc7d98e0c80bf0084031805f02621a4a0a8c6650a4504d63be86bf09e504be30e875e80ff01542364015801a00543d3807e8247148c3e1878a822f57643704111893a127c0194109899e11a40ed410788aa1a3a07ec3310c8614e205fc5932ccd02ee17f82d6814b0ab449c409988ce1052035c92100d60c4203ec07d0621000e00188dc8117000c045405780ae4c2a044c73b054501ae3c883a6805f082415290aa804707dc3bd401f89b60eea005c13107b1001e0f481f48007000c05d80068007002c0018023003e3a5c71f401f8006008c005801f15be3b4a00fc003000e3b440978edd00161bcc00f8ecd0d0a5c74397806b06a2385200fc0031da2001c0978edd08a2002c1b98871114600bc0528e1506863a6a003c003000e022476c4007800e026405f8197000e01a40888545003e03f40448f1b1d823bfc0ac849b020e3ba42308c4a820f001c76082311c52002c1ae83431d4d03f6003811101f902fe0038111017e03f62128e50817f04440038069032e02fc4868809127502fe0cb8007017e109476040bf800e002c05f8295013102fe003812b026a240c409842510a23c347148ea7101202fc0be90a11ce902fe00f800b0d0a12dc14a82c50922005c099936f1eb2106a04cc4251e190226212800780160d240018023000e3adc6d48eaf02120012003c1110006002c0038db91b5a36640ac801f1b7a240c40a8879011228441b984a91b6a028c6ca40899b72000c6d6801f1b7a008c0fc84450cbe36c2003c0890b12044401180fd1c92042415a80071126205c9db85cd1c41001e01180031da2026477296fb000d022600180231db20ed46e140058f5204244bc8005007a022204cc09d1cd10226041944707120cc2002c05b2bc1000e0018005083e3c32003c1f31d11000e00594d5000a3c4c00280031df2002c3428007022625e4303859b000a10240118089085621947588b0d25e60c3ca1a40898226002c04480811b55022608980230112025c04c873f2561022693a8022800f00142108db8800b001405f842101fa001c6d8808903c6222c0f58d9c81fb041c01140bf804602fc3318296817f008c08b8005083e1bf477496e7111621fc0a880fc800b001405f8117883e10846e140bf80161bcca6b80bf00421d5205fc00b29ae3b0c0114007883e10846e1812f1b8d001616c80228007002c00184a3000a0d4471040058006126c2518421000a008c005800715be3892003c19b004604248708154800b008c6ca81fd1b79000e001887110fa228c21081512dc6048a001c00b0a8a15042a180bf2dc602942438485000e000c00281170ac2157c207841f08422204446843503e205fc6ca83431b4505fe01181551c523864097817f1c5e0a3c7124155804600f40cd81fb02a907c60058e2106863a8205fc8a510fe10840a880bf0247048c20f8151001607c410586f325c611dc705420b804638a473a81092a0907c60a884211b3a078c20f8dc283c74b8c00540bf914a21fc0a884210016107c09180bf1b864b8c6ce40bf8072107c452887f02a2008c05f80fd820a39d205fc151004604140978e7901fa0a3c733817f017d04be148800a8247008c6dc81051cd9046e2748287025d02fe005815125c639c2050c6c529ad024e25b8e1308d20f92017c4a32dc5008e01780230a8214fc2028d50805f150429f8d6d0047008c04989010015008e04980230a7e00bc010811b017e02845e7411b8046008429f8af30143114c10a81e30142199c78d40bf805e008c04980210a7e02cc054402f8a7e02fc08d8d450a7e008c049839900322d8c5e7802f00161a543b582110eca200c09c8d5b2cd6388208dc00b042a11340f140bf817e006408d853f024632620e6c0771885048e005821503c610dc775411b812600bc01185450a7e2f5c69f8b6b2e0a114c09c8e24817f024c011853f01532acc64c4093866200bc2a0820b04321d9429f8093043e02fc0f18d51038a3a7c3d8820316c62bcc12780a907ea21ac3f0811a817f024c00585410a7e167c3ac86291f5a17dc28182151aa1024e00580930eae14dc00580930b3e0cc40f8857f0cd618e431f8669017e25e40d485f5024502fe3ab859f004219ac31f86690d022b2c92140938662008c005853f044614d41338d45053e07340498461017e0d3c72441cd805e008c0058e1509463b3427481cd069e38fa14fc331044614d429f82671a8a107c210829f1e1a0c9c6dc429f83e200bc00594d71c52370c25181131dfe1c0423d84eb097219d42914297883e3c92133c0230016112422a8eef08c23b7420f8f2529ae3c4a111c5410a7e35442028d6c842b008c22484531dcd08063da851883e3150c29f8d4f080a35aa0f1c02308aa114c79041d583e208d205fcee5017e3c4a0e6cedd017e3b220dfd16f1dd5065e1a4800a82471d5c38c90d682230d3c00540bf8a8a301c91f88e31126205c3eb876f041608643b2859105ce4eec32787e3022102ee2db94ed0015029633f81230919008e0118dcf005f0d4400540238016008c6fa8df1005e37e4a6b872f0eb237f4035c5410a7e12a401c858f08a25a52017c02f083e3792017cdf1004637d42a1853f095200bc4d3887111465b8c0cb8dec805f151429f84450149008e011800b094637b46f8802f1bf21d6ca6b402f8016)) (q (ReplayFast.packedGroup 6 0x173c1e740e9809606bc7cb81131d0a052c1dd40c78cde03fc0d78f9700963aec02c80c70ce619d48e582a101d200f459e959b0ba23272074c04b035e1ae47cb40c7a1d6031c0d78f97020a012a063d1cd0c96012c813959b1f5e17ac2f49161141a46e2025c1af1f2e03fc0f290eb0226051c8e68219113e031c025826f0c96204494486152372054caeb40c783ca06bc7cb8113028e085493a8b3c809706bc7cb81e502260c54177913301fe08648e585ab21d6227c0a391cd0b220eec040926d043600fc0c5928101d2012c0639027167a370210dc1af1f2e0794089831b0776094c87580ff0432227c8e58147024e05642b68657167a566c26383f90f8e481c1fe421992f219cc9ac8233146e45bc040926d062a481c317845704e9051e217866f028e0c5210acb3d013610020f2c1af1f2e03fc75d41af80d20022021c673008616bc30d8061a6b20022021c5b90c36010c0308ff126f60a8c1b48354808719cc2f086730b5e01849d583050b720a8c0ba8dfb0c36002410a951311560da41ab82ef1b921b3c28989f9110e15a424a81e5008604344da81af0635085637984d683cb532c8db8a771e3224148a9884322bd07560f281d48423086c2bc8b108417087c97b41238df21ba40914209900a112c83382e120fd04ce099958c8223044490484ab214d080622181f9916e31642948c4c83eb029c27e8dcc83e70b8c3da40df8bda0dfc06f41f187a60c420f5c6690d8507861f083dd07be337a0dac559054506a64ba897281bf2b24576837715c503466df8d9a802f005c84985a31e8e037c0f980172126037c2d1826101a2002206fd091002e07ac8494017836a005c6cf8fcc802f005c8488425002e42440f081a901bd07867a3801721220784844815303e107867a38113002e424422a85e9083e421c1db905d03c2301c22d8065052639847d741e188aa00d435340178ce642341458f470b1e17843798033002e41742ce85b32d1209e439885a707260ce4006944305de420c4169076836b07840da81e10ce65a242db908708424ce47a341eb8b4607d20f0c1e103d60a2c7a341eb83d607ce00b905c83d742440fa811308f607860f99087211e07ac7e680df20ba19bc3399093212210947a381f903c2054c84441f9a11a19cc8488021052617440428e1124a2134412841f3a11e07ac7e6845301be417420f9091211a08cc3798a9f0fcd037e82e82e701be424a0f5c66303d6043484680a1212207cc0fac4251e8d07ce848803d2d6a07c620f908683d707ac82e803b211e424c2288033153e1cd405f887b10ee21d440b88eb251226ac4d8908320ee0ecca5589030ab60bf43678233052507ae8e481b5a12206a6212841f1e8e0edc84340df85c210bc83b40178ce6108484385b7002e58c4849401781be42342109087002e06a43f382e3036a41da00bc5b7211612dc04c8016835311540d48fcc836b19cc210908d210e16dca8981b50bfa1ffc3989729266a3e8411a41b58ce6045423d40df8ce601a406f8008835311446cf908e832f0bbc1c94017a94212dc00b878d0df2134a003d513000d06163d18d3a82ff1e943af852f12f21ac418d417d8a3e2d820b6c1b505860be20aec30b12b103ce06a827d28e2213442587e1104220dc07982bb05c20bd2038c17d00e2057455a8021030905765e7807102fe0612038c07106ea2f3c385807107422f4a038c17d03e22c045e781eb17a201c41848b8709ca2eaa038cab5179e07ac5e881f1160201c45d9815d0f3e2e1c1be897e80e3014c5e9817d00e247c45e781eb17a207c458084c32ab62344479816d17560c2455a819707a62f520b6cbcf03d62f443cf8bd324f2171c19e89fc80e305f40d48bcf03d62f440f88b010986556c468862b02fa2e1c5e987ad0d821e7c4c5807127e64a4c07b8bab179202ac324829913be014c0cb8bd52dae05b40b782fd26b2167434141f1803211ec0f5c17d170e07c45e78021156a091c0f5855515d21d8c5ea830b00a62eac06a922f0fb20f24418938b176d07ae0f88021156a234431581eb01f507c60108075156907ae06a830b175505f60be8bba83d31ac439841e38226225a0edc8f327fd06a60138ab4832f2f445e7942b179506165e885cb00a60f141e98bb717aa1c4491988ef11fe1cdc34c8bca82ff091c1858b87062e2eaa0bed387179d05963ce818482b308749b4414b82960164129813503564d4c97e81650ae20f4c99295671eb21eb4150414b80b2399209ac25302d23c02084c8cb11a2215c31594310761033665993871921018e19880272d49017e25d84d4809f0ef4271400b866214dc39381a909a900163398063004203341e88997000a1eac4bc804f0622042409a82a100421fbc4bc8063009e19bc0848005019a0f4418881351bfe3a5c32583311632032c014805f080a002a09ac979009e00042969274821300844cb87ab0e0e008c3f7800080c719cc3d5866f004203344cb83a107464d641a28375000a25e4198870116320c440a58ee31f461bdc376874309f21e2ca2182cb0e3e13d45338a01045a598a02fca670c3d002e5338a7304023d92002c6730042018c00287ab00be04d4931897902b2000439c87031c22170c92888090d5a12fc3928109001505663d5805f24c604d42918021072e0e8491689490aae0c440aac0ed0661) (q (ReplayFast.packedGroup 6 0x211442b882506be0d840b082bf0642165c01d811f00320f5c9f78aee84cf013c05b8c3312ae33920c2c3a3073e0064095826715da01d40c28aed01ee02dc68e41859a660064576862b11a251cc1eb818484cf04ac1ba826700ea523c57b426786ea523c57b824507de21ac3f080f7016e3562131c7dd10b64e5c07b4161863e05841af4173acd2174412840bf945202fc17182e7201903d63d9804a8197400c7e483811fe902763208a0e812f447c1eb9341013a0d14010911f132e46342b280450196025c1e8945b0aae0a8c34591c9067249cc6108896813b0d1401080450196025c88f83d128b6155c3458e97132e46342b282a3062205cc332809d239200140558b670d52177c19c927318422c6453984f90dfa184436b8d6716fa03d46be422b8b3a0d141154261848e1202033c0670d39093e35e82e8845300d4127401d801a007204cc5bb013102ee04f80ba843b0874114412d844e04b2087c689021d0976113840c849f0b942ec42318fda22ba116c32b06d9038e25680e284471e94297421f87360fca10dc78304b908561e083fc82e7098c0b9412d843a04b20f5c32b06d507765008216837f1c64357418b831642cc24d90a4831712a4788418998a62b0c3ca923482db519c0a3ce110001050e8d696008257315c600812b0286145462f8b8f028e316c0108ac91302510410781dd1199051e0a18c5f025612cc5c74143980204ac5c78143028e316c0958b8f02da4dfc564416d828e316c0958b8f02da235c497416d90da4e4c0138c3c828f00845648c47180204ac5c78525263230f44af883910ba0c2c60880d502da0f24618412b87a230f40a3812b18bd05f618082dd0e3a148a0a3c3d5270e30f20a1c52118a104ae628933b18ad026e3ca94728017026c0058b5526322d8a04dc09b16d205f45b1400b96c6026c5b4800b16ca2c8c0138aa728562d82061c23d0a4e182c32a87691545026e1e98b5516c22d8c99383d700e1002e0108aa700160c2c59a80d504220f4403883c516462d2c494806d0fb1002e5b18b5500162d9ca47400b804219cc380808516222d8c5aa89670f56026c1ba851b0b062da436089df0e122f143568b6109aa002c28f82f10185026ea478b62803b007404d8a0e818b33ec5f2867c817f41441709186817b3ae48f840298efa0cec1b740158826120c0898979082600a400a80bf00b20c32014c0bd12f226440148146817f02f405f8707022625e40628603051a11ea062c0bd017e25e42328991060e1c1c3398392817f0d4420940578316015a05ec9ad08250256320863d0c7e36dc21f406d9062215c0b6403198862d8c1c18d18805700ac018806d06a245a2036c02b018a00c40368095017a0b848b180bf065e012c048887711d6129c170866f037e04ac5f3872f05ed04ae170812b22be107c8ad828122ba0d740a1412ba946107c8ad40bf8b3206248ae809110ee23ac438923f094e114c33780bf22be37cc2f28f5c817f04ac2f280bf037f19ec0a1c33b22a504ae2cc855d0e5e1d243a989ab0ca256648a940bf8b2e096433788d90b4e5c244ca40bd812a00ac876806d018a19bc0188453219e0234313899b0eb245a40488871247e02f405f90e71cbe137c98284e0817f03142cc802b0f8a2a3205ec66f0312189487385e5086202be22d84708063005c01580c5012a01b4018859705c2458c0ec8453095239ac43d87eb015e45a41bc96ef13723dea057c01705c2458c0ec866f067a02bc8a9403180560314337809500da00c419e8a2d21da005c86f80af8232114c2878589037e0cba018c02b00da02548768453219e023451689bd018a45a405f887b0fae02f4078866f0c4e26bc038402b869e031404a806d0366489c711834d002e00c401581d9015e458c7cc91bb23aa17c49328871247e39bc22d83390b26005c8c78421065246c40329134805703141a6866f036602540368143002e00c4913833907a604ac18d80f1005602f20a1c06d018a0d343378095153e06cc9138e2300120a2419c80170bde124c08c87868257005c0188a9f0fa61f5c92c887b0286046451380910099025694580c480db031433792870096031410a866f012a062492285652056109479c86d300d90256814902f0cde4014811845903d6005c04a834d1fc102562f88095094e28444388877247e23ac2198a0509be40940958691092e40545f3872f135507ae80290230be2025422c902f0cde4994438923f0862116c6cb81eb14d5085610a834f1fc108562cf8189204619bc2bf90290e821d64ad4804b0e321a1ca6e901506ba4092062c0c5200e085410d8f39076e01b210dc425042b0314803902b0ce64ce42ce96ab14ed031680380c5069e0d2a062d0070672401c10d80c50b26085210dc21b200e54a4339859d2d563c62062c34d0189086e34a900726720edc19c8d5d069a005c10a8219a36a107c8eb421585ca3a04045915283cb50a446741af9922008456741ad98ea523c637415385e628fa0a5c66f0f9d051e940807f80b601fa023c047003206b40ac8670808f010402381ac820f0b9c08341058b6e544a07fd099071503a605a80b700a5031e37284b11781012e0d78f970096016419180e901fe06bc7cb804b1d76044c063831505fa10048b082ef239a221c8e590eb0b2e00ec813959b2666238440688e31cfe) (ReplayFast.packedGroup 6 0x434089814f03aa017c0f140bf80c64d2401083d70c4e00440818027069a0934092810d029e13746c786f90e6607d40d8808517e62d7c4c7851f017d06c60108627021a009c0898ced019a13fc0d885d683c700841eb862700220dd40a7835109ba07dc20592af269237346368116837f4b0c0df41b1836218249c38c948367115433040f988b229b4337924508b2078c536866f08ea11840d9824901f202c461a41e388b2078c010846108e1078e010845914da49140f142498226092423d419983324c2a124c66f14d906660ca803f0332066c4bc87a708ca1d8211fd6590991087e10f82cf0142018211ec0a1059e002210fc32701420b3c3fa41cb848a092456a41c78c42005a0b1c92b1ef501ae0358aca81e7016c279406b804e03cc01081ef068e0d2494380190c4e1d4c3a4877300d61bb4017c02f042d03ce079802706220c1417781631c1e0ea401087770f0a1dd432d862d068a00649ac81ef06ea181c94381c7019a4ee45f881cb0b9e25c4b28873d1f8a0b344138090838f008494380f3004e0c4418296a50eee1e143ba862d068a0dd430381c701564ee421141c78cb600649ac81ef12e2594439e82e10562129c10b40f3804214ec30980210eee1e143ba80271c1e03cc8c0834717ce071c0ee40f3804e1dfc0f78f0681e30fac1738580810b31046c38d1701e20dd4079802106162bc41968d4500ea035426587d90c5620c4468821f00160214a8380010ec60bea10fcc4101e6008457880751b0e345c6a2830b065a132c31588d10fb220c412380d50902352402e8cf104fa51cc3b1891a81e709cc6a38d450f3e31042e78d871a2e325c00582432a0e583c46683d107a61da447f807108fe352a078c0f10016006423d8c4101e2002c00c8af100ea361c68b8c9706160cb46a280d5048e12046a4876d00ba03ca078cd871a2e03c40138af081e3361c68b8c4100ee03c411f847b06161994196922f0fba18ac3f888d11a8a0e9427192a11a96352467886ab043d03ce6a080f319e10836106807700ea2aa2106cac300e62c4a04fc09f014e11b2102c0191b1d02ae1c680ab07a22e32055cc4f18aa14841028ac7047226fc2a788cd0ff608341e283d3185e02ac62e420d989e083462a4129874604a2106c5212c49081e0a789c2840b08140138c3a840b4e1c62a41f98c0213120f0c161037725f41738bb08303094c1a6804682c3058488c818124360104940805b083e47aa0c0c161267244620b0d21326b205e40cd81a1006605840a29209064e486c20f91eb29a612dc2b88e1308d21e220b0d21326b206948ed82b5064e486a07ac0f50e0e04aa09cc115036a2482066cc9b019a329c2958cb3030205845968139046e0f4c1e28cbb19064fd49529320819b014c1e880cc82c3006418d816107a2014a0b0c16119760f4c06641619966510446b886d267e324400c816115ad061652485b483034c6464841739cee0f620b0c9ef27f60f1464141298f4a1aac50140c599160314227411f817e12a410441178f762fca058c0b107ae07e2058d0a3016214ac62640d7868e021a058d0a3171502b65fe85072c4e0f4c5fb805317fa300ca2088cd0ff6232c42b88cf1166009c55d823d133202b45858253016204dc1e28bef0e221adca3e91f525b20c7409584a52656391c5f6866d17f102c611e850708f902b60298c03288223343fd823d0a0e04e423e40ab8a4e4fec059937680df01642ab403ba58e3d0422a8fbe80070e541d1839f06ea0064001966902e600ec0378ad515b20c94566406fa91e32d412a8c7480772b3c63781811925000e1e5839506ea00640c280030f3a00ec1f888671216523c5628ae10ba224ca01dc003030a0e541ba82450252219c485948f00761ad41698c4d2b420f5c62c403b848a04a4431885710d61f84433881f291e338c60f85d100ea0b4c44a82bf01ee1d9c9cc4003830a0e541cf83750032000c01d8c1700ea2b7201dc019029e1ad401d8abf15d62b942e8806f0f365494a2e8207040a2444483890911a6211442b882f0a9a05841b0835f0a0e0aa419083d715de14343888e9f076202ac08f860f05d900ee03a8c39048e30dca8b83d7187d000e0c28395073e0dd401d8c3919d2174435a8003057a20844878116800706141cf8395007633a461c85d11a0a000c18f83330419000e01d839f072a33a461c8d0500322bac00180d7017626dc13d8375030a174405881e10d6a0e7c13185e5050606ec0564263868a006416e8f6d24da068c3f940d780760e7c1ca8ce9187209f466881850ba2341400c8aeb06ea092c33b832101ae1f04106c9b7233e06947c640d781da035a001c03b073e0e546748c3904fa334413d837500322bac0c285d1016207846828c290006035e06b8d20816302c413580f710460afa0f0c5d104da0afc410890f0b261b7a06bc0d706421c540f0820d01f6081c423420d8fb2215c1d741e1841a08141af95092525000e01d839f04f60e546748c3904fa33446148d21030a1ad42e88d0503c20dd413181bb05061c5c31983d72bb2000a131c39f007630e41ca8ce91a0a00640c285d10d6a2bac1ba80ad815a045e1eb8116815b2444489890b10c21f84412842701ee0afc05685630e2e098a01dc185072a0e7c1ba80190f36099c55f8ae515ba174435a945d2a4a241c4898207040a)))) (q (q (ReplayFast.packedGroup 6 0x2c410d877d0dce1aec500812f189a06245fb4039819205e43d5800500421c04198866f0d9e019c0cd819109a2068403784650e9a039410a821b0efa1b9c35e86bb1aba2804097861f01ce29940628fd520a6410c01c8fe481cf01743d5802107964b944e4855681cb0cc42328461023a1d1407e83d71b5d01be00286cf0cde192c03f84292aa2191c00a8ea9056a009c2d385ab0b5205b477193af228211547fc406781920084380833112f23834474806f013e03940738ee308da0b6c033840301f9039e97283cb01ad039600280e18cde482a037d2db0f56093c3839243019200140108701066219bc037920b1c1a23a401087ab0e020cc4064812708da035c07382a10aad035e29c84e9019b4b6c3d5824f0e0e25e429c86430d4a14f2037c979029e00fca07806f00fe40e430281c923cd01be0cc846500dd030e54f8dab038d02fe54590f70cde591c32587cf2442203c3db845501ca174c9074031804200c406f40ab991e2b5448c8ca08143321464e94111931021e55f9319158901de568807517e501ae11d83f480c7053c10540519f4a10948f0403199ea0cfc05a90f6805f148c25e80f2804f162c86440258b2a054a00dc4d3009500661538f78802300441a48018802300bc089801b017e009c00883312302009423080310e96144c7d14031821a482a017c11303ea009c08980d6804f006c8c0811300d61dcc10280088023006c8c0811300320d1c04380bf00221bac3ae802e802300c400c8113068e021c1cb801b017e479401396d10d7a0d141ba801b079a0f4c8c08011066204e4b3d40198032006c08980508063006c00c81130062014600480bf09b900c600d850702260d1c04380bf005d009e00d80bf1e3d0096086904680370084018801b1b0600445f1801916e608dc0138d310f2e0fd443387f101560e0c03b815f1af60144012817319f9014600c802116e602ac03b8383022636042f085d102ca3e6c09b806b010d00c600d8011004e006457f81130042189ca32803100a230e45ac850b00ee04347a240518f420fd443488f327fe316484b814280632bfc0188c431a32173c282401b804e00840318051002202840618527263202ac00d9441119e1fc49508ceb2882233441785272632030c00c8aff0042346c0e082eb275a078c160870d0785028600c8aff00424e1c5c28bc30c1601c42a981db11a101460088019004e294c02880a11612260c5e340a18022009c529801915fe018c010894b0aaa234446b88f310da4e4c0e093fe80c7018c60180a1004e3252050c01913062cc2031c01100a6510446b886d267e009c64280530042178c066405f8fee510446687fb0a4e557c172885e80a300849c38d38803700640108b0716e64c1c5ad40118036009c1eb80110042092200dc01b07ae01440088027004202ac61c8c59048208040a1405180360f5c0088243004e008405595fd270e3b5c3b48c7b1865006e00880510022006a028c0270032491a00dc0191629004600d802700a2044c004824d0032008426a80110362040c1c987bf0602085c031834f00bd018e25d8235026615dc0e1405f869a28ea008c1130036002400c84dd00a200441268021014245bc03186f901c21cc410a81f9046a017c845821680a3004400d810d004e014408981d300320084015825500562c5c7ce8f391ef60e4c01a85eb05de22ea028c1130012006401081ef09ba00ac02880cd04aa0a2491840439f3a058c79c401b86920f441e583d7068e010c1a2806b0022044c00c8021001610440428105022a51946ad8d191a121b4438882d5157a12b400d411586e2541ca4788cd1a36347c68086ef11bd04166428c992676327a021c347068a01ac010810505aa04341e581030726411c16782d5005e0044126811300424b942fd9225046a010c614843b09d215ec10b4105821a0d14035811303aa0f441a4825b020a0934101806b02260f2c12d83d107ae040c11a8281066200841c992e502265a9461494ff0ade15c47d1872d0e85041603588bf03da29d4b52825d005d02fe08a81051bbe02fc1e987a523021aac00c8021029a1df40fb872100d60d14a868921072609940be85c50f2612fc0bb414d87a6460405f810507ae1aac3a18019004224840f786fb044504163d283d323021cc439086e9017e04548c0802112420e4c972817d0f2604149a840bf829a1aac8c080bf07a60f5c08a87310e4216e438f81b50ae61cc438e8021075a04340b78ff10dd21bfc0898ced10120b24082875d0052042a0a6c7a50d5600640a6806b1a79053608a810d1bbe02fc1e987a50d56044c00c922d09aa34f43298375068a0bf46369668817f46040288345042e1bb437f87a50d56044c0818115042a1d740a640518f4a460435581130206045410a821700a21cc43a581a911560772028c7a50d56014202fc22502ae04dc08a810d004e006426a84bf02ea0cc40ff850900be03e405f42498ae60924055426386aa077c7be8a9484ab01dc47342498c163b5a0fac01909ba00220f1c0190042387c69c93fd1a5d006e00d90b8832709a417386831bfe595a09cc11300421fcc0c985bd147a045409c84f10e75075621c842883631efc7ab41a988de16b20c1c9730352258a092c3ff005502fe00c8021001610440c187f110ce12d468c82851a35017e05f8103069a) (ReplayFast.packedGroup 6 0x19e010803f032a5ad4033867080bf0d540ef8a9680af1ebc185825300f20b6c32b87c8809b009c01580c90ce600e42a5803700ae1b5c3378021025601340ce4057806e00bc2a58039019219bc01081e1009b0d340c081270aad00de017854b007200ac064866f004200dc02b816103c2010419c9281261e013402a855707a20f4c1e2806b055e0d645c18c1f184a017c60a406b9816449202bc66f005600e42a5802f004e03240cd80370ce61b5c02b8209067204ac1f182af019641ac172907280af00ac01386d70cde00e42a5802f006e19cc6ae80210c9612b402b838124ca038c43b887311d61edc34f8697033a0abc20f83870672449a02bc3e3025500de064819b034200bc01080370e9a19c405d804103bd00de0178fa10ace15dc75d8065167d00be0138021010249b41a7854b007219cc064866f004a00dc0ce900b00ae0c443d783d107a60f1422f88b12d6a00bc077874d03a238cc27d90fb19ed015e6148330806f00941a8802124da0d3c032854b0ce600ac064944300d6190418580df05fe19d40198159006e0cfc0598fe8806f49b41e5873f02cd00ce1a7802f1a8602dc67a40258a9600ac064866f04b209a40328025006e162c15a803306a208244008191034217f43ff84130e3209dc40b81a103221e4c02b806ba4ae0c4202bc12b05820084034830b05fe037c552874d0b924e1c27182471f420ee461381090bca1c544054033805600dc15a802504d201942a5866f0042015c019820906aa098c0ef86d70c82020409587ab0d65015e01580370a9619cc064866f03361c1c15a80f502560b9c7314037804a09a42a580390ce6032401089790cde2ed401b814f007e015c0ca81490f261334b5a8067877208742df8330806f3f5c17390b8804b09a4032854b007219cc01580c902f219bc09b806b05ce08c40128bb5006e0cf48d381192c8e019ca5340378cde0d54131812d05fe1d3407a402584d200e4337867300d60b9c11882e1006e04dc032802b0c96162c03681610dae079c01285ab22860adc891406d8056254440a87e904d200e4337867300d60b9c1188065019205e419e8067027e02e44d1406b84d201942a580390ce600ac06481790cde1f7c0358fff030601b47fe81a1083e05147fc80931ff501b609b826920060adc36b80251ff501ae33786730a9609a42c2802b00721f7c01b80650192192c03685ab03ce01ac19e9059209a06ec037c191034204b41d980bb046901ae09b826900d60d52036c66f0ce6152c134806501922ed482a806d025a0ecc05d874d209101b633786730a9609a42c2802b00721f7c9db881310a220543f4880d107600dc09b80c902f20d54035901d023204ec1ac838f028203fc12f406ba76e203c3db881310a220543f4880d107620640bc864b0b56174c36c806b2036068420f8145202e024c80c406b806e046409d835902b6033c12f838b01b601b4431806a80cf19bc1349647006e05e401082e704624edc40a88130fd2214403791a700ce4542037c2e702f219bc03791490342107c0a291410126450a037c2e7006e05e4337802100ce46840d0841f028a4654049919c80cf04ec1ac80b307164c9c5704065819205a401c93b303d601943c2863501764b94236833080cb19bc01c80c90a960ab4805405b870e037c19f80b321ed00e602c8323004200e402c82fd24da374201cc6730cde00b45da80392a3e117201cc0590cde00b4940803f0ce619d43328bb501920c2c181841f201628ac404874d00ca1184708802f245a49cc719833d021500ae2a580c900560684025402b80560cc431f80c9004225e433780810096064401c80ed100e010480380bb078a0c42015c0c90056066c025402b866200ac064866f00ce0034020900708d2510c02d816b0cae06ac3b88fa1077212f4185863107b1016e02d867509e5019e01096b4805700ac064866f00de401c198808f001a510c23480670c7e053c0ac8675005d023e015805b066203244bc86dd08d2019a037c02b00420e1a033c74d009500ae064824b0662012c0c8802b0c7e027c01c80ed07960b5a01cc235024a11b2013c673002b0cc40648015004e06440d080390a72019c21b874480cf00843d58701004e032400a80390a7214f438f87190cde148c4ef802f03360cc403f846d0c8e089c2d2841d056e061a01cc3310192009c00a83d71b5e1d34076808e804f005406487ab00421c041988e0d0e0e4b6c12788e9004e049c23680d70496046c1eb89790a6e190c4c240278e0e490c0a7940f0199005601380150d45009e01c87ab000a032400a82071c1a23a435d86c125b61c1c92180210e020cc4337864b02b2049c236926d0102272404292f323f614046e6851108820d3c08f91070bca0d9413840158072032404284d103361eac00280210e020cc433786cf0c9602043c680c303162804373806700fe191cb23801525ea0ad4037822708da519c2d3802680df05e4034874d01da2b046218c090a2e08ba033c46504361d3201cc0c900421c04198803904a61db4033806f08ca02fc0c880e50e9902fe19880210e0200e4064876d00de1184185805d291a00140c08015000a19bc367815d201602fa033c66f00720c2c064805d00425234040876d000a1c04198920b000a19bc81c84610afa11943d5802100d2066c1f1874d0f1a)) (q (ReplayFast.packedGroup 6 0x1b6c10a903901a633dc64c802d04c23272017c7af005e0cc431f830b003e00ec9ac8b252a3e00f4360870313be001426a818d24e61bc43938341127e012414d403d803e137401dc13500c1007ea70803d0076007a01ec037004e017440e403b89a6222401f92810d720cec0b8403380760ae407c4023806e010401e80211a3e34640118071288223443158c3300ea00cc07b4023807a010400283310f560084011824b029e0e8c01c801300c6000461185370b7a13bc306403d9a32010468e8023186601d44ab804f006e3394019807700e100ce02080b31909008e00580411a32091c06b80231a3a2d9c01e402381ae002c0208d19048e4d640108d1f0f2a033c04d8e1706ea160c46588d11a2a1b0442b862b01f6083c06a8ccd006e000414c80231dc602f4116831d28f63402011c7ab0d821e0c339893e8043008433980568043008c3558707066a0d141d181b900420f5c005801d01d23384708873d093100be33980368043015c0178023004201cc0bc83d726b23cfc074809f015100be017933d0046033403981790d561b3c39793591f723eec2ad88fd2512015c397864b00423cfc05a80b30c2d00be9c38023019a01cc1eb8179274e2e149ac80611f720d1402b8f61004219cc0c94023804600bc1e9805723020f5c02983d3019a1aac0648ddf0ae600cc06283750746095447381ad011e2a3c99e8c8e8067032401083d70e961d743a186bf009a037401380931c0900be01183d307ae033435587a5005e01ac9ac84d51b1e038c01081f10c820324291875d178a1c7c1a28347006602fc25d87ff18d902fe0788111216a4804252921880671b8c25f87ff0ff900be1e9805702520e8c066802103e2009432080c9009a00046ff896e80470334071802101ca07c4320802301920e8c094805d004a01344b78a4b0001008e9ac80e300420f341e983d7019a1aac32080c91bbe18ec01980bf0baa1d2c011871f068a2d04341891d2ca21cf40179387018503961e9861e81c70f4c02b40df802a08aa06dca630001022e2c6808a81a30b9406840d789ce0102067c0730749031e2e88dea80fb19d40a8404780fa1b9402380c6819b19bc01b4077872a00e2023c245008d007636a80031c86001433a8c1d07ee1b541d381551c86307432083f702620d8c1b380ad003a115a008c01100ed021e0088086818f004406340cb92f2048a064c97903d10316008817e803f004400f40c380220e42054c011015102fe008820c817700442ee40b980221c0205bc01116f102b600885568157004413f40a58022261a04fc011073102760088a1281270044544408f80222ada041c01104210206008926c80fb004425840798022540a037c979010501b6008847880d7004412b406780222aea032c011159d017e0088ad880b70044579404780222ae2020c01115cd00b60088ad080333d5c10f802d1f3e00647b4402dacb608fa00ad359005a4ce40d28015006d00b6020802d068a4ce46f78278805b0d141a6802d0022011c19c9339070e0fec987831b004a1544aeb405780220c6a026c027028d00860108ec2807b084ca85403982d2004caf24037802211ea019cbcd09b900be1df8d22805743e438c40238e3a1ca41ec4013804a009c00983d1004603240a7824b005602941bd402b804e0f4400980250046032465a8c8f0f3a008456a866f00d2012c0558f850322034c06a87ef193227d46349551050216fa011c0c90042009401380230c960f440d78013029e092ca4780a51485008e012802707a2008c2a880270192092c0a780132a92134c49c4023804e0324012824700260f440348251291e008c3cd84e30c6a0f2c70b88d1190e18ac2df80fb01aa318a011c251291e31bc4ab966880270f444bc866f00b21474188830301921c8c00981910e9a11cc4fa81c5008200ac3d5805d0ce60f5c3fc8023037e0a8a015c02107a2009413d8069005600bcb34948f159e324c2e881e509c500be65a8c8f17fa1e742e881cb146100ae064897900b20f441888303002606442398025007a1d340f6802f00562ff2017c66f0ae603749c3823319621744649402b996a0e1464740138192092c1e88311004225e402c807d0356004c33984890b82383402580390aa10056064819b034200b40208025004200541a78ebb24da02041c392810ce215942b3856900aa2aac0108fa10aae02740e883d10f5e199401586cd097204f45008a3b015900ae51a962c804b19cc00a802f0a9600e4339802b019205e43378037032206840cd8057176a1e4c36480250192013401b802f0a9619cc3378179005600e40d0819b00ae2ed403781910bfa1ffc01080df06aa19d401940578cde00840208ebb298a0ce433885671f42016c02f8057203a469c172915680bf462c82b82e502c1016e83e8fd705ca42e202bc6370f9a0e0201bc0390ce6013401b812b126e03240158673009a0084936854b12f201041a68181148e016a026c03901924c3c19c8064806f0324339802f00420204936854b12f219bc01b830b04a606045da821d036e049c02b4037804249b40178673005603244bc806901be2a94012804f221202cc020834d148e0cfa017c0c90ce600e40268067004249b401b80270a9600ac4bc802f00820ce40c08a47261e016a017c0c9007200bc026806700420204936806500bd) (q (ReplayFast.packedGroup 6 0x3400080070746002c0008003000d002e00083f706ea006a003c007001600041ba8023006a008c055800b00020dd400e400787ee00063398009000e003c00083310b7a007c00880151c2205d43658019000a19bcb81801317e6028402e89b2802b3b8c18840118012001c0078001066216f405c808302d200442368ee3044e08845108675005201ea008c009000e003c00083310b7a020c0b480050cde384436586732e060044009cfcf07d9003e00480050cde00360068673085100362128007001200143378cae801319cc00b800700020a0400a8009002e1ebc185801f001d0026198800d002e001c0048281002a18fc00280dd112e3814049867507ae004c01c802b03ed005600b80070042005400680dd19320f4c872805080430cc4003800d000a19bc2308116802f005c1d183a1072e0dd4006808f0042239c5a480cf191e2abc63a401d87de21ac3f0948f12da4afc02d401b804601c4a478c4300b601d401d4017866219cc2308007000a3e8c70284dd001a0dd41fb80031eea03a40474015800a19bc0198cb08027000406c83d10026005401c89df07cd005600c82552cd1004e0a7824b01b5003600380130cde001400a8007002e006c0048001012a0034002866f0592004c4b7400d8b7220f42ce800d0195006e00980070036037c00b80070026000416480050cde25ba00dc0050cde005200bc01d0cde004c0028345002b19cc1f64013802649249728dcd0e56073c2328673141a01f400a8017000e0d141e587f30149005e0d186ed09b9005600380008027001ca7280050ce63812007c43d12d20a72003c0050cde01a4040801d002e001caa8801b1cd2048422a8218800f005c00e83310c7e009c0128007002600fc00a800f00d20014016830b0f5e007ca4683c50d660d5410f814b006100b600b801d004e0094003802d191e01a46498065013a013a016c069000e00740128027002e00b40178385006100be3d1804700d2014c02f8525030900b600e8027000e005c0128cb5008e0e143ce80b1010e2e2c4b583f4802f00740038013007e00bc00b8027004a021425484ad007a0f4c64c8c9d005a247c64f403d804602dc71b8d59018e310a017c00700e20074013802506b6007c0118085264e35641c28c42803b0cd41fb801d000e01c4034802f0077008c6ac8c4300b61e7406080a0805f0fdc00e8023000e01c41ba802e803b0014337801d058e411a00ec3310c7e4d6423286750f96007427b810e803b4d6419882c7000e0204734818f033e007407e8744803b001407040138ce64a0402c801500d20014325801d004a009c00983d300a60f14018814b008100c609580bb00ce013c5fe4013a50201549ac833102f6004c01d83ff0e9a4b9400e802700b20204037800503d600c201dd28100aa016405640318062575a00ec33125020154009805926b21f2c1fb83ff0159004e31f807e800b152c0024007a6b2000c0094005803a001436a83d1000219cc36a80970cde0c4417e803b0072001c53340398d5200e42a840078012000400386d48077002400086730daa225c003c5c3000d00d6a4781cc805f56f4042401b864e006600c80cd1f39006600d834d007a00d479c803b1f32163c3038f5b037a00bc00c9229094e024436388751f0e4a2492583b325ca3e4a01ec01b03f60404004403b80360d3401e804300763e4c79c8f5b005e03ac00080ae808700f479c801b124a21ec40b834d0f723d6a01ec043003500ee01a801b014e180c98683511339006679c8f5b00023e7c00c823d2776203444b923f007601b200dc01b007a0d3c7cf403d8036005c6d2803d1e7200d4160808b06723e1a01ec03d08a2367c7cc403d807a006c022801700923e7c9328871107601e404b827900ae15941fd833901121c4c7c340499d2e006e303801b109e37fc01e401b9eb6005c30380491e722c5c00d802f020e54d400c40499eb6005c6cf8f990952105a021c1fd009500f600080368077116c2308c071f25006e25684a30952012c7cf8f951f3208f400d403580763e7c11e8035007a128c254804b1f2a3e6400dc897096e006c34680990e3100f601a8f391ef60b942f5803b1f3e08f47cd808d0b1e181c58b8925066e4b3c02181b310e221d432681d703b2238494493330c32035438887da806b00ec7cf823d1ef63ce41728607162e005c01a83531eb600bc49d868e806b3ce47bd82e50bd600d401d8f9f047a3e6c2c78607162e00f499988bb105623843ea889111c639ec94f8239112e107c5818c0705023e4a01ecf391ef6163c3038b170092238c01e929e8093005c01d8f9f047a3e6c79c8f7b0b1e181c58b80490452173ca9d83531eb501267bd8f3905ca023447082d1002e00ec7cf83431f0e0eac01a823d0b1e181c58b80d5007a034444b804b01463a3c24d8f94807b0bbc325839280773ce47bd803b002e0d347ad802f120a00040cb403b9e723dec2f582e50c0e2c5c2569265066e21c432588e1032e4cca017cf39005e192c6ff8f7b032e2412017c607162e3ce40178f5b007637fc7bd403b806a07ca017c58f1bfe3dec94f88e311c24ccc177951f0832225a00fc037003e00ec1e987af06620c2c31f802f04a605a402e8039034e003c012894d0079010664c8c9f005a275c9fd8c7c807b1b5406684d3031a14f4365881b0f7a) (ReplayFast.packedGroup 0 0xdc004866f000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34176 : (runProg 6 (evenMask 217) (s34176,get4 s34176 0) p34176).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1.H2 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3906 := (m.poolC true [19] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6263 := (m.poolC false [18, 36] [46] 0 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6415 := (m.poolC false [24, 34] [46] 0 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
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
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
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
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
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
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h34 h36 h44 h84 h86 h88 h90 h94 h100 h102 h104 h106 h112
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u98 := (R u34 Z1712 34)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have good : Claims4 f s34176 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3456,Z6930,(R u1 Z4 1)⟩,⟨(R u94 Z717 94),Z4326,Z7838,(R u94 Z717 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5206 u84 84) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2744 113),Z6098,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3645,Z7081,(R (R Z190 u84 84) u100 100)⟩,⟨Z924,(R (R Z4658 u106 106) u112 112),Z924,Z924⟩,⟨Z2086,(R (R Z5359 u86 86) u112 112),Z2086,Z2086⟩,⟨(R u113 Z2940 113),Z6301,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3848,Z7279,(R u88 Z382 88)⟩,⟨(R u88 Z1159 88),(R Z4912 u102 102),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2344,(R Z5654 u102 102),Z2344,Z2344⟩,⟨Z3118,Z6664,Z3118,Z3118⟩⟩,⟨⟨(R Z587 u44 44),Z4132,(R Z7481 u44 44),(R Z587 u44 44)⟩,⟨Z1404,(R Z5058 u84 84),Z1404,Z1404⟩,⟨(R u113 Z2540 113),(R Z5869 u112 112),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),(R Z6788 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,Z6973,(R u65 Z30 65)⟩,⟨(R u79 Z744 79),Z4426,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 (R u34 Z1822 34) 36),(R Z5244 u84 84),(R u36 (R u34 Z1822 34) 36),(R u36 (R u34 Z1822 34) 36)⟩,⟨(R Z2800 u102 102),(R Z6151 u44 44),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u65 Z233 65),Z3686,(R Z7158 u44 44),(R u65 Z233 65)⟩,⟨(R Z966 u84 84),(R Z4734 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u34 Z2144 34),(R (R Z5393 u86 86) u112 112),(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z2990 u26 26),(R Z6431 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u1 Z424 1),Z3878,Z7304,(R u1 Z424 1)⟩,⟨Z1248,(R Z4941 u86 86),Z1248,Z1248⟩,⟨Z2361,(R Z5728 u112 112),Z2361,Z2361⟩,⟨(R u127 Z3154 127),Z6695,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z609,(R Z4196 u84 84),(R Z7625 u44 44),Z609⟩,⟨(R u90 Z1433 90),(R Z5083 u86 86),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2574 113),Z5978,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3273 63),Z6850,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3560,(R Z7022 u44 44),(R u65 Z64 65)⟩,⟨(R u15 Z764 15),(R Z4488 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),(R (R (R Z5278 u84 84) u102 102) u106 106),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6202,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z272,Z3741,Z7176,Z272⟩,⟨Z1023,(R (R Z4775 u84 84) u102 102),Z1023,Z1023⟩,⟨Z2229,(R Z5436 u106 106),Z2229,Z2229⟩,⟨(R u127 Z3051 127),Z6483,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4000,Z7368,(R Z483 u26 26)⟩,⟨(R u90 Z1323 90),(R Z4984 u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5796 u102 102) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3208,Z6727,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z646 79),(R Z4242 u84 84),(R Z7673 u44 44),(R u79 Z646 79)⟩,⟨Z1493,(R Z5144 u112 112),Z1493,Z1493⟩,⟨(R u113 Z2635 113),Z6018,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,Z6880,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3613,(R Z7048 u44 44),(R u65 Z128 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4592 u102 102),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z2004 104),(R Z5314 u86 86),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u104 Z2891 104),Z6246,(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u79 Z334 79),Z3794,(R Z7222 u44 44),(R u79 Z334 79)⟩,⟨Z1082,(R Z4834 u112 112),Z1082,Z1082⟩,⟨Z2300,(R Z5591 u106 106),Z2300,Z2300⟩,⟨(R Z3096 u44 44),Z6607,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z524 15),Z4072,(R Z7429 u44 44),(R u15 Z524 15)⟩,⟨Z1366,(R (R Z5022 u102 102) u106 106),Z1366,Z1366⟩,⟨(R u49 Z2518 49),(R Z5817 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3233 63),(R Z6759 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4288 u86 86) u106 106),Z7791,(R Z697 u30 30)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5186,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2698 u84 84) u100 100),Z6055,(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3397,Z6905,Z3397,Z3397⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3465,Z6938,(R (R u1 Z18 1) u33 33)⟩,⟨(R u15 Z728 15),(R Z4342 u106 106),Z7842,(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5213 u84 84) u102 102),Z1765,Z1765⟩,⟨Z2767,Z6106,Z2767,Z2767⟩⟩,⟨⟨Z194,Z3661,Z7110,Z194⟩,⟨Z935,(R Z4672 u106 106),Z935,Z935⟩,⟨(R Z2107 u33 33),(R (R Z5366 u86 86) u106 106),(R Z2107 u33 33),(R Z2107 u33 33)⟩,⟨(R u113 Z2952 113),(R Z6331 u44 44),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u104 Z392 104),Z3859,(R Z7284 u44 44),(R u104 Z392 104)⟩,⟨(R u88 Z1216 88),Z4920,(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2349,(R (R Z5676 u102 102) u112 112),Z2349,Z2349⟩,⟨Z3122,(R Z6675 u44 44),Z3122,Z3122⟩⟩,⟨⟨(R Z591 u44 44),Z4148,Z7486,(R Z591 u44 44)⟩,⟨Z1414,(R (R Z5066 u84 84) u106 106),Z1414,Z1414⟩,⟨(R u49 (R u34 Z2544 34) 49),Z5887,(R u49 (R u34 Z2544 34) 49),(R u49 (R u34 Z2544 34) 49)⟩,⟨(R u127 Z3260 127),Z6812,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z6978,Z35⟩,⟨(R u79 Z749 79),Z4440,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1873,(R (R Z5249 u84 84) u102 102),Z1873,Z1873⟩,⟨(R (R Z2804 u86 86) u102 102),Z6159,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z244,Z3703,Z7162,Z244⟩,⟨Z973,(R Z4744 u106 106),Z973,Z973⟩,⟨(R u34 Z2154 34),(R (R Z5401 u86 86) u106 106),(R u34 Z2154 34),(R u34 Z2154 34)⟩,⟨Z3002,Z6440,Z3002,Z3002⟩⟩,⟨⟨(R u65 Z440 65),Z3882,(R Z7327 u44 44),(R u65 Z440 65)⟩,⟨(R Z1260 u26 26),(R Z4946 u86 86),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2365,(R Z5736 u106 106),Z2365,Z2365⟩,⟨(R u127 Z3165 127),Z6706,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z613,(R Z4210 u84 84),Z7631,Z613⟩,⟨Z1447,(R Z5087 u86 86),Z1447,Z1447⟩,⟨(R u49 Z2597 49),Z5983,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3294 127),Z6854,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R Z87 u98 98),Z3575,(R Z7028 u44 44),(R Z87 u98 98)⟩,⟨(R u15 Z768 15),Z4524,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u34 Z1931 34),(R (R Z5284 u84 84) u102 102),(R u34 Z1931 34),(R u34 Z1931 34)⟩,⟨(R u127 Z2852 127),(R Z6215 u44 44),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z295 u102 102),Z3756,Z7185,(R Z295 u102 102)⟩,⟨Z1037,(R Z4782 u84 84),Z1037,Z1037⟩,⟨Z2237,(R Z5447 u106 106),Z2237,Z2237⟩,⟨(R u127 Z3062 127),Z6571,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4024 u106 106),(R Z7390 u44 44),(R u90 Z488 90)⟩,⟨(R u94 (R u90 Z1327 90) 94),Z4990,(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5800 u102 102) u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u94 Z3212 94),Z6739,(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4252 u84 84),(R Z7678 u44 44),(R u79 Z657 79)⟩,⟨(R u94 Z1530 94),(R Z5157 u102 102),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u36 Z2655 36),Z6026,(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3352,Z6885,Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z141,Z3617,Z7052,Z141⟩,⟨Z864,(R (R Z4608 u102 102) u112 112),Z864,Z864⟩,⟨(R u104 Z2010 104),(R (R Z5323 u86 86) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u88 Z2898 88),Z6270,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u79 Z343 79),Z3817,Z7232,(R u79 Z343 79)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4854,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2326,(R Z5604 u112 112),Z2326,Z2326⟩,⟨Z3105,Z6619,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z544 79),Z4092,Z7433,(R u79 Z544 79)⟩,⟨Z1381,(R Z5028 u102 102),Z1381,Z1381⟩,⟨(R u113 Z2527 113),(R Z5838 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3238 63),Z6763,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u94 Z705 94),(R Z4296 u86 86),Z7795,(R u94 Z705 94)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5191,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),Z6071,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3418,(R Z6912 u44 44),Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3491,Z6944,(R u65 Z22 65)⟩,⟨(R u15 Z734 15),(R Z4354 u112 112),(R Z7847 u44 44),(R u15 Z734 15)⟩,⟨Z1808,(R Z5220 u84 84),Z1808,Z1808⟩,⟨Z2773,Z6122,Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),Z3668,Z7115,(R u1 Z206 1)⟩,⟨Z939,Z4700,Z939,Z939⟩,⟨(R Z2130 u106 106),(R Z5370 u86 86),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2958 113),Z6343,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3863,Z7288,(R u104 Z397 104)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z4928 u84 84) u102 102),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2353,(R Z5704 u112 112),Z2353,Z2353⟩,⟨(R u63 Z3128 63),(R Z6682 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z600,(R Z4174 u112 112),Z7575,Z600⟩,⟨(R Z1420 u26 26),(R Z5073 u86 86),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2548 49),Z5955,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u63 Z3265 63),Z6820,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3536,(R Z7004 u44 44),(R u1 Z40 1)⟩,⟨(R u79 Z753 79),(R Z4456 u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1894 u33 33),(R Z5256 u84 84),(R Z1894 u33 33),(R Z1894 u33 33)⟩,⟨(R u63 Z2815 63),Z6166,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z259,Z3718,(R Z7166 u44 44),Z259⟩,⟨Z980,(R Z4752 u86 86),Z980,Z980⟩,⟨Z2203,(R Z5411 u86 86),Z2203,Z2203⟩,⟨Z3018,Z6462,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z3976,Z7335,(R u65 Z449 65)⟩,⟨Z1287,(R Z4951 u86 86),Z1287,Z1287⟩,⟨Z2369,(R Z5747 u112 112),Z2369,Z2369⟩,⟨Z3182,Z6711,Z3182,Z3182⟩⟩,⟨⟨Z617,(R Z4224 u84 84),Z7656,Z617⟩,⟨(R Z1471 u30 30),Z5116,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2610 49),Z5999,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R Z3316 u112 112),Z6870,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3585,Z7032,(R u1 Z102 1)⟩,⟨(R u79 Z789 79),Z4536,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u34 Z1941 34),(R (R Z5296 u84 84) u106 106),(R u34 Z1941 34),(R u34 Z1941 34)⟩,⟨(R Z2881 u24 24),Z6223,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z3761,Z7193,(R (R Z299 u86 86) u102 102)⟩,⟨Z1048,(R (R Z4790 u86 86) u102 102),Z1048,Z1048⟩,⟨Z2278,(R Z5460 u112 112),Z2278,Z2278⟩,⟨Z3073,(R Z6583 u44 44),Z3073,Z3073⟩⟩,⟨⟨(R u90 Z499 90),Z4040,Z7395,(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1333 90) 94),Z4999,(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨(R Z2477 u44 44),(R (R Z5807 u102 102) u112 112),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3217,Z6745,Z3217,Z3217⟩⟩,⟨⟨Z669,(R Z4266 u86 86),Z7682,Z669⟩,⟨(R u94 (R u90 Z1538 90) 94),(R Z5162 u102 102),(R u94 (R u90 Z1538 90) 94),(R u94 (R u90 Z1538 90) 94)⟩,⟨(R u36 Z2667 36),Z6034,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3375,Z6895,Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3632,(R Z7063 u44 44),Z158⟩,⟨(R Z886 u26 26),(R Z4624 u106 106),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R Z5343 u86 86) u102 102),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u112 112)⟩,⟨(R u88 Z2903 88),Z6279,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨Z353,Z3828,Z7236,Z353⟩,⟨Z1141,(R (R Z4869 u102 102) u106 106),Z1141,Z1141⟩,⟨Z2330,(R (R Z5618 u102 102) u106 106),Z2330,Z2330⟩,⟨Z3109,Z6624,Z3109,Z3109⟩⟩,⟨⟨(R u79 Z555 79),(R Z4108 u112 112),Z7462,(R u79 Z555 79)⟩,⟨Z1392,(R Z5041 u106 106),Z1392,Z1392⟩,⟨(R u113 Z2531 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3247 63),(R Z6774 u44 44),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4302 u86 86),(R Z7810 u44 44),(R u94 Z709 94)⟩,⟨(R (R Z1628 u24 24) u30 30),(R (R Z5197 u84 84) u86 86),(R (R Z1628 u24 24) u30 30),(R (R Z1628 u24 24) u30 30)⟩,⟨(R u49 Z2719 49),(R Z6083 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3434,Z6916,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3498,Z6965,(R u65 Z26 65)⟩,⟨(R u15 Z739 15),Z4362,Z7851,(R u15 Z739 15)⟩,⟨(R Z1814 u100 100),(R (R Z5238 u84 84) u102 102),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2778,Z6139,Z2778,Z2778⟩⟩,⟨⟨(R u65 Z225 65),Z3680,Z7142,(R u65 Z225 65)⟩,⟨Z961,(R Z4716 u112 112),Z961,Z961⟩,⟨Z2135,(R (R (R Z5386 u86 86) u102 102) u112 112),Z2135,Z2135⟩,⟨Z2977,Z6414,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),Z3873,Z7292,(R u1 Z414 1)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4935 u84 84),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2357,(R (R Z5721 u102 102) u112 112),Z2357,Z2357⟩,⟨(R u63 Z3140 63),Z6690,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z605,(R (R Z4189 u84 84) u86 86),Z7611,Z605⟩,⟨Z1426,(R (R Z5079 u86 86) u102 102),Z1426,Z1426⟩,⟨(R u113 Z2568 113),Z5963,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3269 63),Z6825,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3542,Z7012,(R u34 (R u1 Z44 1) 34)⟩,⟨(R u15 Z760 15),Z4466,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1912,(R (R Z5264 u84 84) u112 112),Z1912,Z1912⟩,⟨(R u63 Z2826 63),Z6182,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z267,Z3733,Z7170,Z267⟩,⟨Z990,(R Z4764 u112 112),Z990,Z990⟩,⟨Z2218,(R Z5415 u86 86),Z2218,Z2218⟩,⟨(R u63 Z3037 63),(R Z6476 u44 44),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,(R Z3986 u86 86),Z7341,Z472⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z4962 u112 112),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),Z5751,(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R Z3200 u30 30),Z6719,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4236 u84 84),(R Z7662 u44 44),(R u15 Z631 15)⟩,⟨(R u94 Z1481 94),(R Z5134 u112 112),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2624 113),(R Z6011 u44 44),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3322,(R Z6876 u44 44),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3591,Z7036,(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4544,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1948 u40 40),(R (R Z5309 u84 84) u112 112),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6230,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z314 15),Z3765,Z7198,(R u15 Z314 15)⟩,⟨(R Z1071 u86 86),(R Z4797 u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z5480 u102 102),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3089,Z6591,Z3089,Z3089⟩⟩,⟨⟨(R u15 Z513 15),(R Z4058 u86 86),Z7422,(R u15 Z513 15)⟩,⟨Z1343,(R Z5008 u112 112),Z1343,Z1343⟩,⟨(R u49 Z2510 49),(R (R Z5812 u102 102) u112 112),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u94 Z3221 94),Z6749,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩,⟨⟨Z689,(R (R Z4278 u86 86) u102 102),Z7686,Z689⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z5173 u106 106),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R Z2694 u100 100),Z6042,(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3392,Z6899,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z162,Z3639,Z7074,Z162⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4636 u112 112),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),(R Z5350 u86 86),(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u49 Z2920 49),Z6287,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3832,Z7263,(R (R Z377 u24 24) u40 40)⟩,⟨(R Z1153 u24 24),(R Z4900 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2340,(R Z5636 u106 106),Z2340,Z2340⟩,⟨Z3114,(R Z6655 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z565,(R Z4124 u84 84),Z7466,Z565⟩,⟨Z1400,Z5054,Z1400,Z1400⟩,⟨(R u113 Z2535 113),(R Z5853 u112 112),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3251 127),Z6778,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4312 u86 86),Z7817,(R u94 Z713 94)⟩,⟨(R u94 Z1645 94),(R (R Z5202 u84 84) u86 86),(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u113 Z2733 113),Z6091,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3451,Z6923,Z3451,Z3451⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3458,Z6931,(R u1 Z5 1)⟩,⟨Z719,(R Z4334 u102 102),Z7839,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5207 u84 84) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2745 113),Z6099,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3647,Z7095,(R (R Z191 u84 84) u100 100)⟩,⟨Z925,(R (R Z4660 u106 106) u112 112),Z925,Z925⟩,⟨Z2096,(R Z5360 u86 86),Z2096,Z2096⟩,⟨(R u113 Z2943 113),Z6318,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3849,Z7281,(R u104 (R u88 Z389 88) 104)⟩,⟨(R u88 Z1161 88),(R Z4914 u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2345,(R Z5656 u106 106),Z2345,Z2345⟩,⟨Z3119,Z6667,Z3119,Z3119⟩⟩,⟨⟨(R Z588 u44 44),Z4138,(R Z7482 u44 44),(R Z588 u44 44)⟩,⟨Z1411,(R Z5060 u84 84),Z1411,Z1411⟩,⟨Z2541,(R Z5870 u112 112),Z2541,Z2541⟩,⟨(R u127 Z3256 127),Z6790,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3514,Z6974,(R u65 Z31 65)⟩,⟨(R u79 Z745 79),Z4428,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u36 Z1828 36),(R Z5245 u84 84),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R Z2801 u86 86),Z6154,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z7159,(R u65 Z237 65)⟩,⟨(R Z967 u84 84),(R Z4735 u86 86),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u34 Z2145 34),(R (R Z5397 u86 86) u106 106),(R u34 Z2145 34),(R u34 Z2145 34)⟩,⟨(R Z2991 u26 26),Z6434,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u1 Z426 1),Z3879,Z7305,(R u1 Z426 1)⟩,⟨(R Z1256 u26 26),(R (R Z4943 u86 86) u102 102),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2362,(R Z5733 u106 106),Z2362,Z2362⟩,⟨(R u127 Z3162 127),Z6698,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z610,(R Z4202 u84 84),(R Z7626 u44 44),Z610⟩,⟨(R u90 Z1436 90),(R (R Z5084 u86 86) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u113 Z2576 113),Z5979,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3274 63),(R Z6851 u44 44),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3561,Z7023,(R u65 Z66 65)⟩,⟨(R u15 Z765 15),(R Z4500 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R (R (R Z5281 u84 84) u102 102) u112 112),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6210,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z275,Z3742,Z7180,Z275⟩,⟨Z1025,(R (R Z4777 u84 84) u106 106),Z1025,Z1025⟩,⟨Z2230,(R Z5439 u112 112),Z2230,Z2230⟩,⟨(R u127 Z3056 127),Z6486,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4002,Z7386,(R Z484 u26 26)⟩,⟨(R u90 Z1324 90),(R Z4987 u112 112),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5797 u102 102) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3209,Z6728,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),(R Z4244 u84 84),Z7674,(R u79 Z647 79)⟩,⟨Z1499,Z5145,Z1499,Z1499⟩,⟨(R u113 Z2636 113),Z6019,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3327,Z6881,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3614,Z7049,(R u65 Z129 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4596 u102 102) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u104 Z2006 104),(R Z5316 u86 86),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u88 Z2892 88),Z6258,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z335 79),Z3810,Z7226,(R u79 Z335 79)⟩,⟨Z1083,Z4836,Z1083,Z1083⟩,⟨Z2312,(R Z5594 u112 112),Z2312,Z2312⟩,⟨(R Z3097 u44 44),(R Z6610 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z531 15),Z4074,Z7430,(R u15 Z531 15)⟩,⟨Z1375,(R (R Z5025 u102 102) u112 112),Z1375,Z1375⟩,⟨(R u49 (R Z2524 u33 33) 49),(R (R Z5819 u106 106) u112 112),(R u49 (R Z2524 u33 33) 49),(R u49 (R Z2524 u33 33) 49)⟩,⟨(R u63 Z3234 63),Z6760,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z702,(R Z4290 u86 86),Z7792,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5187 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2699 u84 84) u100 100),Z6066,(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3399,Z6908,Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R Z6941 u44 44),(R u65 Z19 65)⟩,⟨(R u15 Z730 15),Z4346,(R Z7844 u44 44),(R u15 Z730 15)⟩,⟨(R u36 Z1770 36),(R (R Z5215 u84 84) u106 106),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2768,Z6107,Z2768,Z2768⟩⟩,⟨⟨(R u1 Z195 1),Z3663,Z7112,(R u1 Z195 1)⟩,⟨Z936,(R Z4680 u112 112),Z936,Z936⟩,⟨(R Z2108 u33 33),(R Z5367 u86 86),(R Z2108 u33 33),(R Z2108 u33 33)⟩,⟨(R u113 Z2953 113),Z6334,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z393 88),Z3860,(R Z7285 u44 44),(R u88 Z393 88)⟩,⟨(R u88 Z1217 88),(R (R Z4921 u84 84) u86 86),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2350,(R Z5677 u102 102),Z2350,Z2350⟩,⟨Z3123,(R Z6678 u44 44),Z3123,Z3123⟩⟩,⟨⟨Z593,(R Z4154 u102 102),Z7487,Z593⟩,⟨(R Z1415 u26 26),(R (R Z5069 u84 84) u112 112),(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2545 49),Z5891,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3261 127),(R Z6813 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3524,Z6979,(R u1 Z37 1)⟩,⟨(R u79 Z750 79),Z4448,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1879,(R (R Z5251 u84 84) u106 106),Z1879,Z1879⟩,⟨(R (R Z2805 u86 86) u102 102),Z6160,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨Z247,Z3704,(R Z7163 u44 44),Z247⟩,⟨Z974,(R Z4747 u112 112),Z974,Z974⟩,⟨Z2155,(R (R Z5402 u86 86) u106 106),Z2155,Z2155⟩,⟨(R u90 Z3004 90),Z6442,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u65 Z441 65),Z3883,Z7328,(R u65 Z441 65)⟩,⟨(R u90 Z1262 90),(R (R Z4948 u86 86) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2366,(R Z5737 u106 106),Z2366,Z2366⟩,⟨(R u127 Z3166 127),Z6707,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z614,(R Z4212 u84 84),Z7632,Z614⟩,⟨Z1464,(R Z5093 u102 102),Z1464,Z1464⟩,⟨(R u49 Z2598 49),Z5994,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3295 127),Z6855,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z88,Z3577,(R Z7029 u44 44),Z88⟩,⟨(R u79 Z785 79),(R Z4528 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1932,(R (R Z5285 u84 84) u106 106),Z1932,Z1932⟩,⟨Z2859,Z6218,Z2859,Z2859⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3758,Z7186,(R (R Z296 u86 86) u102 102)⟩,⟨Z1038,(R Z4783 u84 84),Z1038,Z1038⟩,⟨Z2238,(R Z5450 u112 112),Z2238,Z2238⟩,⟨(R u127 Z3063 127),Z6578,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4032,(R Z7391 u44 44),(R u90 Z491 90)⟩,⟨(R u90 Z1329 90),(R Z4993 u102 102),(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5801 u102 102) u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u94 Z3213 94),Z6742,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4254 u86 86),(R Z7679 u44 44),(R u79 Z658 79)⟩,⟨(R u94 (R u90 Z1532 90) 94),(R (R Z5158 u102 102) u106 106),(R u94 (R u90 Z1532 90) 94),(R u94 (R u90 Z1532 90) 94)⟩,⟨(R u36 Z2664 36),Z6027,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3355,Z6886,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3618,Z7053,(R u36 Z148 36)⟩,⟨Z876,(R Z4612 u102 102),Z876,Z876⟩,⟨(R u104 Z2013 104),(R Z5326 u86 86),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u104 Z2899 104),(R Z6274 u44 44),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u79 Z344 79),Z3823,(R Z7233 u44 44),(R u79 Z344 79)⟩,⟨(R (R Z1100 u24 24) u30 30),(R Z4855 u112 112),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2327,Z5605,Z2327,Z2327⟩,⟨Z3106,Z6620,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z545 79),Z4098,Z7453,(R u79 Z545 79)⟩,⟨Z1388,(R Z5032 u112 112),Z1388,Z1388⟩,⟨(R u113 Z2528 113),(R (R Z5839 u106 106) u112 112),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3239 63),Z6764,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z706,(R (R Z4298 u86 86) u112 112),Z7796,Z706⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5193 u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),Z6078,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3420,Z6913,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3493,Z6945,(R u65 Z23 65)⟩,⟨(R u15 Z735 15),(R Z4356 u112 112),(R Z7848 u44 44),(R u15 Z735 15)⟩,⟨Z1809,(R Z5221 u84 84),Z1809,Z1809⟩,⟨Z2774,Z6134,Z2774,Z2774⟩⟩,⟨⟨(R u1 Z207 1),Z3670,Z7116,(R u1 Z207 1)⟩,⟨Z940,Z4708,Z940,Z940⟩,⟨(R Z2131 u106 106),(R Z5371 u86 86),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2961,Z6346,Z2961,Z2961⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3864,Z7289,(R u104 (R u88 Z398 88) 104)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z4930 u84 84) u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2354,Z5706,Z2354,Z2354⟩,⟨(R u63 Z3136 63),(R Z6683 u44 44),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z601,(R Z4176 u112 112),Z7577,Z601⟩,⟨(R u90 Z1421 90),(R Z5075 u86 86),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 (R u34 Z2549 34) 49),Z5958,(R u49 (R u34 Z2549 34) 49),(R u49 (R u34 Z2549 34) 49)⟩,⟨(R u63 Z3266 63),Z6821,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3538,Z7006,(R u1 Z41 1)⟩,⟨(R u79 Z754 79),Z4458,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1896 u33 33),(R (R Z5259 u84 84) u102 102),(R Z1896 u33 33),(R Z1896 u33 33)⟩,⟨(R u63 Z2820 63),Z6170,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z261,Z3719,Z7167,Z261⟩,⟨Z984,Z4757,Z984,Z984⟩,⟨(R Z2212 u44 44),(R (R Z5412 u86 86) u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3024 63),Z6470,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3980,(R Z7338 u44 44),(R u65 Z450 65)⟩,⟨(R u94 (R u90 Z1315 90) 94),Z4955,(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2370,(R Z5748 u112 112),Z2370,Z2370⟩,⟨Z3188,Z6714,Z3188,Z3188⟩⟩,⟨⟨Z618,(R (R Z4226 u84 84) u106 106),Z7657,Z618⟩,⟨(R u94 Z1478 94),(R Z5118 u102 102),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2621 113),Z6006,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3317,Z6871,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3586,Z7033,(R u1 Z104 1)⟩,⟨(R u79 Z790 79),(R Z4538 u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u34 Z1942 34),(R (R Z5297 u84 84) u106 106),(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6224,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z300,Z3762,Z7194,Z300⟩,⟨Z1064,(R (R Z4792 u86 86) u106 106),Z1064,Z1064⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),Z5462,(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨Z3075,Z6587,Z3075,Z3075⟩⟩,⟨⟨(R u90 Z502 90),Z4052,Z7411,(R u90 Z502 90)⟩,⟨(R u90 Z1334 90),Z5001,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2478 u40 40),(R Z5808 u102 102),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u94 Z3218 94),Z6746,(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩,⟨⟨Z671,(R Z4270 u86 86),Z7683,Z671⟩,⟨(R u94 (R u90 Z1539 90) 94),(R Z5163 u102 102),(R u94 (R u90 Z1539 90) 94),(R u94 (R u90 Z1539 90) 94)⟩,⟨Z2669,Z6035,Z2669,Z2669⟩,⟨Z3376,(R Z6896 u44 44),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3633,Z7066,(R u36 Z159 36)⟩,⟨Z887,Z4628,Z887,Z887⟩,⟨(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R Z5345 u86 86) u106 106),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2078 u100 100) u102 102) 104) u112 112)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6282,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R Z374 u24 24),Z3829,Z7237,(R Z374 u24 24)⟩,⟨Z1142,(R (R Z4872 u102 102) u112 112),Z1142,Z1142⟩,⟨Z2331,(R (R Z5621 u102 102) u112 112),Z2331,Z2331⟩,⟨Z3111,Z6626,Z3111,Z3111⟩⟩,⟨⟨(R u79 Z556 79),Z4112,(R Z7463 u44 44),(R u79 Z556 79)⟩,⟨Z1393,(R Z5051 u112 112),Z1393,Z1393⟩,⟨(R u113 Z2532 113),(R (R Z5849 u106 106) u112 112),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3248 127),Z6775,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,(R Z4304 u86 86),Z7812,Z710⟩,⟨(R Z1629 u30 30),(R (R (R Z5199 u84 84) u86 86) u102 102),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2727 113),Z6086,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3436,Z6917,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3500,(R Z6966 u44 44),(R u65 Z27 65)⟩,⟨(R u15 Z741 15),Z4366,Z7852,(R u15 Z741 15)⟩,⟨(R Z1815 u100 100),(R (R Z5240 u84 84) u106 106),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2779,Z6146,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z226 65),Z3682,Z7144,(R u65 Z226 65)⟩,⟨Z963,(R Z4718 u112 112),Z963,Z963⟩,⟨(R u34 Z2141 34),(R (R Z5387 u86 86) u102 102),(R u34 Z2141 34),(R u34 Z2141 34)⟩,⟨(R Z2987 u26 26),Z6415,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,Z7295,(R u1 Z415 1)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4936 u84 84),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2358,(R Z5722 u102 102),Z2358,Z2358⟩,⟨(R u127 Z3151 127),Z6691,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z606,(R (R Z4190 u84 84) u86 86),Z7619,Z606⟩,⟨Z1427,(R Z5080 u86 86),Z1427,Z1427⟩,⟨(R u113 Z2569 113),Z5966,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3270 63),Z6826,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3553,Z7013,(R u34 (R u1 Z45 1) 34)⟩,⟨(R u15 Z761 15),Z4468,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),(R Z5265 u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),Z6186,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z268,Z3735,Z7171,Z268⟩,⟨(R Z991 u24 24),(R (R Z4768 u84 84) u86 86),(R Z991 u24 24),(R Z991 u24 24)⟩,⟨Z2219,(R Z5416 u86 86),Z2219,Z2219⟩,⟨(R u127 Z3045 127),Z6478,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3990,Z7342,(R Z480 u26 26)⟩,⟨(R u94 (R u90 Z1320 90) 94),Z4965,(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨(R (R Z2397 u106 106) u112 112),Z5752,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R Z3201 u30 30),Z6722,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4238 u84 84) u112 112),Z7663,(R u15 Z632 15)⟩,⟨(R u94 Z1482 94),(R Z5139 u102 102),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2632 113),Z6014,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3323,(R Z6877 u44 44),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3593,Z7038,(R u65 Z118 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4546,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1977,(R Z5310 u84 84),Z1977,Z1977⟩,⟨Z2886,Z6231,Z2886,Z2886⟩⟩,⟨⟨(R u15 Z317 15),Z3771,Z7199,(R u15 Z317 15)⟩,⟨(R Z1072 u86 86),(R Z4806 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R (R Z2293 u100 100) u112 112),(R (R Z5490 u106 106) u112 112),(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨(R Z3092 u44 44),Z6592,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4060 u86 86),Z7425,(R u15 Z517 15)⟩,⟨Z1345,Z5009,Z1345,Z1345⟩,⟨(R u49 Z2511 49),(R (R Z5813 u102 102) u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3222 94),Z6752,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩,⟨⟨(R Z694 u30 30),(R Z4282 u86 86),Z7687,(R Z694 u30 30)⟩,⟨Z1553,(R (R Z5174 u106 106) u112 112),Z1553,Z1553⟩,⟨(R Z2695 u84 84),Z6043,(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3393,Z6900,Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z172,Z3641,(R Z7077 u44 44),Z172⟩,⟨Z917,Z4640,Z917,Z917⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R Z5352 u86 86),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u112 112)⟩,⟨(R u49 Z2921 49),Z6290,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3842,Z7268,(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1154 u24 24),(R Z4904 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2341,(R Z5639 u112 112),Z2341,Z2341⟩,⟨Z3115,Z6658,Z3115,Z3115⟩⟩,⟨⟨Z577,(R Z4126 u86 86),Z7467,Z577⟩,⟨Z1401,Z5055,Z1401,Z1401⟩,⟨(R u113 Z2536 113),(R Z5857 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3252 127),Z6781,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u94 Z714 94),Z4318,(R Z7835 u44 44),(R u94 Z714 94)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z5203 u84 84) u86 86),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u113 Z2738 113),Z6092,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3452,Z6926,Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3460,Z6934,(R u1 Z9 1)⟩,⟨(R u15 Z726 15),(R Z4336 u102 102),Z7840,(R u15 Z726 15)⟩,⟨(R u36 (R u34 Z1723 34) 36),(R Z5210 u84 84),(R u36 (R u34 Z1723 34) 36),(R u36 (R u34 Z1723 34) 36)⟩,⟨Z2750,Z6102,Z2750,Z2750⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3654,Z7106,(R (R Z192 u84 84) u100 100)⟩,⟨Z926,(R Z4664 u106 106),Z926,Z926⟩,⟨(R Z2104 u33 33),(R (R Z5364 u86 86) u102 102),(R Z2104 u33 33),(R Z2104 u33 33)⟩,⟨(R u113 Z2946 113),Z6326,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z390,Z3854,Z7282,Z390⟩,⟨(R u88 Z1162 88),(R Z4917 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2347,(R Z5659 u112 112),Z2347,Z2347⟩,⟨Z3120,Z6670,Z3120,Z3120⟩⟩,⟨⟨(R Z589 u44 44),Z4140,Z7483,(R Z589 u44 44)⟩,⟨Z1412,(R Z5062 u84 84),Z1412,Z1412⟩,⟨(R u49 Z2542 49),Z5875,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),Z6791,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3515,Z6976,(R u65 Z32 65)⟩,⟨(R u79 Z747 79),(R Z4436 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u36 (R u34 Z1834 34) 36),(R Z5246 u84 84),(R u36 (R u34 Z1834 34) 36),(R u36 (R u34 Z1834 34) 36)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6155,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z238 65),Z3699,Z7160,(R u65 Z238 65)⟩,⟨Z969,Z4740,Z969,Z969⟩,⟨Z2146,(R (R (R Z5399 u86 86) u106 106) u112 112),Z2146,Z2146⟩,⟨Z2992,Z6438,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z434 65),Z3880,Z7306,(R u65 Z434 65)⟩,⟨(R Z1257 u26 26),(R Z4944 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2363,(R (R Z5734 u106 106) u112 112),Z2363,Z2363⟩,⟨(R u127 Z3163 127),Z6703,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z611,(R Z4204 u84 84),Z7629,Z611⟩,⟨Z1439,(R Z5085 u86 86),Z1439,Z1439⟩,⟨(R Z2593 u98 98),Z5981,(R Z2593 u98 98),(R Z2593 u98 98)⟩,⟨(R u127 Z3291 127),Z6852,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3572,Z7026,(R u65 Z67 65)⟩,⟨(R u15 Z766 15),(R Z4520 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u34 Z1929 34),(R (R Z5282 u84 84) u102 102),(R u34 Z1929 34),(R u34 Z1929 34)⟩,⟨(R u127 Z2849 127),Z6211,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z284,Z3745,(R Z7183 u44 44),Z284⟩,⟨Z1031,(R (R Z4780 u84 84) u112 112),Z1031,Z1031⟩,⟨Z2235,Z5442,Z2235,Z2235⟩,⟨(R u127 Z3057 127),Z6487,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4006,Z7387,(R Z485 u26 26)⟩,⟨(R u94 (R u90 Z1325 90) 94),Z4988,(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5798 u102 102) u106 106) u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u94 Z3210 94),Z6729,(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4246 u84 84),Z7675,(R u79 Z648 79)⟩,⟨(R u94 (R u90 Z1527 90) 94),Z5146,(R u94 (R u90 Z1527 90) 94),(R u94 (R u90 Z1527 90) 94)⟩,⟨Z2645,Z6022,Z2645,Z2645⟩,⟨Z3328,Z6882,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3615,Z7050,(R u65 Z130 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4600 u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2007 104),(R (R Z5318 u86 86) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6262,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u79 Z340 79),Z3813,Z7229,(R u79 Z340 79)⟩,⟨Z1086,Z4838,Z1086,Z1086⟩,⟨Z2318,(R Z5599 u102 102),Z2318,Z2318⟩,⟨Z3099,(R Z6611 u44 44),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z539 79),Z4078,Z7431,(R u79 Z539 79)⟩,⟨Z1376,(R Z5026 u102 102),Z1376,Z1376⟩,⟨(R u113 Z2525 113),(R Z5824 u112 112),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3235 63),Z6761,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u94 Z703 94),(R Z4292 u86 86),Z7793,(R u94 Z703 94)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5189 u112 112),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,Z6067,Z2700,Z2700⟩,⟨Z3412,Z6909,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3488,Z6942,(R u65 Z20 65)⟩,⟨(R u15 Z731 15),Z4348,(R Z7845 u44 44),(R u15 Z731 15)⟩,⟨Z1783,(R (R Z5218 u84 84) u112 112),Z1783,Z1783⟩,⟨Z2769,Z6110,Z2769,Z2769⟩⟩,⟨⟨(R u1 Z200 1),Z3665,(R Z7113 u44 44),(R u1 Z200 1)⟩,⟨Z937,Z4692,Z937,Z937⟩,⟨(R Z2109 u33 33),(R Z5368 u86 86),(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R u113 Z2955 113),Z6338,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3861,(R Z7286 u44 44),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u88 Z1218 88),(R Z4924 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2351,(R (R Z5689 u106 106) u112 112),Z2351,Z2351⟩,⟨Z3124,(R Z6679 u44 44),Z3124,Z3124⟩⟩,⟨⟨Z595,(R Z4164 u106 106),(R Z7573 u44 44),Z595⟩,⟨(R Z1416 u26 26),(R Z5070 u84 84),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2546 49),(R Z5935 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3263 127),Z6815,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3525,Z6980,(R u1 Z38 1)⟩,⟨(R u79 Z751 79),Z4450,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1892 u33 33),(R (R Z5254 u84 84) u112 112),(R Z1892 u33 33),(R Z1892 u33 33)⟩,⟨Z2806,Z6162,Z2806,Z2806⟩⟩,⟨⟨Z250,Z3706,(R Z7164 u44 44),Z250⟩,⟨Z978,Z4749,Z978,Z978⟩,⟨(R u34 Z2156 34),(R (R Z5404 u86 86) u112 112),(R u34 Z2156 34),(R u34 Z2156 34)⟩,⟨(R u90 Z3006 90),Z6446,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,Z7331,(R u65 Z446 65)⟩,⟨(R u90 Z1264 90),(R Z4949 u86 86),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2367,(R Z5743 u112 112),Z2367,Z2367⟩,⟨Z3175,Z6708,Z3175,Z3175⟩⟩,⟨⟨Z615,(R (R Z4218 u84 84) u102 102),Z7652,Z615⟩,⟨Z1465,(R Z5095 u106 106),Z1465,Z1465⟩,⟨(R u49 Z2607 49),Z5995,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3297 127),Z6860,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3578,(R Z7030 u44 44),(R u1 Z91 1)⟩,⟨(R u79 Z786 79),Z4530,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1933,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1933,Z1933⟩,⟨Z2870,Z6219,Z2870,Z2870⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z3759,Z7187,(R (R Z297 u86 86) u102 102)⟩,⟨Z1044,(R Z4786 u86 86),Z1044,Z1044⟩,⟨Z2240,(R Z5455 u102 102),Z2240,Z2240⟩,⟨Z3068,Z6579,Z3068,Z3068⟩⟩,⟨⟨Z496,(R Z4034 u112 112),Z7392,Z496⟩,⟨(R u94 (R u90 Z1331 90) 94),(R Z4995 u106 106),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z5802 u102 102),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3215,(R Z6743 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z659 79),(R Z4256 u86 86),(R Z7680 u44 44),(R u79 Z659 79)⟩,⟨(R u94 (R u90 Z1533 90) 94),(R Z5160 u102 102),(R u94 (R u90 Z1533 90) 94),(R u94 (R u90 Z1533 90) 94)⟩,⟨Z2665,Z6030,Z2665,Z2665⟩,⟨Z3357,Z6889,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u36 Z154 36),Z3619,Z7056,(R u36 Z154 36)⟩,⟨Z877,(R Z4616 u102 102),Z877,Z877⟩,⟨Z2029,(R Z5340 u86 86),Z2029,Z2029⟩,⟨(R u88 Z2900 88),(R Z6275 u44 44),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u79 Z346 79),Z3826,Z7234,(R u79 Z346 79)⟩,⟨(R (R Z1102 u24 24) u30 30),Z4857,(R (R Z1102 u24 24) u30 30),(R (R Z1102 u24 24) u30 30)⟩,⟨Z2328,Z5606,Z2328,Z2328⟩,⟨Z3107,Z6622,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z550 79),Z4100,Z7458,(R u79 Z550 79)⟩,⟨Z1389,(R (R Z5038 u106 106) u112 112),Z1389,Z1389⟩,⟨(R u113 Z2529 113),(R (R Z5843 u106 106) u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3241 63),Z6767,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u94 Z707 94),(R (R Z4300 u86 86) u112 112),(R Z7808 u44 44),(R u94 Z707 94)⟩,⟨Z1606,(R (R Z5195 u84 84) u86 86),Z1606,Z1606⟩,⟨(R u49 Z2713 49),Z6079,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3432,Z6914,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3495,Z6959,(R u65 Z24 65)⟩,⟨(R u15 Z737 15),Z4358,Z7849,(R u15 Z737 15)⟩,⟨(R Z1812 u100 100),(R Z5235 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2776,Z6135,Z2776,Z2776⟩⟩,⟨⟨(R u1 Z213 1),Z3671,Z7117,(R u1 Z213 1)⟩,⟨Z941,(R Z4710 u112 112),Z941,Z941⟩,⟨(R Z2133 u106 106),(R Z5372 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z2965,Z6347,Z2965,Z2965⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3866,Z7290,(R u104 (R u88 Z399 88) 104)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4933 u84 84) u112 112),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2355,(R Z5717 u102 102),Z2355,Z2355⟩,⟨(R u63 Z3137 63),(R Z6686 u44 44),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z602,Z4180,Z7603,Z602⟩,⟨(R u90 Z1423 90),(R Z5076 u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u49 Z2550 49),Z5959,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3267 63),Z6823,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3539,Z7007,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u79 Z757 79),Z4460,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1897 u33 33),(R Z5260 u84 84),(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u63 Z2821 63),Z6171,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨Z262,Z3721,Z7168,Z262⟩,⟨Z985,(R Z4759 u102 102),Z985,Z985⟩,⟨(R Z2214 u44 44),(R (R Z5413 u86 86) u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3025 63),(R Z6474 u44 44),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3982 u84 84),Z7339,(R u65 Z452 65)⟩,⟨(R u90 Z1316 90),(R Z4957 u102 102),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2384,(R Z5749 u112 112),Z2384,Z2384⟩,⟨Z3194,Z6715,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4228 u84 84) u106 106),Z7658,(R u15 Z621 15)⟩,⟨(R u94 Z1479 94),Z5125,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2622 113),Z6007,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3318,Z6873,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3587,Z7034,(R u65 Z115 65)⟩,⟨(R u79 Z792 79),(R Z4540 u112 112),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u34 Z1943 34),(R (R Z5307 u84 84) u112 112),(R u34 Z1943 34),(R u34 Z1943 34)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6226,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z308 15),Z3763,Z7196,(R u15 Z308 15)⟩,⟨Z1065,(R (R Z4795 u86 86) u112 112),Z1065,Z1065⟩,⟨(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R Z5477 u102 102) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112),(R (R (R Z2290 u100 100) u106 106) u112 112)⟩,⟨Z3084,Z6588,Z3084,Z3084⟩⟩,⟨⟨(R Z507 u106 106),(R Z4054 u84 84),Z7415,(R Z507 u106 106)⟩,⟨(R u90 Z1338 90),(R Z5003 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5810 u102 102),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u94 Z3219 94),Z6747,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨Z676,(R Z4272 u86 86),Z7684,Z676⟩,⟨(R u94 Z1542 94),(R Z5164 u102 102),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2678,Z6038,Z2678,Z2678⟩,⟨Z3378,Z6897,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3635,Z7067,(R u36 Z160 36)⟩,⟨(R Z888 u26 26),Z4632,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5348 u86 86) u112 112),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6283,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R Z375 u40 40),Z3830,(R Z7260 u44 44),(R Z375 u40 40)⟩,⟨(R Z1150 u24 24),(R (R Z4885 u106 106) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2338,(R Z5623 u102 102),Z2338,Z2338⟩,⟨Z3112,Z6627,Z3112,Z3112⟩⟩,⟨⟨(R u79 Z557 79),Z4120,Z7464,(R u79 Z557 79)⟩,⟨Z1394,(R Z5052 u112 112),Z1394,Z1394⟩,⟨(R u113 Z2533 113),(R Z5850 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3249 127),Z6776,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4306 u86 86),Z7813,(R u94 Z711 94)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5200 u84 84) u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2731 113),Z6087,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3437,Z6919,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3508,Z6968,(R u65 Z28 65)⟩,⟨(R u79 Z742 79),Z4368,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1817,(R Z5241 u84 84),Z1817,Z1817⟩,⟨Z2781,Z6147,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z227 65),Z3683,Z7150,(R u65 Z227 65)⟩,⟨(R Z964 u84 84),(R Z4720 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2142,(R (R Z5388 u86 86) u102 102),Z2142,Z2142⟩,⟨(R Z2988 u26 26),Z6418,(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R u1 Z420 1),Z3875,Z7299,(R u1 Z420 1)⟩,⟨Z1235,(R Z4937 u86 86),Z1235,Z1235⟩,⟨Z2359,(R Z5723 u102 102),Z2359,Z2359⟩,⟨(R u127 Z3152 127),Z6692,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z607,(R (R Z4192 u84 84) u86 86),Z7621,Z607⟩,⟨Z1430,(R (R Z5081 u86 86) u106 106),Z1430,Z1430⟩,⟨(R u113 Z2571 113),Z5967,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3271 63),Z6827,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3555,Z7014,(R u65 Z62 65)⟩,⟨(R u15 Z762 15),Z4472,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R Z5266 u84 84),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6198,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z269,Z3738,Z7172,Z269⟩,⟨(R Z995 u24 24),(R Z4771 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z2223,Z5431,Z2223,Z2223⟩,⟨(R u127 Z3049 127),Z6479,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z481,Z3992,(R Z7365 u44 44),Z481⟩,⟨(R u94 (R u90 Z1321 90) 94),Z4980,(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z5789 u102 102) u106 106),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R Z3202 u30 30),Z6723,(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4240 u84 84) u112 112),Z7664,(R u15 Z634 15)⟩,⟨(R u94 Z1483 94),(R Z5141 u106 106),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2633 113),Z6015,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3324,Z6878,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,Z7041,(R u65 Z126 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4548,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2001 u40 40),(R Z5311 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u104 Z2888 104),Z6234,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u15 Z320 15),Z3773,Z7201,(R u15 Z320 15)⟩,⟨(R Z1074 u86 86),Z4827,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R (R Z2294 u100 100) u106 106) u112 112),(R Z5493 u106 106),(R (R (R Z2294 u100 100) u106 106) u112 112),(R (R (R Z2294 u100 100) u106 106) u112 112)⟩,⟨(R Z3094 u44 44),Z6595,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),Z4062,Z7426,(R u15 Z518 15)⟩,⟨Z1356,Z5010,Z1356,Z1356⟩,⟨(R u49 Z2514 49),(R Z5814 u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u94 Z3223 94),Z6755,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4284 u86 86),(R Z7788 u44 44),(R Z695 u30 30)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2696 u84 84) u100 100),Z6050,(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3394,Z6901,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3642,Z7079,(R Z188 u84 84)⟩,⟨Z922,Z4648,Z922,Z922⟩,⟨Z2083,(R (R Z5354 u86 86) u102 102),Z2083,Z2083⟩,⟨(R u49 Z2927 49),Z6291,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3845,Z7269,(R (R Z379 u24 24) u40 40)⟩,⟨(R u88 Z1156 88),(R Z4905 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2342,(R Z5647 u112 112),Z2342,Z2342⟩,⟨Z3116,Z6659,Z3116,Z3116⟩⟩,⟨⟨Z579,(R Z4128 u86 86),Z7477,Z579⟩,⟨Z1402,Z5056,Z1402,Z1402⟩,⟨(R u113 Z2537 113),Z5862,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3253 127),Z6784,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z715,Z4320,(R Z7836 u44 44),Z715⟩,⟨(R u94 (R u88 Z1647 88) 94),(R (R (R Z5204 u84 84) u86 86) u112 112),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2739 113),Z6095,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3454,(R Z6927 u44 44),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3464,Z6937,(R u1 Z12 1)⟩,⟨(R u15 Z727 15),Z4340,Z7841,(R u15 Z727 15)⟩,⟨(R u34 (R Z1737 u33 33) 34),(R Z5211 u84 84),(R u34 (R Z1737 u33 33) 34),(R u34 (R Z1737 u33 33) 34)⟩,⟨Z2753,Z6103,Z2753,Z2753⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3658,Z7109,(R (R Z193 u84 84) u100 100)⟩,⟨Z934,(R Z4668 u106 106),Z934,Z934⟩,⟨(R Z2105 u33 33),(R Z5365 u86 86),(R Z2105 u33 33),(R Z2105 u33 33)⟩,⟨(R u113 Z2947 113),(R Z6330 u44 44),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3858,(R Z7283 u44 44),(R u88 Z391 88)⟩,⟨Z1181,Z4918,Z1181,Z1181⟩,⟨Z2348,Z5661,Z2348,Z2348⟩,⟨Z3121,(R Z6674 u44 44),Z3121,Z3121⟩⟩,⟨⟨(R Z590 u44 44),Z4142,Z7484,(R Z590 u44 44)⟩,⟨Z1413,(R (R Z5064 u84 84) u102 102),Z1413,Z1413⟩,⟨(R u49 Z2543 49),Z5879,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3259 127),Z6806,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3517,(R Z6977 u44 44),(R u65 Z34 65)⟩,⟨(R u79 Z748 79),Z4438,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5247 u84 84),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6158,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3701,Z7161,(R u65 Z239 65)⟩,⟨Z972,(R Z4742 u102 102),Z972,Z972⟩,⟨(R u34 Z2153 34),(R (R Z5400 u86 86) u106 106),(R u34 Z2153 34),(R u34 Z2153 34)⟩,⟨(R u90 Z2995 90),Z6439,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z437 65),Z3881,Z7323,(R u65 Z437 65)⟩,⟨(R Z1259 u26 26),(R (R Z4945 u86 86) u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2364,(R Z5735 u106 106),Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6704,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z612,(R Z4208 u84 84),Z7630,Z612⟩,⟨(R Z1445 u84 84),(R Z5086 u86 86),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨Z2594,Z5982,Z2594,Z2594⟩,⟨(R u127 Z3292 127),Z6853,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3574,(R Z7027 u44 44),(R u65 Z69 65)⟩,⟨(R u15 Z767 15),Z4522,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u34 Z1930 34),(R (R Z5283 u84 84) u102 102),(R u34 Z1930 34),(R u34 Z1930 34)⟩,⟨(R u127 Z2850 127),(R Z6214 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z3746,Z7184,(R Z294 u86 86)⟩,⟨Z1032,(R Z4781 u84 84),Z1032,Z1032⟩,⟨Z2236,(R Z5445 u102 102),Z2236,Z2236⟩,⟨(R u127 Z3061 127),Z6491,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z486,Z4008,(R Z7389 u44 44),Z486⟩,⟨(R u94 (R u90 Z1326 90) 94),Z4989,(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5799 u102 102) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3211,Z6736,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z656 79),(R Z4250 u84 84),Z7677,(R u79 Z656 79)⟩,⟨(R u94 Z1529 94),Z5147,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2647,Z6023,Z2647,Z2647⟩,⟨Z3351,Z6884,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z139,Z3616,Z7051,Z139⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4604 u102 102),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2009 104),(R (R Z5320 u86 86) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u104 Z2897 104),Z6263,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u79 Z341 79),Z3816,Z7230,(R u79 Z341 79)⟩,⟨Z1095,(R Z4850 u102 102),Z1095,Z1095⟩,⟨Z2319,(R Z5601 u106 106),Z2319,Z2319⟩,⟨Z3100,Z6615,Z3100,Z3100⟩⟩,⟨⟨(R u79 Z543 79),(R Z4086 u102 102),Z7432,(R u79 Z543 79)⟩,⟨Z1377,(R Z5027 u102 102),Z1377,Z1377⟩,⟨(R u113 Z2526 113),Z5837,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3237 63),Z6762,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z704,(R Z4294 u86 86),Z7794,Z704⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5190,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2701 49),Z6070,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3417,Z6911,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z6943,(R u65 Z21 65)⟩,⟨(R u15 Z732 15),Z4352,(R Z7846 u44 44),(R u15 Z732 15)⟩,⟨(R Z1791 u33 33),(R Z5219 u84 84),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2771,Z6118,Z2771,Z2771⟩⟩,⟨⟨(R u1 Z201 1),Z3666,Z7114,(R u1 Z201 1)⟩,⟨Z938,(R Z4696 u112 112),Z938,Z938⟩,⟨Z2121,(R (R Z5369 u86 86) u112 112),Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z6340,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3862,Z7287,(R u88 Z396 88)⟩,⟨(R u88 Z1228 88),(R Z4926 u84 84),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2352,(R Z5702 u112 112),Z2352,Z2352⟩,⟨(R u63 Z3127 63),(R Z6680 u44 44),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z599,Z4168,Z7574,Z599⟩,⟨(R Z1418 u26 26),(R Z5071 u84 84),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 (R u34 Z2547 34) 49),Z5954,(R u49 (R u34 Z2547 34) 49),(R u49 (R u34 Z2547 34) 49)⟩,⟨Z3264,Z6817,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3528,Z6981,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u79 Z752 79),(R Z4454 u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1893 u33 33),(R Z5255 u84 84),(R Z1893 u33 33),(R Z1893 u33 33)⟩,⟨(R u63 Z2814 63),Z6163,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z255,Z3716,(R Z7165 u44 44),Z255⟩,⟨Z979,(R Z4751 u84 84),Z979,Z979⟩,⟨Z2189,(R (R Z5408 u86 86) u112 112),Z2189,Z2189⟩,⟨(R Z3012 u106 106),Z6459,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3906 u84 84),Z7334,(R u65 Z447 65)⟩,⟨(R u90 Z1265 90),(R Z4950 u86 86),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2368,Z5744,Z2368,Z2368⟩,⟨Z3177,Z6710,Z3177,Z3177⟩⟩,⟨⟨Z616,(R (R Z4220 u84 84) u102 102),(R Z7655 u44 44),Z616⟩,⟨(R Z1470 u30 30),Z5101,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2609 49),Z5998,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3299 127),Z6861,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3582,Z7031,(R u1 Z100 1)⟩,⟨(R u79 Z787 79),Z4532,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1934,(R (R Z5295 u84 84) u106 106),Z1934,Z1934⟩,⟨(R Z2880 u40 40),Z6222,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z3760,Z7190,(R (R Z298 u86 86) u102 102)⟩,⟨Z1046,(R Z4788 u86 86),Z1046,Z1046⟩,⟨Z2241,(R Z5457 u106 106),Z2241,Z2241⟩,⟨Z3071,(R Z6582 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u90 Z497 90),(R Z4036 u112 112),Z7394,(R u90 Z497 90)⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z4998 u112 112),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5803 u102 102) u112 112),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u94 Z3216 94),Z6744,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4262 u86 86),(R Z7681 u44 44),(R u79 Z660 79)⟩,⟨(R u94 Z1536 94),(R (R Z5161 u102 102) u112 112),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u36 Z2666 36),Z6031,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3372,Z6893,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u36 Z157 36),Z3620,Z7062,(R u36 Z157 36)⟩,⟨(R Z885 u26 26),(R Z4620 u102 102),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u104 Z2066 104),(R Z5341 u86 86),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6278,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨Z349,Z3827,Z7235,Z349⟩,⟨Z1129,Z4858,Z1129,Z1129⟩,⟨Z2329,Z5607,Z2329,Z2329⟩,⟨Z3108,Z6623,Z3108,Z3108⟩⟩,⟨⟨(R u79 Z551 79),(R Z4106 u112 112),Z7459,(R u79 Z551 79)⟩,⟨Z1390,(R Z5039 u106 106),Z1390,Z1390⟩,⟨(R u113 Z2530 113),(R (R Z5847 u106 106) u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3244 63),Z6770,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z708,(R Z4301 u86 86),(R Z7809 u44 44),Z708⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5196 u84 84) u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R u49 Z2718 49),(R Z6082 u44 44),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3433,Z6915,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3496,Z6962,(R u65 Z25 65)⟩,⟨(R u15 Z738 15),Z4360,Z7850,(R u15 Z738 15)⟩,⟨(R Z1813 u100 100),(R Z5236 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2777,Z6138,Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),Z3675,Z7141,(R u65 Z221 65)⟩,⟨Z960,(R Z4712 u112 112),Z960,Z960⟩,⟨(R Z2134 u106 106),(R (R (R Z5383 u86 86) u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2966,Z6402,Z2966,Z2966⟩⟩,⟨⟨Z406,Z3868,Z7291,Z406⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4934 u84 84),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2356,(R (R Z5718 u102 102) u106 106),Z2356,Z2356⟩,⟨(R u63 Z3139 63),(R Z6687 u44 44),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z604,Z4188,Z7604,Z604⟩,⟨(R u90 Z1424 90),(R Z5077 u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 (R u34 Z2551 34) 49),Z5962,(R u49 (R u34 Z2551 34) 49),(R u49 (R u34 Z2551 34) 49)⟩,⟨(R u63 Z3268 63),(R Z6824 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3540,(R Z7011 u44 44),(R u1 Z43 1)⟩,⟨(R u15 Z759 15),Z4462,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1911,(R (R Z5261 u84 84) u106 106),Z1911,Z1911⟩,⟨(R u63 Z2824 63),Z6174,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z263,Z3722,Z7169,Z263⟩,⟨Z986,(R Z4761 u106 106),Z986,Z986⟩,⟨Z2217,(R (R Z5414 u86 86) u112 112),Z2217,Z2217⟩,⟨(R u63 Z3036 63),(R Z6475 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z459,(R Z3984 u84 84),Z7340,Z459⟩,⟨(R u90 Z1318 90),(R Z4959 u106 106),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),Z5750,(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R Z3199 u30 30),Z6716,(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4232 u84 84),Z7659,(R u15 Z622 15)⟩,⟨(R u94 Z1480 94),(R Z5129 u102 102),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2623 113),(R Z6010 u44 44),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3320,(R Z6875 u44 44),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3589,Z7035,(R u65 Z116 65)⟩,⟨(R Z810 u112 112),Z4542,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1944,(R (R Z5308 u84 84) u112 112),Z1944,Z1944⟩,⟨(R (R Z2884 u24 24) u40 40),Z6227,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u15 Z309 15),Z3764,(R Z7197 u44 44),(R u15 Z309 15)⟩,⟨(R Z1070 u86 86),(R Z4796 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z5478 u102 102),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3086,Z6590,Z3086,Z3086⟩⟩,⟨⟨Z512,(R Z4056 u84 84),Z7420,Z512⟩,⟨Z1341,(R Z5005 u106 106),Z1341,Z1341⟩,⟨(R u49 Z2509 49),(R (R Z5811 u102 102) u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3220,Z6748,Z3220,Z3220⟩⟩,⟨⟨Z682,(R (R Z4277 u86 86) u102 102),Z7685,Z682⟩,⟨(R u94 (R u90 Z1545 90) 94),(R Z5168 u112 112),(R u94 (R u90 Z1545 90) 94),(R u94 (R u90 Z1545 90) 94)⟩,⟨Z2684,Z6039,Z2684,Z2684⟩,⟨Z3380,Z6898,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3637,Z7070,(R u36 Z161 36)⟩,⟨(R Z889 u26 26),(R Z4634 u112 112),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5349 u86 86),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2912,Z6286,Z2912,Z2912⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3831,Z7262,(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1151 u24 24),(R Z4899 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2339,(R Z5624 u102 102),Z2339,Z2339⟩,⟨Z3113,(R Z6654 u44 44),Z3113,Z3113⟩⟩,⟨⟨Z562,(R Z4122 u84 84),Z7465,Z562⟩,⟨Z1399,(R Z5053 u112 112),Z1399,Z1399⟩,⟨(R u113 Z2534 113),(R Z5851 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3250 127),Z6777,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z712,(R Z4310 u86 86),Z7815,Z712⟩,⟨(R u94 (R u88 Z1643 88) 94),(R (R (R Z5201 u84 84) u86 86) u106 106),(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u113 Z2732 113),Z6090,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3439,Z6920,Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3510,Z6970,(R u65 Z29 65)⟩,⟨(R u79 Z743 79),Z4422,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 (R u34 Z1821 34) 36),(R (R Z5243 u84 84) u112 112),(R u36 (R u34 Z1821 34) 36),(R u36 (R u34 Z1821 34) 36)⟩,⟨Z2790,(R Z6150 u44 44),Z2790,Z2790⟩⟩,⟨⟨(R u65 Z232 65),Z3684,Z7151,(R u65 Z232 65)⟩,⟨(R Z965 u84 84),Z4724,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2143,(R (R Z5389 u86 86) u102 102),Z2143,Z2143⟩,⟨(R Z2989 u26 26),(R Z6430 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u1 Z423 1),Z3876,(R Z7302 u44 44),(R u1 Z423 1)⟩,⟨Z1247,(R Z4939 u86 86),Z1247,Z1247⟩,⟨Z2360,(R Z5724 u102 102),Z2360,Z2360⟩,⟨(R u127 Z3153 127),Z6694,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z608,(R Z4194 u84 84),(R Z7624 u44 44),Z608⟩,⟨(R u90 Z1432 90),(R Z5082 u86 86),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u113 Z2572 113),Z5970,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3272 63),Z6828,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3559,Z7015,(R u65 Z63 65)⟩,⟨(R u15 Z763 15),(R Z4480 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),(R Z5267 u84 84),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),Z6199,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z270,Z3739,Z7173,Z270⟩,⟨(R Z996 u24 24),(R Z4773 u84 84),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨Z2224,Z5432,Z2224,Z2224⟩,⟨(R u127 Z3050 127),Z6482,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3998,Z7367,(R Z482 u26 26)⟩,⟨(R u90 Z1322 90),(R Z4982 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5792 u102 102) u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R Z3203 u30 30),(R Z6726 u44 44),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4241 u84 84),Z7665,(R u79 Z645 79)⟩,⟨Z1490,Z5143,Z1490,Z1490⟩,⟨(R u113 Z2634 113),Z6016,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3325,Z6879,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3596,Z7047,(R u65 Z127 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4552,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z2002 u40 40),(R Z5312 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u88 Z2889 88),Z6242,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u79 Z331 79),Z3774,Z7215,(R u79 Z331 79)⟩,⟨Z1075,(R Z4831 u106 106),Z1075,Z1075⟩,⟨Z2295,Z5587,Z2295,Z2295⟩,⟨(R Z3095 u44 44),Z6599,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),Z4064,Z7428,(R u15 Z519 15)⟩,⟨Z1364,Z5011,Z1364,Z1364⟩,⟨(R u49 Z2515 49),(R Z5815 u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3224,Z6756,Z3224,Z3224⟩⟩,⟨⟨(R Z696 u30 30),(R (R Z4286 u86 86) u106 106),(R Z7789 u44 44),(R Z696 u30 30)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5183 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2697 u84 84) u100 100),Z6054,(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3395,Z6902,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3644,Z7080,(R Z189 u100 100)⟩,⟨Z923,(R Z4656 u106 106),Z923,Z923⟩,⟨Z2084,(R (R Z5356 u86 86) u106 106),Z2084,Z2084⟩,⟨(R u49 Z2932 49),Z6298,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z380,Z3847,Z7270,Z380⟩,⟨(R u88 Z1158 88),Z4910,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2343,(R Z5648 u112 112),Z2343,Z2343⟩,⟨Z3117,Z6663,Z3117,Z3117⟩⟩,⟨⟨Z586,Z4130,(R Z7480 u44 44),Z586⟩,⟨Z1403,(R (R Z5057 u84 84) u86 86),Z1403,Z1403⟩,⟨(R u113 Z2538 113),(R Z5865 u112 112),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3254 127),Z6785,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u94 Z716 94),Z4322,Z7837,(R u94 Z716 94)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5205 u84 84) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2743 113),Z6096,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3455,Z6929,Z3455,Z3455⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34176 ok34176)
