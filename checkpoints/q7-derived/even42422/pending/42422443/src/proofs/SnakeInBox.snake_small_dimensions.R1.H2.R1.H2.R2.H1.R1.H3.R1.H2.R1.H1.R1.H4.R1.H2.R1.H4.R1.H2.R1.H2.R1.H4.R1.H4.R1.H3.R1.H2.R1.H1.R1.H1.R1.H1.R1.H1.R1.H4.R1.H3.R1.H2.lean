import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s36137 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391773) (lf 9002947957855609290808) (lf 57349)) (node (lf 2214830105) (lf 1008885487811264528) (lf 2214830105) (lf 2214830105)) (node (lf 129206509461643) (lf 117661166649416) (lf 129206509461643) (lf 129206509461643)) (node (lf 6912794663) (lf 15838576735) (lf 6912794663) (lf 6912794663))) (node (node (lf 1138699) (lf 3375437) (lf 9003002007648207601732) (lf 1138699)) (node (lf 130303739125901) (lf 981894675969933336) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388905489) (lf 9298167929425630068808) (lf 44535388905489) (lf 44535388905489)) (node (lf 1958119) (lf 6789068428839538032652) (lf 1958119) (lf 1958119))) (node (node (lf 114909770817677) (lf 3506545) (lf 114909770817677) (lf 114909770817677)) (node (lf 66524279119897) (lf 9298140883638609985564) (lf 66524279119897) (lf 66524279119897)) (node (lf 134705007206597) (lf 1117010363386036310) (lf 134705007206597) (lf 134705007206597)) (node (lf 113643749955258445950943288) (lf 6936777493816350752788) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10537361547) (lf 116561319460940) (lf 10537361547) (lf 10537361547)) (node (lf 1630279) (lf 622644) (lf 1630279) (lf 1630279)) (node (lf 105181121517887267174711324) (lf 1062972119552196658) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 9445872510601273245884) (lf 120957419880486) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 873778601320824964) (lf 3162411) (lf 8117450201319434911804) (lf 873778601320824964)) (node (lf 1324087979878400006) (lf 9150548910053085855760) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 59928551710733) (lf 119860592590926) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528037642313) (lf 6567707497755597504520) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1155085) (lf 3277139) (lf 8117504252211544850506) (lf 1155085)) (node (lf 20402012204) (lf 774704901304713244) (lf 20402012204) (lf 20402012204)) (node (lf 123159329751240) (lf 1008923970718318668) (lf 123159329751240) (lf 123159329751240)) (node (lf 16846332147) (lf 8560054939110678544396) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 3506557) (lf 12013723795) (lf 12013723795)) (node (lf 846779546229620890) (lf 113261241024556) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 118211661586583) (lf 14966390792) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315186360) (lf 103364025614356) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 85837127663781805736280084) (lf 79172353589264) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 113257214492724) (lf 118211393151111) (lf 118211393151111)) (node (lf 1135028616763703452) (lf 1062972120223285308) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2056415) (lf 6936804531906789441586) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13221666949) (lf 3424567) (lf 9002947960054632546364) (lf 13221666949)) (node (lf 1908921) (lf 85769423388696) (lf 1908921) (lf 1908921)) (node (lf 43435743043599) (lf 123159932829786) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 9002839845076273135624) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 3178845) (lf 120960372670546) (lf 95118293049477)) (node (lf 31339638579221) (lf 113260167282716) (lf 31339638579221) (lf 31339638579221)) (node (lf 133605092925651) (lf 8265096221399022469198) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582258228) (lf 103363488743436) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 117108525670533) (lf 1597464) (lf 117108525670533) (lf 117108525670533)) (node (lf 103916399599773) (lf 927836086473424940) (lf 103916399599773) (lf 103916399599773)) (node (lf 138003542139083) (lf 1044912086343999500) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 8117477200926966628372) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386137229) (lf 9150359758868735950864) (lf 103914386137229) (lf 103914386137229)) (node (lf 57729259970569) (lf 123157516910646) (lf 57729259970569) (lf 57729259970569)) (node (lf 12987084341976450596896) (lf 1099000917779185732) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3162371) (lf 127555295051826) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7305658333200028598407) (lf 3293509) (lf 8117477227315245695044) (lf 7305658333200028598407)) (node (lf 1053944578930204810) (lf 138546787024920) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 8781650092566125297806) (lf 1117002666804346952) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 110016382146554406048989228) (lf 8560181037701221892104) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13892706443) (lf 3342691) (lf 13892706443) (lf 13892706443)) (node (lf 93696104730989123407757334) (lf 963856087936237596) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 64327672045651) (lf 8043744303011894837332) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986896951) (lf 114358605185036) (lf 7986896951) (lf 7986896951))) (node (node (lf 963870385950048390) (lf 13422362659) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630403) (lf 954857686519414828) (lf 1630403) (lf 1630403)) (node (lf 51133398294557) (lf 945847187588923430) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067049149) (lf 8707854076080038838292) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 778267) (lf 113259361976336) (lf 778267) (lf 778267)) (node (lf 8560226109437932765320) (lf 12482871354) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 942115) (lf 1062972121162809418) (lf 942115) (lf 942115)) (node (lf 3178765) (lf 107764488110136) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 155659) (lf 3522845) (lf 127555697705016) (lf 155659)) (node (lf 6509830169) (lf 7896134284241535614992) (lf 6509830169) (lf 6509830169)) (node (lf 1053955576127045770) (lf 136352864600136) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15638257831) (lf 16376389748) (lf 15638257831) (lf 15638257831))) (node (node (lf 5033385995) (lf 3408207) (lf 8117477228414757322822) (lf 5033385995)) (node (lf 1062952877763674252) (lf 116553870311448) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 62128917192777) (lf 963883575726948428) (lf 62128917192777) (lf 62128917192777)) (node (lf 7584194641) (lf 7674512144379207122956) (lf 7584194641) (lf 7584194641))) (node (node (lf 936828446616682632) (lf 3252619) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1531963) (lf 1116978477548830748) (lf 1531963) (lf 1531963)) (node (lf 1098999269653364932) (lf 9150593986731289870426) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13872528070710125199416) (lf 6936804515414115024916) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14698111123) (lf 116555749425187) (lf 14698111123) (lf 14698111123)) (node (lf 98531217821735768226848834) (lf 14630469684) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 123709890977949) (lf 12348809272) (lf 123709890977949) (lf 123709890977949)) (node (lf 1007727) (lf 101166478721066) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 7674737350748855124028) (lf 4630585349)) (node (lf 1368199) (lf 9298140877041540218896) (lf 1368199) (lf 1368199)) (node (lf 59929625501773) (lf 138552290541646) (lf 59929625501773) (lf 59929625501773)) (node (lf 16712016103) (lf 81372987424776) (lf 16712016103) (lf 16712016103))) (node (node (lf 42334217707533) (lf 3359063) (lf 120959835799626) (lf 42334217707533)) (node (lf 32439284441139) (lf 7822194192156302082076) (lf 32439284441139) (lf 32439284441139)) (node (lf 1008921229322158224) (lf 1008926169741606988) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16577880243) (lf 7231952416195958210572) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 3408255) (lf 14161436819) (lf 14161436819)) (node (lf 1126002723126591642) (lf 123156845821996) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1108007568553951382) (lf 1062972116733624328) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8389615707) (lf 9002857866071852417044) (lf 8389615707) (lf 8389615707))) (node (node (lf 86322065875085) (lf 7822122127965194256400) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 1135023662652096564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 778331) (lf 1004413780731969604) (lf 778331) (lf 778331)) (node (lf 1153058960071049438) (lf 9002839868166017318962) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 4764803079) (lf 3359035) (lf 127555966140476) (lf 4764803079)) (node (lf 1400875) (lf 900814488306286616) (lf 1400875) (lf 1400875)) (node (lf 114912858300615) (lf 15033303136) (lf 114912858300615) (lf 114912858300615)) (node (lf 16846250155) (lf 103363220307976) (lf 16846250155) (lf 16846250155))) (node (node (lf 774704907479523466) (lf 3318163) (lf 9003002015344788996178) (lf 774704907479523466)) (node (lf 64324987412501) (lf 123155772080156) (lf 64324987412501) (lf 64324987412501)) (node (lf 133604958691475) (lf 963883577471844430) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028083) (lf 7453367388276404027404) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116558232961156) (lf 11543085091) (lf 116558232961156) (lf 116558232961156)) (node (lf 103916332482716) (lf 1008900880974053420) (lf 103916332482716) (lf 103916332482716)) (node (lf 9224371956933029675210) (lf 882786897200971796) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366077) (lf 8117504222524730900500) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6936696433977169445004) (lf 927820693310439440) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 114912455614661) (lf 900819986133090358) (lf 114912455614661) (lf 114912455614661)) (node (lf 1153045214564942032) (lf 14966898758) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3227907) (lf 7453331383668640809016) (lf 3227907) (lf 3227907)))) (node (node (node (lf 40133852274697) (lf 3227975) (lf 8560226106682844512324) (lf 40133852274697)) (node (lf 7315234859) (lf 13422362648) (lf 7315234859) (lf 7315234859)) (node (lf 44535523156041) (lf 8265069196502723313736) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127639725) (lf 8707773004689676255240) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1187857) (lf 3260777) (lf 1187857) (lf 1187857)) (node (lf 135802102669463) (lf 1116978477548535836) (lf 135802102669463) (lf 135802102669463)) (node (lf 64327135158293) (lf 9150566961834990714964) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130791) (lf 115458116829196) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 622659) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 46734412161093) (lf 9298122878036193493036) (lf 46734412161093) (lf 46734412161093)) (node (lf 53332555767885) (lf 882798991828877354) (lf 53332555767885) (lf 53332555767885)) (node (lf 141304224653533) (lf 9003074038853966594068) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1319067) (lf 123154966773776) (lf 1319067) (lf 1319067)) (node (lf 1663051) (lf 123157785346106) (lf 1663051) (lf 1663051)) (node (lf 1990891) (lf 14966980688) (lf 1990891) (lf 1990891)) (node (lf 3326221) (lf 9002893914660080746552) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1204357) (lf 3490079) (lf 9003002001051137835064) (lf 1204357)) (node (lf 15100813457) (lf 9298086833846011674640) (lf 15100813457) (lf 15100813457)) (node (lf 51132727140427) (lf 14362001484) (lf 51132727140427) (lf 51132727140427)) (node (lf 16577781927) (lf 5460866824533992112136) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476770955) (lf 3539279) (lf 8707800060372300988486) (lf 11476770955)) (node (lf 16040386703) (lf 136347495530520) (lf 16040386703) (lf 16040386703)) (node (lf 101553901350691461298487368) (lf 1117005965339246668) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1990771) (lf 8707529812508821061644) (lf 1990771) (lf 1990771))) (node (node (lf 1812111379) (lf 3449251) (lf 1812111379) (lf 1812111379)) (node (lf 94905178124558541550665754) (lf 100067101294636) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9003002017000365523092) (lf 1135030259722092640) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303956283625) (lf 7748461254658811691028) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1286173) (lf 774698303697911824) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 16912449588) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 139103322218709) (lf 1099000916973879352) (lf 139103322218709) (lf 139103322218709)) (node (lf 909407) (lf 103365502009386) (lf 909407) (lf 909407)))) (node (node (node (lf 9463472261) (lf 3162419) (lf 7674755365147364638780) (lf 9463472261)) (node (lf 12282290311) (lf 1134986279256981520) (lf 12282290311) (lf 12282290311)) (node (lf 51132458639373) (lf 14227996756) (lf 51132458639373) (lf 51132458639373)) (node (lf 1925227) (lf 6936741458422261956616) (lf 1925227) (lf 1925227))) (node (node (lf 81000834017453136196747268) (lf 3490135) (lf 115462680232016) (lf 81000834017453136196747268)) (node (lf 133603213631667) (lf 85767007666204) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834460741651) (lf 123152819290188) (lf 47834460741651) (lf 47834460741651)) (node (lf 9224480056519836713138) (lf 101164465455116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (node (lf 68723570860085) (lf 900814488574951468) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398278219) (lf 882782499154460684) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 7748515297854340235284) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572230797) (lf 9150287701274697891856) (lf 121506572230797) (lf 121506572230797)) (node (lf 44535120453701) (lf 1135030259721961524) (lf 44535120453701) (lf 44535120453701)) (node (lf 1827035) (lf 1004418178778546244) (lf 1827035) (lf 1827035)) (node (lf 8658067553) (lf 9002857882564526833714) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10134560903) (lf 3522875) (lf 8707854098070271393852) (lf 10134560903)) (node (lf 12550774955) (lf 1135001672419213336) (lf 12550774955) (lf 12550774955)) (node (lf 114912858267791) (lf 16912449648) (lf 114912858267791) (lf 114912858267791)) (node (lf 68727060930667) (lf 7305793433487435923464) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5301739535) (lf 3473761) (lf 129757942218856) (lf 5301739535)) (node (lf 64325524299797) (lf 900805692481929244) (lf 64325524299797) (lf 64325524299797)) (node (lf 133605361344659) (lf 981897975981359182) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863572) (lf 8560172032700990390284) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 3691192343) (lf 927848737165393964) (lf 3691192343) (lf 3691192343)) (node (lf 516155) (lf 7822347323339725979692) (lf 516155) (lf 516155)) (node (lf 9224371956382669815962) (lf 9932890132) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658288700) (lf 115458653700116) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414155484147122316) (lf 819734302119346192) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 114912455614601) (lf 1008906378532192310) (lf 114912455614601) (lf 114912455614601)) (node (lf 1153045214564843680) (lf 945866978798223434) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3318163) (lf 8117414170323392626744) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205143287027277828) (lf 3424585) (lf 8117513256112264724548) (lf 9740205143287027277828)) (node (lf 4094009357) (lf 14362001432) (lf 4094009357) (lf 4094009357)) (node (lf 53331750412361) (lf 8043744296414825070664) (lf 53331750412361) (lf 53331750412361)) (node (lf 138554371817644) (lf 9002947931467330224136) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 44531361882121) (lf 3244397) (lf 44531361882121) (lf 44531361882121)) (node (lf 1107986675685277862) (lf 8265096193911231774748) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 64327135043605) (lf 9298276022413756923988) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577880247) (lf 134149814779916) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598984) (lf 14362894422) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 97926681115941660810297348) (lf 9298167914032467279916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 53332555702301) (lf 14966669354) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104664527037) (lf 9002839861568947552294) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1269911) (lf 900799095412162576) (lf 1269911) (lf 1269911)) (node (lf 58829979607051) (lf 7822320309438543102010) (lf 58829979607051) (lf 58829979607051)) (node (lf 7315726437) (lf 990907373118521426) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 7674755362948341383224) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597575) (lf 3227943) (lf 7305793462074738245692) (lf 1597575)) (node (lf 417827) (lf 9298113855443775946768) (lf 417827) (lf 417827)) (node (lf 59928551710789) (lf 16643981388) (lf 59928551710789) (lf 59928551710789)) (node (lf 66528037642343) (lf 7231754255613330292744) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 11476885643) (lf 3260753) (lf 129755660517446) (lf 11476885643)) (node (lf 15973269646) (lf 1117009263874179096) (lf 15973269646) (lf 15973269646)) (node (lf 123709085573321) (lf 1008922871206674508) (lf 123709085573321) (lf 123709085573321)) (node (lf 8255332435) (lf 6789167508031340363788) (lf 8255332435) (lf 8255332435))) (node (node (lf 10134659219) (lf 3375485) (lf 10134659219) (lf 10134659219)) (node (lf 103916399648923) (lf 7896026213243641315372) (lf 103916399648923) (lf 103916399648923)) (node (lf 47834326425623) (lf 1004410478170505224) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153058410315284712) (lf 8707691946493453205524) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 51131384569877) (lf 79169937670160) (lf 51131384569877) (lf 51131384569877)) (node (lf 127008023060679) (lf 119852807847988) (lf 127008023060679) (lf 127008023060679)) (node (lf 1135030266232520916) (lf 1004418178241675324) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2105583) (lf 8117477213021594533930) (lf 2105583) (lf 2105583)))) (node (node (node (lf 10000375941) (lf 3424565) (lf 114361826410556) (lf 10000375941)) (node (lf 12416508041) (lf 900805692213133336) (lf 12416508041) (lf 12416508041)) (node (lf 100344827939109294114897932) (lf 123159664394326) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7181262891) (lf 7305739390291907379208) (lf 7181262891) (lf 7181262891))) (node (node (lf 95118293049483) (lf 3440987) (lf 129756331606096) (lf 95118293049483)) (node (lf 133053390700723) (lf 8264961085922410414108) (lf 133053390700723) (lf 133053390700723)) (node (lf 102158438002440724053245970) (lf 138546787516492) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306044981) (lf 7231970430594467725324) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 83418980732527781374738436) (lf 9664225296) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 68723570810925) (lf 8265042159511796252716) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825607806998102042) (lf 9396019212) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846315739) (lf 8707745989688981749780) (lf 16846315739) (lf 16846315739))) (node (node (lf 121506840682645) (lf 774698305845559312) (lf 121506840682645) (lf 121506840682645)) (node (lf 44535120453641) (lf 113261912113206) (lf 44535120453641) (lf 44535120453641)) (node (lf 12987084341976450695248) (lf 1004423676336767044) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 17249050873) (lf 114361155321906) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 13355835527) (lf 3178821) (lf 108864805060676) (lf 13355835527)) (node (lf 129205167038635) (lf 5100699672) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717199) (lf 963880277192048712) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722466349) (lf 8560172030501967134728) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956871) (lf 3162467) (lf 9003074078436385194076) (lf 9731956871)) (node (lf 11363716799950966136852) (lf 8043681221830785957916) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 8929206032956583854226) (lf 9150593980134220103758) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 138555110105300) (lf 7674755338759085572108) (lf 138555110105300) (lf 138555110105300))) (node (node (lf 14429642899) (lf 548916) (lf 14429642899) (lf 14429642899)) (node (lf 581699) (lf 9150512896649229615148) (lf 581699) (lf 581699)) (node (lf 68725987057755) (lf 1062930883168428052) (lf 68725987057755) (lf 68725987057755)) (node (lf 139105067245789) (lf 127553281785876) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 270351) (lf 102264245534736) (lf 270351) (lf 270351)) (node (lf 128106595131529) (lf 8265105215404137693238) (lf 128106595131529) (lf 128106595131529)) (node (lf 876647) (lf 990902975072010314) (lf 876647) (lf 876647)) (node (lf 3211529) (lf 7305793459875714990136) (lf 3211529) (lf 3211529)))) (node (node (node (lf 9731907717) (lf 3244363) (lf 129755526299716) (lf 9731907717)) (node (lf 12684992683) (lf 16643981336) (lf 12684992683) (lf 12684992683)) (node (lf 53331750412305) (lf 981894677446475848) (lf 53331750412305) (lf 53331750412305)) (node (lf 7584211023) (lf 129751499767816) (lf 7584211023) (lf 7584211023))) (node (node (lf 114908697059469) (lf 3285391) (lf 114908697059469) (lf 114908697059469)) (node (lf 1515577) (lf 8043744272225569259548) (lf 1515577) (lf 1515577)) (node (lf 121510330785941) (lf 9298140915524447191126) (lf 121510330785941) (lf 121510330785941)) (node (lf 9150697582724241866934) (lf 91269397528596) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 6107144219) (lf 917571) (lf 6107144219) (lf 6107144219)) (node (lf 954873085387358340) (lf 100063074762804) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 68725718556701) (lf 1004410480989077554) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131196) (lf 8707709970787567370278) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826967) (lf 927820693310636048) (lf 1826967) (lf 1826967)) (node (lf 99740291233316286277107722) (lf 8265105217603160948794) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7315693637) (lf 14764728412) (lf 7315693637) (lf 7315693637)) (node (lf 3490073) (lf 114361557975096) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 90117) (lf 3440925) (lf 115461069619256) (lf 90117)) (node (lf 2214830097) (lf 79172354015248) (lf 2214830097) (lf 2214830097)) (node (lf 129207314768011) (lf 119860189937736) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040927463) (lf 15839518828) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3391821) (lf 8707908145663846449220) (lf 2885787659)) (node (lf 12684992653) (lf 1008916274136809496) (lf 12684992653) (lf 12684992653)) (node (lf 62128917192781) (lf 1117002666804641864) (lf 62128917192781) (lf 62128917192781)) (node (lf 1958095) (lf 6936642381429482881036) (lf 1958095) (lf 1958095))) (node (node (lf 114909770817673) (lf 3178869) (lf 114909770817673) (lf 114909770817673)) (node (lf 1405154423445291032) (lf 1008892085954936860) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 121510330671253) (lf 1135024762163953750) (lf 121510330671253) (lf 121510330671253)) (node (lf 13872528070710259515448) (lf 7231925398996240449556) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12550643867) (lf 119852807847971) (lf 12550643867) (lf 12550643867)) (node (lf 47834058006599) (lf 13825065012) (lf 47834058006599) (lf 47834058006599)) (node (lf 105181121531399715324264476) (lf 882806688410271800) (lf 105181121531399715324264476) (lf 105181121531399715324264476)) (node (lf 1056887) (lf 129753513033766) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1089541) (lf 3195179) (lf 8560172059089269456956) (lf 1089541)) (node (lf 1324114368157466630) (lf 9298122862643030704144) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 51132727140421) (lf 123159127523406) (lf 51132727140421) (lf 51132727140421)) (node (lf 13282160193960349040712) (lf 6789068426640514777096) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42332338626571) (lf 3293523) (lf 8707800062571324244042) (lf 42332338626571)) (node (lf 167133283975184) (lf 94568469331996) (lf 167133283975184) (lf 167133283975184)) (node (lf 1008921229322158224) (lf 117655261069388) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16443662547) (lf 8707628891700623392780) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 3539325) (lf 14161207443) (lf 14161207443)) (node (lf 1126003273486450858) (lf 116559775957036) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 135804116066455) (lf 990866691188293640) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410180968632) (lf 8117414150532183326740) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 85837127663781805736280076) (lf 1116971880478343184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127007486173319) (lf 981901273039798324) (lf 127007486173319) (lf 127007486173319)) (node (lf 1135030266232471708) (lf 1099000917242314812) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2023663) (lf 7674674294856513683506) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1613957) (lf 3506487) (lf 8117513251714218213436) (lf 1613957)) (node (lf 1908873) (lf 1116978477548142616) (lf 1908873) (lf 1908873)) (node (lf 100949364644900102929465414) (lf 14630649946) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 7231970428395444469768) (lf 16040943819) (lf 16040943819))) (node (node (lf 6346382602072256233604) (lf 3195229) (lf 127557442535506) (lf 6346382602072256233604)) (node (lf 64325255864371) (lf 116558702215196) (lf 64325255864371) (lf 64325255864371)) (node (lf 118211795902611) (lf 954876378217087054) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434528969722038816768052) (lf 8117414146134136815628) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 85771907383428) (lf 878296495806578716) (lf 85771907383428) (lf 85771907383428)) (node (lf 139100906021037) (lf 954857684640301100) (lf 139100906021037) (lf 139100906021037)) (node (lf 121510733373595) (lf 1062926485121916940) (lf 121510733373595) (lf 121510733373595)) (node (lf 9298289549712696230074) (lf 8707773011286746021908) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572181645) (lf 819734300642934800) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729796874249) (lf 12214730806) (lf 57729796874249) (lf 57729796874249)) (node (lf 141302345474257) (lf 909835982755938374) (lf 141302345474257) (lf 141302345474257)) (node (lf 3187075) (lf 134152364916786) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122313) (lf 3342661) (lf 8707773037675025088580) (lf 1122313)) (node (lf 1417261) (lf 12214255640) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 1135017065582264392) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630434348) (lf 7674755336560062316552) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 1171591) (lf 3178857) (lf 1171591) (lf 1171591)) (node (lf 101717107957927) (lf 981870486714155036) (lf 101717107957927) (lf 101717107957927)) (node (lf 51132995624981) (lf 8265105231896812109908) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986798647) (lf 8117504218126684389388) (lf 7986798647) (lf 7986798647))) (node (node (lf 31337759301653) (lf 13422362691) (lf 31337759301653) (lf 31337759301653)) (node (lf 1663171) (lf 9150539918246993887276) (lf 1663171) (lf 1663171)) (node (lf 68725718605901) (lf 11140849702) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719085) (lf 9003001981259928535060) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 188431) (lf 116557896908816) (lf 188431) (lf 188431)) (node (lf 1044945627757707400) (lf 113262180548666) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 106994141370981130044981282) (lf 1099000918181838922) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3195149) (lf 8117450199120411656248) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359007) (lf 129754720993336) (lf 77978150488493595035746308)) (node (lf 6509830161) (lf 8265069165716397735952) (lf 6509830161) (lf 6509830161)) (node (lf 1053962173196812426) (lf 138551887888456) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16040911047) (lf 1062970465587028060) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033517067) (lf 3440975) (lf 8707773038774536716358) (lf 5033517067)) (node (lf 11476983951) (lf 119852807847960) (lf 11476983951) (lf 11476983951)) (node (lf 53331750363153) (lf 981897974504865868) (lf 53331750363153) (lf 53331750363153)) (node (lf 8657969257) (lf 81373255860236) (lf 8657969257) (lf 8657969257))) (node (node (lf 936836693155233932) (lf 3375481) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33539064487979) (lf 1134992876326748188) (lf 33539064487979) (lf 33539064487979)) (node (lf 990909030104334484) (lf 9298167939321234718810) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905775554793) (lf 7231952420594004721684) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550627467) (lf 1008923977362178134) (lf 12550627467) (lf 12550627467)) (node (lf 98530627489893313900199942) (lf 15033172020) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 139103053766869) (lf 14966784056) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007711) (lf 9002839863767970807850) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 108864268189756) (lf 1409392645)) (node (lf 1892519) (lf 1008885488885170192) (lf 1892519) (lf 1892519)) (node (lf 51132727140365) (lf 117661971955796) (lf 51132727140365) (lf 51132727140365)) (node (lf 15638257865) (lf 8707529810309797806088) (lf 15638257865) (lf 15638257865))) (node (node (lf 42334217805837) (lf 3408215) (lf 127556905664586) (lf 42334217805837)) (node (lf 92487031301390908245950482) (lf 8264916049926136627228) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123159329702032) (lf 119854284357708) (lf 123159329702032) (lf 123159329702032)) (node (lf 16846315731) (lf 7305739392490930634764) (lf 16846315731) (lf 16846315731))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1548349) (lf 11543642156) (lf 1548349) (lf 1548349)) (node (lf 1108007568553853078) (lf 1099000913752653832) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8389615675) (lf 7305793440084505690132) (lf 8389615675) (lf 8389615675))) (node (node (lf 103914386186389) (lf 7895909104260166680592) (lf 103914386186389) (lf 103914386186389)) (node (lf 8486466154191170060422) (lf 1008923970718318644) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 778327) (lf 936856481008582724) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 7231970451485188653106) (lf 2105473) (lf 2105473)))) (node (node (node (lf 2617368583) (lf 3391803) (lf 129754989428796) (lf 2617368583)) (node (lf 10994736881380184383522) (lf 94563100622872) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 131405666967755) (lf 136354475212896) (lf 131405666967755) (lf 131405666967755)) (node (lf 15772246187) (lf 8117414143935113560072) (lf 15772246187) (lf 15772246187))) (node (node (lf 774704907278172292) (lf 3375457) (lf 127558113624156) (lf 774704907278172292)) (node (lf 33538930286613) (lf 10469900316) (lf 33538930286613) (lf 33538930286613)) (node (lf 133605361377491) (lf 9150548944137946316878) (lf 133605361377491) (lf 133605361377491)) (node (lf 136905641320661) (lf 7674728317161321299980) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 954848892909928580) (lf 11543273516) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 138551150198956) (lf 94565516804140) (lf 138551150198956) (lf 138551150198956)) (node (lf 8191345281055680184474) (lf 909808494965243924) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329235005) (lf 8560226080294565445652) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117288054694580748428) (lf 954842291477315600) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128106595147973) (lf 8043681236124437119030) (lf 128106595147973) (lf 128106595147973)) (node (lf 1013431976714698912) (lf 1062958370958917695) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3260675) (lf 7674692312553558081592) (lf 3260675) (lf 3260675)))) (node (node (node (lf 9740205138888510980100) (lf 3260743) (lf 8707800059272789360708) (lf 9740205138888510980100)) (node (lf 33538124898317) (lf 622616) (lf 33538124898317) (lf 33538124898317)) (node (lf 53331750412365) (lf 927851481917931592) (lf 53331750412365) (lf 53331750412365)) (node (lf 16913375466) (lf 114358336749576) (lf 16913375466) (lf 16913375466))) (node (node (lf 1140973581) (lf 3309929) (lf 1140973581) (lf 1140973581)) (node (lf 100617327796375) (lf 1134992876326453276) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045637) (lf 9150593983432754987092) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130775) (lf 120955675049996) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 1597516) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 97926681115943860034904130) (lf 8265123224305089069100) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 68725987057749) (lf 1004413778987139114) (lf 68725987057749) (lf 68725987057749)) (node (lf 141304224653501) (lf 6936804525309719674918) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1319063) (lf 9664593936) (lf 1319063) (lf 1319063)) (node (lf 50033081294923) (lf 12483166266) (lf 50033081294923) (lf 50033081294923)) (node (lf 1925315) (lf 1062963868517261392) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 7674737348549831868472) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1597573) (lf 3522847) (lf 8707908139066776682552) (lf 1597573)) (node (lf 123156108116112) (lf 7896161305839299887120) (lf 123156108116112) (lf 123156108116112)) (node (lf 59928820162635) (lf 14630469708) (lf 59928820162635) (lf 59928820162635)) (node (lf 15503777959) (lf 6272523563778688778248) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624254603) (lf 3178833) (lf 9002947965552190685254) (lf 13624254603)) (node (lf 11409866894) (lf 1008919572671741976) (lf 11409866894) (lf 11409866894)) (node (lf 101553310987325458780586000) (lf 1135020364117164108) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8255348851) (lf 6936723446222775697420) (lf 8255348851) (lf 8255348851))) (node (node (lf 3422724115) (lf 3506553) (lf 3422724115) (lf 3422724115)) (node (lf 94905178124558541550600218) (lf 7379517379178834346028) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1098999269653250196) (lf 1826879) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956283577) (lf 101165002326036) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 15944730714125) (lf 79168327057424) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 109956263641140) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709890928797) (lf 882808887433527356) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138689183988937637950) (lf 8707709972986590625834) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000343173) (lf 3227955) (lf 111063291478076) (lf 10000343173)) (node (lf 1515687) (lf 774704900767711256) (lf 1515687) (lf 1515687)) (node (lf 59928551661581) (lf 136353669906516) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315742795) (lf 97865662087176) (lf 7315742795) (lf 7315742795))) (node (node (lf 81000834017453136398098436) (lf 3539287) (lf 9002956978249003581520) (lf 81000834017453136398098436)) (node (lf 133602945163411) (lf 85769423585308) (lf 133602945163411) (lf 133602945163411)) (node (lf 50033618214931) (lf 1117015860944044108) (lf 50033618214931) (lf 50033618214931)) (node (lf 2007157) (lf 8117396131735627300876) (lf 2007157) (lf 2007157))) (node (node (lf 29138736029701) (lf 1597475) (lf 29138736029701) (lf 29138736029701)) (node (lf 33539064438813) (lf 7600959372857044434988) (lf 33539064438813) (lf 33539064438813)) (node (lf 67626206978131) (lf 909804095509356556) (lf 67626206978131) (lf 67626206978131)) (node (lf 16980599019) (lf 107762072190996) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730843) (lf 6715389541134645952528) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259987013) (lf 102266795671606) (lf 57729259987013) (lf 57729259987013)) (node (lf 1827031) (lf 13154115652) (lf 1827031) (lf 1827031)) (node (lf 8658034801) (lf 107764085456946) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208302727) (lf 3244349) (lf 9003002003250161090620) (lf 11208302727)) (node (lf 11611234443) (lf 102258474123288) (lf 11611234443) (lf 11611234443)) (node (lf 131405666967695) (lf 138555109113976) (lf 131405666967695) (lf 131405666967695)) (node (lf 59930564993069) (lf 7453367386077380771848) (lf 59930564993069) (lf 59930564993069))) (node (node (lf 5301723147) (lf 3490145) (lf 134155988795496) (lf 5301723147)) (node (lf 11363464596172608782356) (lf 7600959364060951412764) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8929206034056162730178) (lf 9150566958536455831630) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 138555110105330) (lf 8707745985290935238668) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 5838675991) (lf 954870334929666092) (lf 5838675991) (lf 5838675991)) (node (lf 516151) (lf 7896134299634698403884) (lf 516151) (lf 516151)) (node (lf 1810525) (lf 14966489108) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672121417788) (lf 8117513229723985657876) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 8117414157133615890572) (lf 8264961079325340647440) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 128106595147913) (lf 100063074943030) (lf 128106595147913) (lf 128106595147913)) (node (lf 843877) (lf 1004418179181199434) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 8560136028093227171896) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9731907719) (lf 3457353) (lf 9002956971651933814852) (lf 9731907719)) (node (lf 7315365933) (lf 14630469656) (lf 7315365933) (lf 7315365933)) (node (lf 62127843434569) (lf 8265105225299742343240) (lf 62127843434569) (lf 62127843434569)) (node (lf 16913375404) (lf 115457848393736) (lf 16913375404) (lf 16913375404))) (node (node (lf 5435957261) (lf 3260781) (lf 5435957261) (lf 5435957261)) (node (lf 1107986675685277846) (lf 954848890426392604) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 12544308438262509764628) (lf 8265123247394833252438) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577781975) (lf 8707854071681992327180) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345582600) (lf 14631329882) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 97926681115943859833552900) (lf 837769590141796404) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 68725987057693) (lf 1062972119015325738) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104664395965) (lf 7231970444888118886438) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1269903) (lf 8043681215233716191248) (lf 1269903) (lf 1269903)) (node (lf 99740291233317385855918146) (lf 927843783054819386) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7852597349) (lf 1044950569250971730) (lf 7852597349) (lf 7852597349)) (node (lf 3375385) (lf 111063023042616) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204363) (lf 3260711) (lf 7453367414664683094076) (lf 1204363)) (node (lf 1417349) (lf 8043744265628499492880) (lf 1417349) (lf 1417349)) (node (lf 42336231399437) (lf 16912449612) (lf 42336231399437) (lf 42336231399437)) (node (lf 66527500755017) (lf 7674476113383164837896) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13624369291) (lf 3162451) (lf 134153707094086) (lf 13624369291)) (node (lf 130853293572238) (lf 1008923970718318616) (lf 130853293572238) (lf 130853293572238)) (node (lf 114912858284177) (lf 1117009263874179148) (lf 114912858284177) (lf 114912858284177)) (node (lf 8255332403) (lf 6936741460621285212172) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403094675) (lf 3391869) (lf 10403094675) (lf 10403094675)) (node (lf 103916399583387) (lf 102266124582956) (lf 103916399583387) (lf 103916399583387)) (node (lf 12618104422856248672278) (lf 891787499385962504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9445854497302812360888) (lf 9002839851673342902292) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 51131384569869) (lf 927820693310210064) (lf 51131384569869) (lf 51131384569869)) (node (lf 118210990497927) (lf 123151745384500) (lf 118210990497927) (lf 118210990497927)) (node (lf 1008927827197329564) (lf 12617244732) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2105567) (lf 114360618450986) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1155205) (lf 3506485) (lf 8117504244514963456060) (lf 1155205)) (node (lf 15637880999) (lf 85767007469592) (lf 15637880999) (lf 15637880999)) (node (lf 1695823) (lf 14362214486) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 7674674271766769500168) (lf 16040960235) (lf 16040960235))) (node (node (lf 86321394720901) (lf 3473755) (lf 134154378182736) (lf 86321394720901)) (node (lf 133053122240658) (lf 102265050841116) (lf 133053122240658) (lf 133053122240658)) (node (lf 102158438020455122562727954) (lf 1135043453861691468) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 7305757406889440149516) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840614172431630340) (lf 13087408144) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 68723570810909) (lf 900814490990870572) (lf 68723570810909) (lf 68723570810909)) (node (lf 121510733439179) (lf 14966423564) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 9002893894868871446548) (lf 16846315707) (lf 16846315707))) (node (node (lf 103914654638221) (lf 7600833256674315042832) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259986953) (lf 116560447045686) (lf 57729259986953) (lf 57729259986953)) (node (lf 12986944728738600452128) (lf 1044942872669577284) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 17249050849) (lf 8560226096787239862322) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 11208417415) (lf 3195205) (lf 8560181070686570725444) (lf 11208417415)) (node (lf 129204227498123) (lf 116553870114840) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405532684431) (lf 981894675969966152) (lf 131405532684431) (lf 131405532684431)) (node (lf 68726792233005) (lf 8707745983091911983112) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1187983) (lf 3195235) (lf 9003074085033454960744) (lf 1187983)) (node (lf 1499191) (lf 8265042150715703230492) (lf 1499191) (lf 1499191)) (node (lf 8929206034056095482002) (lf 9298167932724164952142) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 111060070252556) (lf 2023543) (lf 2023543))) (node (node (lf 12282159239) (lf 1597492) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 9298086849239174463532) (lf 614467) (lf 614467)) (node (lf 53332555816989) (lf 1062972117538930708) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245757) (lf 129752305074196) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 778273) (lf 837748700628860944) (lf 778273) (lf 778273)) (node (lf 128107132035209) (lf 1008906379606097974) (lf 128107132035209) (lf 128107132035209)) (node (lf 942183) (lf 1004423676739420234) (lf 942183) (lf 942183)) (node (lf 3260681) (lf 7453367412465659838520) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13490004101) (lf 3260747) (lf 134153572876356) (lf 13490004101)) (node (lf 11611234445) (lf 16912449560) (lf 11611234445) (lf 11611234445)) (node (lf 62127843434513) (lf 9150566955237920948296) (lf 62127843434513) (lf 62127843434513)) (node (lf 16040943823) (lf 134149546344456) (lf 16040943823) (lf 16040943823))) (node (node (lf 114908697059465) (lf 3441009) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339772813337) (lf 8265105201110486532124) (lf 31339772813337) (lf 31339772813337)) (node (lf 134704470319301) (lf 1008923971792142422) (lf 134704470319301) (lf 134704470319301)) (node (lf 2039929) (lf 8707610881700160389140) (lf 2039929) (lf 2039929))) (node (node (lf 6107389979) (lf 1597552) (lf 6107389979) (lf 6107389979)) (node (lf 109964384813188) (lf 12482723892) (lf 109964384813188) (lf 109964384813188)) (node (lf 68725718491165) (lf 1004418177570586674) (lf 68725718491165) (lf 68725718491165)) (node (lf 9445872513900345000124) (lf 107763280150566) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1826959) (lf 954842291477512208) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 13422395464) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852564549) (lf 14967079004) (lf 7852564549) (lf 7852564549)) (node (lf 3522841) (lf 8117504242315940200504) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 155653) (lf 3473693) (lf 8117513249515194957880) (lf 155653)) (node (lf 6509830173) (lf 1134986279256686608) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 123158724870216) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16577798375) (lf 16375513151) (lf 16577798375) (lf 16577798375))) (node (node (lf 5033271307) (lf 3457357) (lf 9003056050843736145988) (lf 5033271307)) (node (lf 15906349229) (lf 109958679560216) (lf 15906349229) (lf 15906349229)) (node (lf 53331750395921) (lf 1135017065582559304) (lf 53331750395921) (lf 53331750395921)) (node (lf 62129722695761) (lf 7231790286609372577804) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 720655664502898824) (lf 3277173) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16711622839) (lf 9150593952646429409308) (lf 16711622839) (lf 16711622839)) (node (lf 134705007206549) (lf 9298276023513268551766) (lf 134705007206549) (lf 134705007206549)) (node (lf 13872496543863466164280) (lf 97866467393556) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14698127515) (lf 1008919579315667022) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 14227767348) (lf 56630687948871) (lf 56630687948871)) (node (lf 123709890978005) (lf 1004410481391730744) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056863) (lf 6936804527508742930474) (lf 1056863) (lf 1056863)))) (node (node (node (lf 872488965) (lf 3309867) (lf 8707746011679214305340) (lf 872488965)) (node (lf 10847144912192639614982) (lf 8265123208911926280208) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59928820162629) (lf 13825343566) (lf 59928820162629) (lf 59928820162629)) (node (lf 13282196222757368004680) (lf 6936642379230459625480) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 24740957921293) (lf 3342675) (lf 115462277578826) (lf 24740957921293)) (node (lf 20402012176) (lf 7379472334386467536924) (lf 20402012176) (lf 20402012176)) (node (lf 114912791167120) (lf 1117010363385823308) (lf 114912791167120) (lf 114912791167120)) (node (lf 16443662515) (lf 97865930522636) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 3359103) (lf 12013756563) (lf 12013756563)) (node (lf 1126003273486450842) (lf 117659287601196) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1108007568553951430) (lf 1044909887320743944) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2056315) (lf 8560136008302017871892) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663780156267462668) (lf 702640710196887568) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489772093634) (lf 1008922871206674484) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1826911) (lf 891820484734795844) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 101167015591986) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3522871) (lf 8707809062073997606972) (lf 1105927)) (node (lf 15637880969) (lf 94561490010136) (lf 15637880969) (lf 15637880969)) (node (lf 100949364644900102929465358) (lf 136354072559706) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 7305757404690416893960) (lf 16040943787) (lf 16040943787))) (node (node (lf 702640716170477700) (lf 3244381) (lf 129756465823826) (lf 702640716170477700)) (node (lf 33538661834773) (lf 117658213859356) (lf 33538661834773) (lf 33538661834773)) (node (lf 133605361361107) (lf 8043744299713359953998) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676543674628493180980) (lf 8560136003903971360780) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 954848892909928580) (lf 13087506460) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 139100906021021) (lf 963864884029259820) (lf 139100906021021) (lf 139100906021021)) (node (lf 138003407855819) (lf 1062972117002059788) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 7748569341049868779540) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730837) (lf 837748699420852240) (lf 121508719730837) (lf 121508719730837)) (node (lf 12101532530700077023240) (lf 136351656640566) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 123709890896033) (lf 1004413780866187334) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195139) (lf 7231970454783723536440) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13745036271623) (lf 3162439) (lf 114362363281476) (lf 13745036271623)) (node (lf 4094009387) (lf 100063074762776) (lf 4094009387) (lf 4094009387)) (node (lf 8781650092016033906830) (lf 7896134315027861192776) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016824868412175078228012) (lf 111059801817096) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 13892706439) (lf 3211625) (lf 13892706439) (lf 13892706439)) (node (lf 135802102669491) (lf 1008892084881031196) (lf 135802102669491) (lf 135802102669491)) (node (lf 64327135158341) (lf 963886876006727764) (lf 64327135158341) (lf 64327135158341)) (node (lf 7986667575) (lf 8560226075896518934540) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619751945) (lf 13423370312) (lf 18143619751945) (lf 18143619751945)) (node (lf 1728707) (lf 9298113870836938735660) (lf 1728707) (lf 1728707)) (node (lf 51133398229021) (lf 14966636582) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224719069) (lf 8707908119275567382548) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778263) (lf 117657408552976) (lf 778263) (lf 778263)) (node (lf 1044949476249747592) (lf 116560715481146) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1925351) (lf 945870277333106768) (lf 1925351) (lf 1925351)) (node (lf 3260685) (lf 8560172056890246201400) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 1106053) (lf 3408159) (lf 134152767569976) (lf 1106053)) (node (lf 10805813393) (lf 927820695592353808) (lf 10805813393) (lf 10805813393)) (node (lf 8634058124478159274122) (lf 13825065036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911015) (lf 1062972122370768988) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 3457359) (lf 114362497499206) (lf 9597722763)) (node (lf 16040419495) (lf 123151745384472) (lf 16040419495) (lf 16040419495)) (node (lf 62127843385361) (lf 1008919572671742028) (lf 62127843385361) (lf 62127843385361)) (node (lf 7584161873) (lf 8117234002149041668108) (lf 7584161873) (lf 7584161873))) (node (node (lf 936836693155233928) (lf 3408249) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 94902964506261946789871642) (lf 11543150636) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1098999269653364884) (lf 1117012562409291866) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554745) (lf 7453313349478921994260) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14698111115) (lf 1008926176385433690) (lf 14698111115) (lf 14698111115)) (node (lf 98531217785703672605851654) (lf 917556) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 121510733455517) (lf 1062950674377728056) (lf 121510733455517) (lf 121510733455517)) (node (lf 974959) (lf 7231970447087142141994) (lf 974959) (lf 974959)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 8117459208518689669180) (lf 4630618117)) (node (lf 12282290311) (lf 9298167898639304491024) (lf 12282290311) (lf 12282290311)) (node (lf 59928820162573) (lf 119860995244116) (lf 59928820162573) (lf 59928820162573)) (node (lf 16712016073) (lf 6936723444023752441864) (lf 16712016073) (lf 16712016073))) (node (node (lf 81000834017446539126980612) (lf 3424599) (lf 129755928952906) (lf 81000834017446539126980612)) (node (lf 92487031319405306755432466) (lf 10469408796) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1728595) (lf 1117012562409111628) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 7453313345080875483148) (lf 16846315699) (lf 16846315699))) (node (node (lf 1220629) (lf 3473791) (lf 1220629) (lf 1220629)) (node (lf 33539064504365) (lf 136350985551916) (lf 33539064504365) (lf 33539064504365)) (node (lf 9076798001593970114710) (lf 1004384090159480844) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8255266907) (lf 7453367392674450538516) (lf 8255266907) (lf 8255266907))) (node (node (lf 121506572230805) (lf 8264843985735028801552) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466157489704943750) (lf 1008926169741606964) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 778319) (lf 1004417079266902084) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 7674692309255023198258) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4765048839) (lf 3440955) (lf 134153036005436) (lf 4765048839)) (node (lf 10994736873683535806474) (lf 927836086473162776) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 114912858300559) (lf 138553498501216) (lf 114912858300559) (lf 114912858300559)) (node (lf 9224444023324234301610) (lf 8560136001704948105224) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 774704907479523460) (lf 3408225) (lf 129757136912476) (lf 774704907479523460)) (node (lf 64325524332597) (lf 136349911810076) (lf 64325524332597) (lf 64325524332597)) (node (lf 120410953375891) (lf 9298122896727891165262) (lf 120410953375891) (lf 120410953375891)) (node (lf 139104664576213) (lf 107761535320076) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 116558702747780) (lf 13087637548) (lf 116558702747780) (lf 116558702747780)) (node (lf 138551150198940) (lf 1116987273641558060) (lf 138551150198940) (lf 138551150198940)) (node (lf 9224371956933029675162) (lf 1004413777510744084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68726792364093) (lf 8707800032884510294036) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939732) (lf 79172353818640) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 110514274869385) (lf 900819988549009462) (lf 110514274869385) (lf 110514274869385)) (node (lf 1153045214564941984) (lf 1062958370959122502) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3285391) (lf 7748479288848530505784) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740205143286557491204) (lf 3293511) (lf 9002947964452679057476) (lf 9740205143286557491204)) (node (lf 59927477723179) (lf 13825064984) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434573) (lf 7896161336625625464904) (lf 62127843434573) (lf 62127843434573)) (node (lf 138554371817644) (lf 8560226073697495678984) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 1140973577) (lf 3342697) (lf 1140973577) (lf 1140973577)) (node (lf 135801968418983) (lf 7896134290838605381660) (lf 135801968418983) (lf 135801968418983)) (node (lf 51132995510293) (lf 9298167936022699835476) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130743) (lf 127552744914956) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 13826023502) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 97926090784102505085681668) (lf 9298140892434703007788) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332555767837) (lf 945849386612178986) (lf 53332555767837) (lf 53332555767837)) (node (lf 141304224522429) (lf 7674674288259443916838) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1319055) (lf 136349106503696) (lf 1319055) (lf 1319055)) (node (lf 50032947060747) (lf 136351925076026) (lf 50032947060747) (lf 50032947060747)) (node (lf 1990851) (lf 14093639762) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 108863999754296) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 9003056044246666379320) (lf 1138823)) (node (lf 319523) (lf 8043735258429244735504) (lf 319523) (lf 319523)) (node (lf 44535388921869) (lf 15033172044) (lf 44535388921869) (lf 44535388921869)) (node (lf 9076870068535266164902) (lf 6789032397843495747592) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476787339) (lf 3211601) (lf 120959567364166) (lf 11476787339)) (node (lf 15973302438) (lf 113257214492696) (lf 15973302438) (lf 15973302438)) (node (lf 101553901350691461298487312) (lf 963886874261880908) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7852679251) (lf 91268860657676) (lf 7852679251) (lf 7852679251))) (node (node (lf 5570207763) (lf 3187075) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124557991190806554) (lf 819749695282135084) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1761367) (lf 666607518017028104) (lf 1761367) (lf 1761367)) (node (lf 136905641238713) (lf 8117396136133673811988) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 9663873040) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007486189767) (lf 954873077803057204) (lf 127007486189767) (lf 127007486189767)) (node (lf 139103322218653) (lf 909830485197799484) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105595) (lf 108863060230186) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1122437) (lf 3277107) (lf 8117477222917199183932) (lf 1122437)) (node (lf 1368201) (lf 85765396856856) (lf 1368201) (lf 1368201)) (node (lf 59929625468941) (lf 138552693194836) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742763) (lf 6936804508817045258248) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720907) (lf 3359067) (lf 120960238452816) (lf 86321394720907)) (node (lf 133603213598867) (lf 100066027552796) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438020456222141603906) (lf 1135030259721961548) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 8707691942095406694412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801155093) (lf 774698305241579536) (lf 46732801155093) (lf 46732801155093)) (node (lf 68723570860061) (lf 7822320301741961707564) (lf 68723570860061) (lf 68723570860061)) (node (lf 104576584825608357357961242) (lf 909804096918732812) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599003) (lf 8117450179329202356244) (lf 16980599003) (lf 16980599003))) (node (node (lf 88521223348365) (lf 94567664025616) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 109963377180726) (lf 40136939708425) (lf 40136939708425)) (node (lf 1827023) (lf 14966882372) (lf 1827023) (lf 1827023)) (node (lf 8658034785) (lf 108863597101106) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355786375) (lf 3350935) (lf 8707908141265799938108) (lf 13355786375)) (node (lf 15772000427) (lf 426008) (lf 15772000427) (lf 15772000427)) (node (lf 131405532717255) (lf 927851479636213832) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727060930637) (lf 7674728314962298044424) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5301723143) (lf 3514795) (lf 134156257230956) (lf 5301723143)) (node (lf 93091568025198314593337364) (lf 7822320292945868685340) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8043744303020015894674) (lf 9298140911126400680014) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136355885498580) (lf 108861046964236) (lf 136355885498580) (lf 136355885498580))) (node (node (lf 5838921751) (lf 963877534184423468) (lf 5838921751) (lf 5838921751)) (node (lf 1597507) (lf 8265069181109560524844) (lf 1597507) (lf 1597507)) (node (lf 53332555817045) (lf 990873288258060308) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792886373586534460) (lf 9002956945263654748180) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270363) (lf 819734304535265296) (lf 270363) (lf 270363)) (node (lf 128107132035269) (lf 1116992771199696950) (lf 128107132035269) (lf 128107132035269)) (node (lf 876645) (lf 13556768842) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 8707709980683172020280) (lf 3350935) (lf 3350935)))) (node (node (node (lf 110510650499207) (lf 3162443) (lf 120959433146436) (lf 110510650499207)) (node (lf 7315234829) (lf 15033171992) (lf 7315234829) (lf 7315234829)) (node (lf 44535523123217) (lf 963880278936961096) (lf 44535523123217) (lf 44535523123217)) (node (lf 1957999) (lf 120955406614536) (lf 1957999) (lf 1957999))) (node (node (lf 5435957257) (lf 3309933) (lf 5435957257) (lf 5435957257)) (node (lf 1107986675685179542) (lf 9150539909450900865052) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 121510330785989) (lf 981902374027870294) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577781943) (lf 8707908114877520871436) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (node (lf 117111478853765) (lf 12214255668) (lf 117111478853765) (lf 117111478853765)) (node (lf 68725718556749) (lf 828760194346844210) (lf 68725718556749) (lf 68725718556749)) (node (lf 139104127525053) (lf 103365233573926) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826971) (lf 8265042144118633463824) (lf 1826971) (lf 1826971)) (node (lf 99739700883462732043010058) (lf 102262098198586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7047258181) (lf 1062964968028889170) (lf 7047258181) (lf 7047258181)) (node (lf 3408153) (lf 8117477220718175928376) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597579) (lf 3309863) (lf 7674728343549600366652) (lf 1597579)) (node (lf 1409156) (lf 8265105194513416765456) (lf 1409156) (lf 1409156)) (node (lf 59929625469003) (lf 116562057658446) (lf 59929625469003) (lf 59929625469003)) (node (lf 66528037642341) (lf 76974940848136) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624500363) (lf 3195219) (lf 8707908146763358076998) (lf 13624500363)) (node (lf 7583670289) (lf 123152819290136) (lf 7583670289) (lf 7583670289)) (node (lf 123709085573265) (lf 1135023662652096588) (lf 123709085573265) (lf 123709085573265)) (node (lf 7718199347) (lf 7305676342096147333132) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 3416479) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393259) (lf 109962706092076) (lf 138001394393259) (lf 138001394393259)) (node (lf 12618104422856248573974) (lf 945830694914506760) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1153058410315284664) (lf 7231970434992514236436) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85835946946058649289785356) (lf 954842291477086224) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127007083520135) (lf 138546787221556) (lf 127007083520135) (lf 127007083520135)) (node (lf 9298167940976811344028) (lf 14966816828) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056439) (lf 8707800044979138199594) (lf 2056439) (lf 2056439)))) (node (node (node (lf 13221601413) (lf 3359031) (lf 8560226102284798001212) (lf 13221601413)) (node (lf 15637733513) (lf 954848888546885656) (lf 15637733513) (lf 15637733513)) (node (lf 44535523139655) (lf 136353804124246) (lf 44535523139655) (lf 44535523139655)) (node (lf 16846266603) (lf 101164197019656) (lf 16846266603) (lf 16846266603))) (node (node (lf 95117487743109) (lf 3490139) (lf 8707854109065387671632) (lf 95117487743109)) (node (lf 133053390676114) (lf 109961632350236) (lf 133053390676114) (lf 133053390676114)) (node (lf 102158438020456222074355730) (lf 7896161339924160348238) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 7453331359479384997900) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840616371454885892) (lf 954870333050617872) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723570745373) (lf 9150485875051465343020) (lf 68723570745373) (lf 68723570745373)) (node (lf 138003542139091) (lf 990868890211549196) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 108861583835156) (lf 16846250203) (lf 16846250203))) (node (node (lf 121506840682637) (lf 8264916043329066860560) (lf 121506840682637) (lf 121506840682637)) (node (lf 57729796874309) (lf 117659958689846) (lf 57729796874309) (lf 57729796874309)) (node (lf 12987084341976450695200) (lf 1062957271447494724) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 17249018081) (lf 8707800049377184710706) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 13355901063) (lf 3227973) (lf 7674755369545411149892) (lf 13355901063)) (node (lf 12550758539) (lf 123151745187864) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125297862) (lf 1008916274136842312) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 110016824881924623630630988) (lf 7674737322161552801800) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 13892722831) (lf 3228003) (lf 13892722831) (lf 13892722831)) (node (lf 93694038668630720082395158) (lf 927827290380402716) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1744981) (lf 1117005965339525198) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 8117477196528920117260) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642887) (lf 13087719478) (lf 14429642887) (lf 14429642887)) (node (lf 680003) (lf 7896161321232462676012) (lf 680003) (lf 680003)) (node (lf 51133398294605) (lf 1099000914557960212) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067180253) (lf 134150351650836) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 221207) (lf 109960827043856) (lf 221207) (lf 221207)) (node (lf 1044949476249747652) (lf 1116992771199991862) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 843811) (lf 1044946171204460618) (lf 843811) (lf 843811)) (node (lf 3293449) (lf 7674728341350577111096) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13490069641) (lf 3293515) (lf 8560280149878373056580) (lf 13490069641)) (node (lf 15906218155) (lf 109956263641112) (lf 15906218155) (lf 15906218155)) (node (lf 53331750395977) (lf 9298140907827865796680) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958123) (lf 8707908112678497615880) (lf 1958123) (lf 1958123))) (node (node (lf 88520417976457) (lf 3457393) (lf 88520417976457) (lf 88520417976457)) (node (lf 66524279136309) (lf 8265123215508996046876) (lf 66524279136309) (lf 66524279136309)) (node (lf 117112149942421) (lf 9150593984532266614870) (lf 117112149942421) (lf 117112149942421)) (node (lf 70926621122665) (lf 7674611227969055965204) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85232590957988797898440714) (lf 16644595832) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 954873085387358340) (lf 1008908577555300404) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 105181121531399715726983244) (lf 11946156082) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 9445872513899808129212) (lf 108862791794726) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 999887088542466190) (lf 963849490866470928) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 129207314800843) (lf 113263120072776) (lf 129207314800843) (lf 129207314800843)) (node (lf 7047274567) (lf 15570108511) (lf 7047274567) (lf 7047274567)) (node (lf 3244315) (lf 8560226100085774745656) (lf 3244315) (lf 3244315)))))) (node (node (node (node (node (lf 90119) (lf 3490077) (lf 120958627840056) (lf 90119)) (node (lf 2214797329) (lf 7822347307946563190800) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 13422690376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15638257863) (lf 16375513183) (lf 15638257863) (lf 15638257863))) (node (node (lf 2885804043) (lf 3359055) (lf 111063962566726) (lf 2885804043)) (node (lf 15906218125) (lf 113254932774936) (lf 15906218125) (lf 15906218125)) (node (lf 62127843418129) (lf 954876376337989708) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194665) (lf 7453151215494289850380) (lf 7584194665) (lf 7584194665))) (node (node (lf 7674566190327676371080) (lf 3309941) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16644513974) (lf 9298167905236374257692) (lf 16644513974) (lf 16644513974)) (node (lf 134704470204565) (lf 1008926170815397978) (lf 134704470204565) (lf 134704470204565)) (node (lf 13872528070710259417144) (lf 8560090972305744085012) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12550627475) (lf 113262784806990) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 14362001460) (lf 47834057990151) (lf 47834057990151)) (node (lf 139103322218715) (lf 12348547128) (lf 139103322218715) (lf 139103322218715)) (node (lf 1007735) (lf 7674674290458467172394) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1409359877) (lf 3326251) (lf 9002893916859104002108) (lf 1409359877)) (node (lf 1499303) (lf 981863891120898064) (lf 1499303) (lf 1499303)) (node (lf 44535388872717) (lf 136353267253326) (lf 44535388872717) (lf 44535388872717)) (node (lf 136904835915977) (lf 7674512142180183867400) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 42333143965709) (lf 3391829) (lf 8117513259410799607882) (lf 42333143965709)) (node (lf 1466419) (lf 7600833263271384809500) (lf 1466419) (lf 1466419)) (node (lf 123159329751184) (lf 1135024762163740748) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880275) (lf 6936804511016068513804) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 1126003273486385306) (lf 119858310889516) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 999917328870719638) (lf 1062924286098661384) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8389615723) (lf 8707709960891962720276) (lf 8389615723) (lf 8389615723))) (node (node (lf 85837127663781805736230924) (lf 85771570872336) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7896134315035445444742) (lf 116555749425204) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 794719) (lf 909834883244310596) (lf 794719) (lf 794719)) (node (lf 1958111) (lf 8117396152626348228658) (lf 1958111) (lf 1958111)))) (node (node (node (lf 2617319431) (lf 3277113) (lf 120958896275516) (lf 2617319431)) (node (lf 127555698213000) (lf 11543085080) (lf 127555698213000) (lf 127555698213000)) (node (lf 100949364644900102929432590) (lf 138553095848026) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250187) (lf 7674692286165279014920) (lf 16846250187) (lf 16846250187))) (node (node (lf 774698310208405636) (lf 3277149) (lf 134154512400466) (lf 774698310208405636)) (node (lf 64325524299827) (lf 119857237147676) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410819158163) (lf 8265105228598277226574) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187076642734132) (lf 8707709956493916209164) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 116558702747794) (lf 1008892084880695324) (lf 116558702747794) (lf 116558702747794)) (node (lf 139100905906333) (lf 981879282807177260) (lf 139100905906333) (lf 139100905906333)) (node (lf 120410684874907) (lf 828743701672427540) (lf 120410684874907) (lf 120410684874907)) (node (lf 68727329366109) (lf 114359142055956) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 9664102416) (lf 121508719730829) (lf 121508719730829)) (node (lf 12101532530700077006856) (lf 138550679928886) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 141302345474209) (lf 13288333382) (lf 141302345474209) (lf 141302345474209)) (node (lf 3219847) (lf 7305757431078695960632) (lf 3219847) (lf 3219847)))) (node (node (node (lf 40133852209159) (lf 3211591) (lf 8117504248913009967172) (lf 40133852209159)) (node (lf 3020251149) (lf 12482723864) (lf 3020251149) (lf 3020251149)) (node (lf 1712209) (lf 8043708267617806041160) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623227781164) (lf 8117477194329896861704) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1695887) (lf 3228009) (lf 1695887) (lf 1695887)) (node (lf 135802102669479) (lf 85769423781916) (lf 135802102669479) (lf 135802102669479)) (node (lf 46734814781461) (lf 8265123246295321624660) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130803) (lf 8707800028486463782924) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759285257) (lf 622627) (lf 31337759285257) (lf 31337759285257)) (node (lf 1613893) (lf 8043744281021662281772) (lf 1613893) (lf 1613893)) (node (lf 68725718605853) (lf 1062972118746890278) (lf 68725718605853) (lf 68725718605853)) (node (lf 141304224719037) (lf 9003056024455457079316) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 86441664369572614215221262) (lf 119856431841296) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1044949476249731208) (lf 119859250413626) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1990887) (lf 13959422032) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 8707746009480191049784) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1138821) (lf 3440927) (lf 8707854095871248138296) (lf 1138821)) (node (lf 15100813469) (lf 9150512881256066826256) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921925) (lf 14227767372) (lf 44535388921925) (lf 44535388921925)) (node (lf 16577781959) (lf 1062977062656868447) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403029131) (lf 3490127) (lf 8560226107782356140102) (lf 10403029131)) (node (lf 16040419471) (lf 7516815384) (lf 16040419471) (lf 16040419471)) (node (lf 62128917192721) (lf 113257214492748) (lf 62128917192721) (lf 62128917192721)) (node (lf 111225898279995991999184976) (lf 8559955859918876213260) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1204243) (lf 3424633) (lf 1204243) (lf 1204243)) (node (lf 94905178124558541550665770) (lf 954857684640104492) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1098995421161226388) (lf 1135026961187209306) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775456441) (lf 7674674278363839266836) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698373275) (lf 702640708586242064) (lf 14698373275) (lf 14698373275)) (node (lf 98531217821732469624815622) (lf 16643981364) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 139103053766813) (lf 1062972119954849848) (lf 139103053766813) (lf 139103053766813)) (node (lf 974943) (lf 7674692304856976687146) (lf 974943) (lf 974943)))) (node (node (node (lf 4630683653) (lf 3326257) (lf 8707755018878469062716) (lf 4630683653)) (node (lf 15503646887) (lf 1116971880479064080) (lf 15503646887) (lf 15503646887)) (node (lf 59929625468997) (lf 123159530176596) (lf 59929625468997) (lf 59929625468997)) (node (lf 136355080093896) (lf 91268592222216) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81000834017453136398098442) (lf 3473751) (lf 8707854105766852788298) (lf 81000834017453136398098442)) (node (lf 102816619585683) (lf 900805692213329948) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618231379) (lf 1135026961187029068) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 7674674273965792755724) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064504349) (lf 138550008840236) (lf 33539064504349) (lf 33539064504349)) (node (lf 1794139) (lf 1004406080392364044) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 7674728321559367811092) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386186381) (lf 702640714223419408) (lf 103914386186381) (lf 103914386186381)) (node (lf 1646665) (lf 1135026961187029044) (lf 1646665) (lf 1646665)) (node (lf 1843423) (lf 945863680263340100) (lf 1843423) (lf 1843423)) (node (lf 8658067569) (lf 103366038880306) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597689991) (lf 3506491) (lf 8560280145480326545468) (lf 9597689991)) (node (lf 90068884532266470469812234) (lf 954857684640038936) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 131405666967751) (lf 16643981424) (lf 131405666967751) (lf 131405666967751)) (node (lf 1941613) (lf 8707709954294892953608) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 3440993) (lf 134155183489116) (lf 1171471)) (node (lf 64325255864341) (lf 138548935098396) (lf 64325255864341) (lf 64325255864341)) (node (lf 133605092909203) (lf 8265123242996786741326) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104933028053) (lf 8117450174931155845132) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 107213927055404) (lf 1237015) (lf 1237015)) (node (lf 138551150084252) (lf 1135001672419475500) (lf 138551150084252) (lf 138551150084252)) (node (lf 9224371956933029609626) (lf 945837291984273428) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792889672658419804) (lf 9002947938064399990804) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615939724) (lf 100065222246416) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 128107132035271) (lf 981884780365316150) (lf 128107132035271) (lf 128107132035271)) (node (lf 9445746397716005126304) (lf 1062972120894373958) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3293443) (lf 103366441533496) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9740205143287027277830) (lf 3342663) (lf 115461874925636) (lf 9740205143287027277830)) (node (lf 59926403964941) (lf 14227767320) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535523155985) (lf 954873079682203720) (lf 44535523155985) (lf 44535523155985)) (node (lf 15906717868) (lf 8707800026287440527368) (lf 15906717868) (lf 15906717868))) (node (node (lf 1140957193) (lf 3178861) (lf 1140957193) (lf 1140957193)) (node (lf 828762948696850582) (lf 8265069172313467502620) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 64327672045589) (lf 1117009263874408532) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880279) (lf 129751768203276) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428896601853558792) (lf 14228676692) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 97926681079912863791333380) (lf 1008900882047959084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 68725987057741) (lf 11409285162) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664527069) (lf 101166210285606) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1826977) (lf 138548129792016) (lf 1826977) (lf 1826977)) (node (lf 58829040082955) (lf 138550948364346) (lf 58829040082955) (lf 58829040082955)) (node (lf 133056612319426) (lf 14966997074) (lf 133056612319426) (lf 133056612319426)) (node (lf 3293461) (lf 8560181064089500958776) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 9003074058645175894072) (lf 1204359)) (node (lf 352291) (lf 8265096187314162008080) (lf 352291) (lf 352291)) (node (lf 51132458688581) (lf 917580) (lf 51132458688581) (lf 51132458688581)) (node (lf 1908841) (lf 6936606350433440595976) (lf 1908841) (lf 1908841))) (node (node (lf 13624270987) (lf 3244369) (lf 127556637229126) (lf 13624270987)) (node (lf 15973302414) (lf 116555749425176) (lf 15973302414) (lf 15973302414)) (node (lf 101553901350691461298454544) (lf 981901273039798348) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7852679219) (lf 8707610877302113878028) (lf 7852679219) (lf 7852679219))) (node (node (lf 5570453523) (lf 3219847) (lf 5570453523) (lf 5570453523)) (node (lf 103916399648939) (lf 7600878308063751618604) (lf 103916399648939) (lf 103916399648939)) (node (lf 65426781003847) (lf 882780300131205128) (lf 65426781003847) (lf 65426781003847)) (node (lf 141303956185273) (lf 8560117993903508357140) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51129237020685) (lf 900799095143333904) (lf 51129237020685) (lf 51129237020685)) (node (lf 113812943986823) (lf 116553870311476) (lf 113812943986823) (lf 113812943986823)) (node (lf 139103053717661) (lf 1004413780195098684) (lf 139103053717661) (lf 139103053717661)) (node (lf 2105591) (lf 111062083518506) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221568645) (lf 3391797) (lf 8707773033276978577468) (lf 13221568645)) (node (lf 1908903) (lf 10469212184) (lf 1908903) (lf 1908903)) (node (lf 100344827939109294114947084) (lf 119861129461846) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8255266891) (lf 7231952413996934955016) (lf 8255266891) (lf 8255266891))) (node (node (lf 95117487743115) (lf 3391835) (lf 127557308317776) (lf 95117487743115)) (node (lf 102266796662930) (lf 819740899189112860) (lf 102266796662930) (lf 102266796662930)) (node (lf 102157552558725185994768402) (lf 136347495825484) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867061) (lf 9002839847275296391180) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 9663963152) (lf 46732801187861) (lf 46732801187861)) (node (lf 33538661785629) (lf 8043681230626878980140) (lf 33538661785629) (lf 33538661785629)) (node (lf 104576584825608357357895706) (lf 1004417075508805644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980598971) (lf 8560172037099036901396) (lf 16980598971) (lf 16980598971))) (node (node (lf 103914654638229) (lf 7379472327789397770256) (lf 103914654638229) (lf 103914654638229)) (node (lf 57729796874311) (lf 12214435894) (lf 57729796874311) (lf 57729796874311)) (node (lf 1843297) (lf 990899676537126980) (lf 1843297) (lf 1843297)) (node (lf 8657969249) (lf 8117477217419641045042) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208351879) (lf 3547567) (lf 7674737355146901635140) (lf 11208351879)) (node (lf 102815948431499) (lf 109955995041816) (lf 102815948431499) (lf 102815948431499)) (node (lf 113813078204559) (lf 954873077803089992) (lf 113813078204559) (lf 113813078204559)) (node (lf 68727060930605) (lf 107761266884616) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956875) (lf 3539297) (lf 9003056064037875679324) (lf 9731956875)) (node (lf 11363716797751741530132) (lf 7896107269240841109532) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8929188018558074372242) (lf 1008919573745631310) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 138554908754132) (lf 8707754992490189996044) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 12282159251) (lf 426019) (lf 12282159251) (lf 12282159251)) (node (lf 565315) (lf 927836088755142700) (lf 565315) (lf 565315)) (node (lf 53332555817037) (lf 1004423673115541524) (lf 53332555817037) (lf 53332555817037)) (node (lf 139105067245805) (lf 120956211920916) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 270359) (lf 9150404794865009737744) (lf 270359) (lf 270359)) (node (lf 114912455598217) (lf 8265069186607118663734) (lf 114912455598217) (lf 114912455598217)) (node (lf 942181) (lf 14966931530) (lf 942181) (lf 942181)) (node (lf 3178761) (lf 9002857885863061717048) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13490004103) (lf 3195211) (lf 127556503011396) (lf 13490004103)) (node (lf 59927477723149) (lf 917528) (lf 59927477723149) (lf 59927477723149)) (node (lf 62128917192783) (lf 8265123239698251857992) (lf 62128917192783) (lf 62128917192783)) (node (lf 7584211051) (lf 127552476479496) (lf 7584211051) (lf 7584211051))) (node (node (lf 82209907356971112272592904) (lf 3342701) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 1107986125593821334) (lf 9298113862040845713436) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 134705007206611) (lf 9150566962934502342742) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 6936723450620822208532) (lf 16577650871) (lf 16577650871))) (node (node (lf 3959660571) (lf 917539) (lf 3959660571) (lf 3959660571)) (node (lf 116561655931074) (lf 100060658843700) (lf 116561655931074) (lf 116561655931074)) (node (lf 51132995575837) (lf 846774592856358962) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445872513900345131228) (lf 8117414160427787976742) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1237135) (lf 900799097828081680) (lf 1237135) (lf 1237135)) (node (lf 99740291179273090748661770) (lf 8265069188806141919290) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852630117) (lf 1062972121699680338) (lf 7852630117) (lf 7852630117)) (node (lf 3424537) (lf 8707773031077955321912) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597587) (lf 3326247) (lf 107764756545596) (lf 1597587)) (node (lf 1368103) (lf 963849492611383312) (lf 1368103) (lf 1368103)) (node (lf 51132458688525) (lf 117661569302606) (lf 51132458688525) (lf 51132458688525)) (node (lf 66527500738633) (lf 8707493781512778776584) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7453250302387237781643) (lf 3227987) (lf 114362765934666) (lf 7453250302387237781643)) (node (lf 20401455120) (lf 136347495825432) (lf 20401455120) (lf 20401455120)) (node (lf 123709085524113) (lf 981902372551442508) (lf 123709085524113) (lf 123709085524113)) (node (lf 16577896691) (lf 7674611223571009454092) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 3441021) (lf 14161191059) (lf 14161191059)) (node (lf 138001260109995) (lf 11543347244) (lf 138001260109995) (lf 138001260109995)) (node (lf 135804116164807) (lf 9127583752) (lf 135804116164807) (lf 135804116164807)) (node (lf 1121531563521933496) (lf 7674692292762348781588) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 85837127537679366701088780) (lf 1008885487810838544) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 1008919572671742004) (lf 127008023109831) (lf 127008023109831)) (node (lf 1135030266232520860) (lf 990895278490615868) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 127554758180906) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1220741) (lf 3408183) (lf 8707800054874742849596) (lf 1220741)) (node (lf 1515657) (lf 1008892084880637976) (lf 1515657) (lf 1515657)) (node (lf 61028197556295) (lf 138552827412566) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 8560117987306438590472) (lf 15906726091) (lf 15906726091))) (node (node (lf 95118293082253) (lf 3539291) (lf 8707908152260916215888) (lf 95118293082253)) (node (lf 33538930286643) (lf 10469605404) (lf 33538930286643) (lf 33538930286643)) (node (lf 120410953392339) (lf 8043735292514105196622) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 7674692288364302270476) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 117108525670547) (lf 107213926793240) (lf 117108525670547) (lf 117108525670547)) (node (lf 11658900734476825231388) (lf 9298059827641410191404) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 121510733439131) (lf 1004423672578670604) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846250171) (lf 111060607123476) (lf 16846250171) (lf 16846250171))) (node (node (lf 121508719763613) (lf 774698308261478416) (lf 121508719763613) (lf 121508719763613)) (node (lf 44535120437257) (lf 119858981978166) (lf 44535120437257) (lf 44535120437257)) (node (lf 106390194929471084095471648) (lf 1062972120760156228) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 141304157634784) (lf 9002947954557074407474) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 13356032135) (lf 3260741) (lf 111063828348996) (lf 13356032135)) (node (lf 15772115115) (lf 7516618776) (lf 15772115115) (lf 15772115115)) (node (lf 8191291231262545068174) (lf 109958679593032) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 110016824881924623630630956) (lf 108860778528776) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1171595) (lf 3309923) (lf 1171595) (lf 1171595)) (node (lf 93696104730989123407855638) (lf 954848888547278876) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51132995625029) (lf 1135020364117442638) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 8707773006888699510796) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429905047) (lf 13087752250) (lf 14429905047) (lf 14429905047)) (node (lf 1614019) (lf 8265096202707324796972) (lf 1614019) (lf 1614019)) (node (lf 68725718605909) (lf 1004413778718703654) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067180221) (lf 8560280123490093989908) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 221199) (lf 9664299024) (lf 221199) (lf 221199)) (node (lf 936859236700815496) (lf 109963645616186) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 942187) (lf 1062960569982378058) (lf 942187) (lf 942187)) (node (lf 3326217) (lf 7748515317645549535288) (lf 3326217) (lf 3326217)))) (node (node (node (lf 900799099506311300) (lf 3342667) (lf 8707854102468317904964) (lf 900799099506311300)) (node (lf 103915460059277) (lf 954873077803057176) (lf 103915460059277) (lf 103915460059277)) (node (lf 62127843418185) (lf 1008916275210747976) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040911055) (lf 6124985642184786214924) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 66524279136281) (lf 981870488190664732) (lf 66524279136281) (lf 66524279136281)) (node (lf 134704470319253) (lf 9298167937122211463254) (lf 134704470319253) (lf 134704470319253)) (node (lf 66528306077753) (lf 6789203541226405904404) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361555) (lf 16913031292) (lf 10537361555) (lf 10537361555)) (node (lf 116561454579844) (lf 13422362676) (lf 116561454579844) (lf 116561454579844)) (node (lf 105181121531399715726983196) (lf 14966734898) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 9335178535360133824700) (lf 114360350015526) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 1318945) (lf 981863889644388368) (lf 1318945) (lf 1318945)) (node (lf 120410416439435) (lf 116561655005256) (lf 120410416439435) (lf 120410416439435)) (node (lf 7047274535) (lf 15571083368) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 8707800052675719594040) (lf 3375389) (lf 3375389)))))))
set_option maxRecDepth 524288 in
private def p36137 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x488691084e909ca3cca910cf5109e241ba26bc36509ad41c627490709013215c404521f82f61cbc2578534a43b1cdc19145c18b4e17021bec03706f9486e467890f9222243a90cc5a7040a15b42de50c9986230ec2578c42a1033d8c84084e72191485e3cb879d0eed48561ab802f027646fc1b844d78d5e135a900d2011599484e0c080b9039148462d986f3073214aa26bc12909ad483e9078b050ad22ba2907c56d0aee32ca906c3e307ce11241d6520b86c6192c2f75201a4022cb2413c855104d4826021837ea40f047c26c46118b6216cc269460d8c2218343d4520584a20c8a155c2190555480e2738e56a4030ccc5f651ff86ca047c26b51fd8e6e0c928fdc36509ad47e62fe80490c4a01b4475c8eb0fbb23243ee51f78e6e0c9a8fac64b013a09828f9c595095547c63d686b70ea13a8e10680bf02153a6e7518e9b04d23b1a751c27304ca3a8a883c271220d47be2fa8624a3db0a548f5c6810cfa17ba1b6c35706d947a610b8083049d479e4f88ad1014a2cc28f2d1e520ee0eec82c482184de20828f2c3c1076a425a8f0ceb102ce3a2a76ecedd23c23b3c20c8ef2a3c33b748f084171da5478e1e085f506e1478620e8edd9dbe3b742178ec8a3bf22843f051dd81e603d470a51d9a21247645ba91db85fe2e3a8ecd10914a9475e01f8142a3ab1e743ca8720a3a732ac65c8559196147463d78750a39f1a843528328a39b107c20d907ea39700b48e151c9842e022c12751c7850647028e2c6d90d46142a8e1c5f906e5208621985f90c6a0d5c10b8083005a093c410837290c3232443047ef91921fba8e0c03b043946fe43187f190aa1fc28dec13703413ede7db830b1f3111862d7849d01ba11828ddc0db0215016e2d387b7091e16fa02bc0bf0172016c02b8020a3730d5c21285f906dd46de8c987b90f5146d610880cc8e2f1c3c38b87a8a367094c12a840a9063245441851b181ba041a8d7c5ef0d9219aa8d6c12909b50b7e1a982dea3571f6442d51a98052009476551a780520dba8d2c36100b2039c1d651a3a0ca10bc85a51a18042445c15982f2a33f41942198ee0a33b024c203519b830a060420351998b664464010817f03f9465e2d385bf033e46564668801923a20028c9c7330e6217ba066c0db02190326064800f0199463604984089db33b64835918d20b93b6676c841b08323b9a76cd0a308663b62731ce551cde106473151918e6a163c3be518f82f214da8c6c42108323b2a894c5b501ce44a28c5c0930815462639c84c50a99461e2c783470efd461672a8e6f0866386a8c1d18320d610c47735183885e10d476551819dc642f42199066a2ff18fc337410981b60422469c8d511a545f601c8885004145ee397817b062145e62d785930b9945de020837aa2eb1b3c3bd51738d5e04a415d41d38d3e17bc37486d483a307440f481d2a2e30b242788113027945be300804d071d1f6648b87d8a2db00e40a1516b893e17428b4c0390382050a391c2150bfe011c111471f8e461e5c38f51679152249c3f951658e8e10d433251638f8621628b0c7750ce5457e2f188ef122a23628aec08b0499456e3198660a2b3106c7f9515786de4556332915390ba23c648488f0a2a31d24362514b8d0e188a410d14b1041453e37b815f05e545361de900890eb21d48a5c91510b145260778e3ca28f1a1c3305145802a003c07f807ea28717ec01784f106e545062748115027944fe37b815f0a511fb647c87eca27b21d448a87e0a2771c2c38887a8a27300f41bd51378e0e44d63fc88d5122544ce1a981510dbe0b84383883d124e242a0a6c7350a99051e0a68011028d44b604880c28ba316bc2e8466786c644b2331c6670baa198a898c885028544be319841d0cc944b6325809d081144ae39f8322910b046c08c81fc902b221440a51298d0611823c0c5b50d06119202dc1a9036a02e40fe811900b51dfe3bf87950f01016e0628021035206d402d481f8b6a11823eac7d5103d21b6464886c90cb245443a47c38f862192472c865110b24544714805900a23fc442487d86be21f2450c91510411f363e688a08f8f1f1c47245db8c4a176c35f48358f9a20d2433c7c710cd449e43c8909113d44963e88824a24721d448a88ee902f245c40b512186be0f541bd487d8a0e0dfa3e8c7d110f9447e40b89171045447648a8814a23723443f5c8ff0fd544660ac815d0041445e0ad8157004144562d880dd01b20084263854d0a96191c20451138e6a06142a649199092249c48c5111823a0aea887c07300f20082886c7992217094c14b5109a2120c0417e8a62a2132f1417d8a78a20f09d41338f92a20b0cb45f251039fc2137c80150138d1a1a248095101823a1a9415d50ff83d607c40e750fda1fa3f8c20d8ff4a1fb107c2188fdaa1f706040c2840aa1f343e47fb84331fb543e6210841b1fcd3efe219901a9f5b3eb47df8fa3058e40027dfc2cd057e3efa7d6cfad1f960b0c82050f783da07cc0e750f587660f0472f50f385c60c1a878c79504ae0c9a877c6890d1a4152873d0e721ca43ac876cc5d091e27c2875c48908e63232873d0e71962280c2458c5ea1cf439c874cc7f090a27da873c47d090211a450550e588fe120c2368c68a1c71e6c02b805b80b607f2870c03d06fd437e01c814aa1bb4374777843121994376219842f1dd5) (ReplayFast.packedGroup 6 0x47da967c0bb23310c4e0bb8312a59b05fc0c0802086270cd418952cb82a205c2964c18323ed4b1e0bf813f03994b162e0923502e54b0e3cb879d0ef94b063f488f6a57f1eec39b877ca57b1eec2e652bb8dde1ea295cc73b064a4ade35487a8a56b00fc10e52a583064a92959c02d01614ac639f8326a55f1cd42c3877ca55b1a7c36a52ab84a249cc0f991f6a5531fac46885baa54f15cc3d885bea54b094493992a38f3e0c9a950c17706271cac189487390e6234294fc8ad0a394a7610580692537170491a8170a5330bd48ec5297807a0de294ac293053219f413052938b0e1732948c72f07d614da947c2550c994a3603c80bd02114a2e88b82f4a51301f4084528788ce1722942c7410aa14a0e05e80b700414a061c186e502aa147293fc22723b1493e33c924ea4fb004415d527b8072031293bc73b24ed49e606c810ca4ef061c15a8328a4eb036c939c251052d49c60a3926f82623d6a490c6550f5e15ec0bc872907d61d4c4908536a4db200c935c7f702d92036400880c92471d4c404c809124549a60bd872f0625499e0bd8536a4cb036c7515263872a17ba90fd21f0b7d498610785950b9d497e10785d0a4bb06142a7525b8c260eaa490c855124149660c787410a9d495e09881a0a4ab1e8c295525381b60a5a928c5952481493e0688444a49b068c8ca85bea4971cd42a752498cf20e0c223524784221732922c49f248708442e85241841e1732917c683052d488e3e6885ea43f1d4c906c905119947e6430880ea3c7209c40851db82a605b28e6c7d31195472e027805103f9470e3e7880ea367079c46f51a78bf648ba8cbc3930a55463e3d885732479460e89680c32303037c149517582521abc15e5171814204228b2c7510bee1d4a02bc03900ad445606b9114a2bb0d8c906515786ae455a2edc5f30bb544ce1dd91f8926308148cb45bd8f6a16f2497c5f722c924b617f91329257460c8c049298b5e488a493c5a9243d247621091cc923710cc8e549178052478a1bfc36306fd245617d91da92230d5c8e1490986ae469a47fc63922b923561b191b2919316a48c748bd805e45c242bc7b922e9092e10b824a849f085c127424d842e09321fdc35b07f516fe2d385be87130d641c4438f86b20e3a170c35305c1089610a8224844708541114221842a08821fbc35b07ed0b761a982dc861f0d4418742ad84320ab21b7c35706dd0dae1ab836a86e70d5c1b944b986ba12e21c5c35907150e361ac838c87230d641c844b586ba12d225ec35d097912de1ae84b68a6f16a429b44458b5a1112405c8571015214642b8850908b215c42247fb90ae1fea0f3c8d503cd201e46a8806911f2354447485591aa22f23fcc8d50ff1002e42a800a905f215441747e990aa1fa23efc8550fbd1f3e46487ce8fcf23243f348a39192228a47ec8ff11f9223647f888c90e723fc4394839922220e2456c911115921c64888870920b247448d48b7923a22da453c91d114d220e48e8882909724744254837923a20da46dc92711b51f4e49387d2916b249c45a48a9924e22a2443c927110d21264938848907b249c41e48f991f22412463c8f9118d211e47c884682fb24240be48c59212231244bc909112d21e6484887890a72424429482d921220b244ac917112920ae48b882a9027245440947c1922a1f0244dc91511351e4e4968792924b24c43c948e192521e4a46fc92f0f252376495879291b724943c945e391ba178a46cc8db0bc5204e46c85e2902323842f1480f91be178a0f3c81103cd202e40981e68ffb203c0f347d39016079a0bec7fd02f9002e3e9800a8f9f1f3c00547cb8f96002a3e4c7c900151f163e2800a8f831f04005523f8082140c91c431586a20c52186c35106190c461a8831086270d4418945398b5214e229ac5a90a69146e2d5851a8a3b16ac28e44438b5a110a223c5ad088d43ae23f90ea87eb0d6c1fa43f986b60fe21f9c35b07e512ee1ae84baa47b169c2de45b98b4e16e22ddc5a70b7548ae2d8922a86fb0d7c1be414d8b620532870c35f21c148261af9208a40f0d94903405b8416016a8e4c6392391466e1b1919aa33b0d8c8ce51ad8d5e46b28c5c3632315450e1ab9142a2f3083c8bc517b86a245ea8c6c363231945be1ac916ea2ef0d7c8bb513986be44e28c4c5b12311444e2c7911288cb16d4232523b86c643821bdc35f06f515262d8854886f30d7c1bc523986be0dfa1bbc35f06ed10361b1840c880f0d8c203440586c6101222fc5b508bd11762da845c88c716d423144d386ca134a26dc36509b513561b284d487570d841d5452d8b6614b2295c5b30a5514a62d98528a21b037c88643ad86c20eb21d4c36107510e961b083a4874f0d841d3440986c61022205c363081513661b284d88a4b16cc29245278b66149a2e6c5af0b9915462d885508a9b16c42a6454b8b62152a2a7c5b10a9d43ee1b190fa8b9716bc2e545c98b5e17222e7c5af0b9d489e1b092268c230d94308513f8b6644fa890c03d224121f6020887ca46f05b491ac8cf0fef24443fb5233823e052a406c80d03cd46fe0178370827b04f48df8370a463179c36948b191aa22c2420c911108148be361837110c2241a916c113242948ae0c6814ca453014c02f83e2a44f017c30983aca44b038c06f802086e30d5c1b852238b221732878c18b21e1)) (q (ReplayFast.packedGroup 6 0x4ad2a36c5b10b6a51ae31f8404a8d301541d354678e82063c193542b8c6617e4a15469b8d361cac156525b80be496a2dec5a70ad61ad42de921b0e054be697c8622a8cb01341115427810a107ca13546390960c42a30c6070751517e9f184b4a8b712b42a9945aa8bb1cd42a4545b8a9214c420f8c96a8b314c464b54578c8219baa2ac63f0811514e325840aa8a310b43428660a89f021421080aca89b16642d181850aa10fde042863307ed241e2fe83bb00920e323f7c2d122a2065448387ef2281512e1dd9098a89317fc99e54478bfa0eec3125445893a0ea240bc8170f890fde21083f6a88710cc1b7536f8dee4dbaa20c015081150fe12b818b064150f611182a3103320b440c543b8036032aa1cc01b018d50de08b869d097550d63b786d691e710643198664810f23e4479404b842a021c025800aa86714c425d5431879e18baa17d11d04454f7e01893dea85b004400d80c4a8570dcca14d1530cc14546274869522a124be31a892ea84f14c41fc5425878617f4024862300d611ec1c654238bfa1a14a11512f8162159c8975423876e188aa10c06b11d6188aa0fc68d0c4550762fe8622a8371a8c8fd54198d4617baa0bcbb505fe3022a0ac02906e246ac03551e38c72478c8e454138052218c42d87df0f8e01b417f91eea82300949fc540f85fe2c42a06c5e50ce1502e2f2866aa813223445754078da250162f4866aa807054c9b49135a26a05b2a00c63f23194ffe3b786d0a7fb14ec269522d89e248b29fdc6ff171d4fe6077806aa7ef17a436953f58d46047c27f91faa7e7003400b8148a7e301240b3806ca7df020c05653ed8c6a204a9f5c00d24714f969f28bd4a7d3004491c53e78bca10229f2c2ff18314f8e3e6886aa7c30f341be53df80fe4f7600a80c4a7b7112433343898bfa0e229ecc53b23154f5e02a83aaa7ab022c31c83f8a7a7210c9e8c7f902d94f3e28090e0a79b18fc33553cb806e0dea9e4c7450cd54f1e35282b8a78b0a1c8e053c3810602c29e0c01b02914efe1ea8378a77b070c86f438f877617f4024838ea7770ecc2fe91eea773181c1d553b789fe4ed608f8148a76700dc1ec837aa76300dc91c52078d46481a9d7c3510e56236a9d6cb7f06622f7a9d5c5e707524ea6267852ca56f1ab495b53a78e561d4a885c021244a442a9d2c6cd23d54e8e14b829904aa08ac2f753a18f2e14aa9cfc6410cd54e760f88550a737207c23183fd24c54e662198f32a72f1b740a9851ca657082c068932b0b814e5630b83e0a727063c3a0854ca7231ef438e538f81ae0364010538d8b264e2e3de9240a71305dc3958310a70f0d0c8fb53858dea0bda3e9c7bd094a17420c9c203119623443e987eb032603da871c79921c60a629c1c20b091617029c0c6e502aa0b829bfc1530dba146a9bec57b12454dee42588e092470cd4491478d919e234448788fd0e0e1e3434748458b824dd442288d6a6f34464295517d812245f29bbc09101954d9e17f9366a6eb0bfc0a886df05c14dce0cc819b1d154dc636e93691226234c45885c103ae146a9b7c15f0a594db6394921ea6d708240b853698dba1c0a58cc15102a62c629b3c15126ad4d9676e891d20c210cc8575363a0964d863439048824f049c09181fca6bf131c2cf535da15a3bbc20d9078960315bc2b8855716014d6e25f8524a1bb437483a535987ae0df257bc56f0ae215a457b53578f6a4a6e104929aa6ab1ca42af91d0a6a7083c2c985caa6a3060c0fe534f83060c9a965c06925954d3634180e708c54c660aa9318a69706dc44252c9868a4b229a4c72f24cd4d1e9a38cb708d633729a3c483091231829a2c18323f94d0e35286d4a5a3060c96848d58d0648bc073829911aa08a411583ab08c94d060aa86e503ce210c16f533f81c608c414c51cd897e14a2401c5a702a647342e040ed82ee0d4410180ed033a03ac07787fd8ffa1fdc0b440ed90061ffc3fb87d301da05a2998d33103120ada99ec04704494cee252931b8d064c6a998d17326620ae299cc12f0402068299bc7290ea54cd642587f4a4db49b40d34807900e0682999d333160a15ec65953338ae615bc57453318d5a1532997c03300fd4cb60ab82eea6571114994c88d11a145ee154917aa64705549915327823a0ada992c15f0a5548369068750a64716ac1a886e505520b7c492c8451249487e3d8921ea64308a414c531fa44a0a6298ec36506c6152a98dc0e705314c6637282dea5f7122c97d5317a25247d4917529f802e050a445d29f111522464058890a62b1e543cc854f262707cc40f53118f2e1e649844807900e213a491c1770e56248c0d1530f90121d42986c03901853eee3438fbaa61707cc2a75307844e0a5414987a3260d4c261138299260f07dc17a5305897e44fa981c251245f039c9175301815a4bfe3f48862a5fb1f3c41252fb85f64a7297cc7c710b54bde031821f0c2e091a97ac1d121ee073c083803300ea4b32979c73f04b20c9a978c03323960082977c39308b94bb68268f2109e2407a975c1f3021945ae10887bb22d54ba61b49064a5cf04740a452e58bd21b5296bc25725ad4b8e01a821ca5c322b446752df87260f7296ec8b7119949863dd9260a5b707b42e852d98f3e49ca454c8a91196170296bc2af00414b5611a8292a4a31eec92852d382fe060488752d184a2) (q (ReplayFast.packedGroup 6 0x354c4c4cd2d278a262469681c30b5e16c42cd89891a5a14143cd81c30f4216bc2d891c70ef2167a69fc3b31b6934bea1691d69a5b128c69d4ceb842e17c49f6498989461e843cd8d7913121df48e38d3a931334b46bc84a30f4e07ec4c48d2f19d64ad2697c7a703f634fc6a2874d1a5e4ad4687c279052d26266968d79094637fc95a8d0f131238343438c509a1f1e9c0fd85b11a1e1a1c6a28ceb84f60a5a4c4c2630b6616c46ab86871a8a2624141827b0cba36846b98de11a9a085c1ad8365235a523c6758d811b7e1a4418585f523c5355e2d785b11a22155c8e94d4d9bc214c46fb4d2d9aae35e46ad84a31a5a37fc3d0879b0b5e16c42da919d1a9a10748e082830efa1a1c8e94d7989464f1469d461189ee184235fc7470d7d35ae2ff85fd1b31359e00d814a931316cc2da85ff0bfa359a47bc01b0285128e251948d0f4e07ec14b47e7823a050a251c4a31aa61f9c01688f68fcf1f9c4c48e0299d308ac14c49899aa64ad43d381fb04fa0a5a47bd23f1b691f9e6a984a31bfe23dc3f384dd0a0614146f18dc108421a1c13a942a8fcf26242108633010a17c413a914711ea1f9c6bc80b0931335ec2d985b11ba61a1c86448f79bfe17c42518d531af644bc13a88f71ba633a41ae8695007e1a1c91c8da9086613945b083731312216442e881311e218d43318d6b0e9209e46cb48f79bfe17c4319842123921fa447b9146a393108404285af0b6202c40c8859aa25f472413a912ea39318cc6eb512f8946354c28184dd1bfe17c46bd912f1ba636a41ae8687086650a448d512f8946354c28184dd1bfe36d421091c89bb706443a2859c9b9f0f044844d679b9e489c6b34dc58782504a6d8c64104c135ee27c947895d31a945744d798322051a574c505286922fe97f836e917316bc2d88501117222fa410c7730dad128e2518d528dfb2ba42ad8cb2894720846fd84a31bae1bf4a47879b0f4a1c6420f85b11bde14c465646fd9bf620842518dd7083e523c6ff85b30b62357c70486fd1bde14c46bc8db11af6327c6e285c09af716c42da8c8b087a11c46e48d7b18b537162d88db105f2233c3fb91db151536c61048a8a9af702840fd81ef0b62524c1e48d211bd2041c07889fe9af316bc2d88ca89abf382437f8d8a99d316cc2da85ff0bfa357c9138dc49123224422244b389660e1c3e0483ba7a220ea251cdb50f4a20843cd87191bf637fc2d785b50bea00b46bd948310b21f0c7048ce90dfe362c6d8823f1a42011c6bc947d282a03a407884a31bd135e66908dff0bea0ebc6bc83e69b6337fc2d985b51aca489c6d8823907c536c66cc8d651bae08e46908907087a37a46cec049076617d42d785b5094603a4a0a4d998b6616d46b292271b9135ee2758e0899d333a47044ceb8b6616c4a3d4ce9805a17d43d0879b0b5e16c4275948310be23e46cc850919d233ac2ac855b0d7e33c457a86910d2e1a543bd8345294e35ea6ccc4eb0bea16cc2d8811f09b61a4435f87470e964ad46ce82851c0535e62d785b5282a03a4253487b808248e2410c8211aa621f46fd8d790f4236646d88db88ac316bc2d8856110f536e63088dee9b63137ca2d4d99883e184405087a10b5e07bc0fa85b11b6214c4a2d8ca90ad615b46578ae3039e0d1c95a4d798c2202846e98ddb1b5210c426f8d991bc216bc0f781f50b62325c64c85590ab632746bc8ade9b3318446e98ddb1b52137c21887a10f3616bc2d8864f293e325c64c8b430ab2156c64e947f15bd35e63b881ce90f715b465448219042354a412c531286d208626e8dff0a0e13fca508d711b32380c137863510f652a418491e9104220946d88da91b721f44a13487b8c6a17c427f850709ba528c6eb912f1b6214c4a13887b0f9a50dc6bc512f886a00b41b9885910c6217443287e911e244baa51c26f1bb636e448e802d23931a1ca154d999bf637fc26e850709fe52846b88dd70f4207d431c8d991b6214c4a13887b0f9a50dc6bc94a32951366631c841f0bea00b41b9885911422194a1394a5295235ec95a946f04c6366418591c8a9531a94a53c11d057952963d081f5294751bc19354a18a0e1374a4e8e031b6a37ec1ab891b10ba23c443187e910b22194219802d1bfe17c46eb912f810a18cc1fc912f293f098c95a512f810a44baa4ec27d2569526e9e192ff122119762d885b523390356104865d01a951d648788dca5431dbc2cf48bfa79e16bc0f781f50b6221f4a3a48b98ee6166232ec7b70f621972428c04d0c020e323e5c7cd0f950ab690d870680971a5c3f885fb06ae0b2445e81130d8a1b0c10081790d360ab415585670a6a0cd40a888b9117e2104428880b26ea012c9505499a46e48f2a4bc633083a14c41f953e9a7d21352a4ac4fb0c21524e2d985b529252ac65cd8ab10ab62e62a49c055079a0e9aa48c3d72795523e27e9478925f09bc497548d8b6216d428cc09d0c96103221fc6a50579035628c8517088210fc8d940d381a603543e0548ba8de4f140e554898b6616c4a3854878ab62a2aa42c2f7060d520e2188372a9030bd415c4cf98aaa33e2a3fc3470ef94dee397937b22f551f61d785b30b6a37fc69083c1077636d46e483a7001a0deaa3dc11f09b523a647c88e8a8f316cc2d89472a8ef04748eb46118d461842a3ac1c90b3551ce08f84d4a8e30d948d6546f850a) (ReplayFast.packedGroup 6 0x45bea52814690db2074436916eaa131a0c2524b3f967e19545985507811e06bc06555059cb226da439c8730b81026618d80992529540e3da94e6aa0307140a354ff81220a4aa7ec12f29f748dc2e054f987061472a7bc1f7020953d6475806aa9e716443bb54f18d06129aa77c6ff21a953b62c984a6a4db080493654eb838e0322857c3eb215d53a63cc87a30e31539e15685c0a9cb089c17a54e3961a0c045234aa9826a2aa2a70c44b0ccd537e06d810481671b7c38340af8166000c05754d980525362a6ec3d300aa5182a6dc47916ad536603594d7a3562422a6ad21b0b8123ee3d986df0d1e1c1c48788faa9a7036c14954d191a223f434754cf989e2e341808a76a99b314462786b71719532e75e84191d71532606d820d0219531e3438b2aa98b106c76354c38122031aa60c1e903e60412a5fc029078252f602394bb8e46368403554b9841a0722a5bc44b231952d60a9929aa96701541d454b1a5f20dbaa57c20d0209178608985e0a95b011ca178858a22b07cc88a53a3a3d64e8a9a0c5ab26814b1610492c490070824401532181c64c828d0c5ed2341455e2fc9156a93f1bbca4f53d189be4f4235fc5f70d7d454616891508b7b1eb42de47ef8bee1fbaa28c5f128a1452e2f8914aa6db15649b6532b88f24caa965c20725954a76245929ca84b180ca1244a38bea128aa11c5f1284523ce2fc88f2a1c7038c87152a586824a92948c17b252149262399248a9571ed449654a384de528a730c15b1cc115862bb8560a7531bbc9d45389866a4e22968c34325a14a9e10292a6a94b1eec494491b86ae246a48bc357122d23fe10b88fe931304b44c4520789fe481a889c5b12225373e2fa8dcea947020c31a824ca94314ec205549f8bda4464010839b0a555256442814aa5eb083497a53258dee4c92a47c6030c0a1ea2a2dc58d28b5520e36f82dea8ff0d04a3ec25128cd51ee048808d052d51e62df9329088d516e25f9436a8b3006c0088101037a0312a1bc1850a9950ce10785caa85750ac1df83b920b150ae72f83b11cad50a60f881eb03954eae00b81592755509e321840ca84b18ec2f754138c160ea282dc7a30b660574295905780b207f2500ca010916122423e8a029403415c515847f1401415e24684811961398611682f49cbb397407a80f31c39397673580ef1dc1396614e8b1c9cab13ac2788f5e9ca3394472a905b0776398272ace511cba39541db8e589ca3394482d90571cc1394672e8e50a0af416c1e190569cc33984834505b877e416a847c5ff0445416e1e083b5211d39861e183b920b539767308e6d07663972730c3bd076239829f8d2b705794fb62da80dd03f94fa61b0861323254f4620b8531104a160497fc8c5113d47a68f4842f083240d28f4d021083a406a57ac5a70b5633f2521ca43026a2bd28f1c56d1ead474e8e991e3170a04bc53751e3826e04c452a51d3946e2ab409a8ac2a39347242ad8acb08ee2b028e4cc2108ee310a16ac2a905a946b6325809d0b1e102a8a3c67b0bdd37de3cf881e9b3b034423d8679088d351604d8543081534a6048826095f31e643cf877693071ee438c48a98aae016a452c2050341228e10281a2901f1ed49b447d1882610f464747cf8b6616c46fd84f527d1178634b82aa89671ed410488a926fd128e1d991be801736641ac81ef03ea16c42da86171b3a52540058d3b1bde128c015812d1172072c6fd819701aa17846eb948d080e51b46b880811c06085c137843501622b8c56e84b30fc11786298841f15c505962d985b10ae2156c64f40d58b5e16cc2d88ae115f2155c57d400b9b3a00f491c8d9d279e37ec32e8dd7292a37bc2988d651b3213742838d53022a44e43e783af1bd2524469080270016175c25d88a504661f7c9f88d8a801736742838d531b324f3c6fd865d1bae52546f785310f9e37a4a488d21004e44e41d785e1022a13746b283591ad616c400586990c6e12ec40788a513061f7c20e8d28801736742838d531b324f3c6fd94951bde17846b28d6b00164f14701400b91ea19746eb853106b216c46a2841d1306203c34e865d1bae107408a85311a260d642d785b30b4a16c42da87cf193e32a46458de902ca0e1ca48887f1a422a2c01380d50112002a3e7c5b10b6a37da2f0cd9d292a37bc2838d53022a13749e78dfb0cba375c2988d651b3216c42da88a30fa2451c41284b70bbe17840b28e0322720ebc3e78de91bef10f46fb47cf8fba19746eb803d06b252446908049004e1f3c0358081011603a46b884418502031a0b2cd7f0cba375c2988d130b4a16c420e949707f210f422080891bd252446908a8b02ca059c9a08d8b05c62f3a8a3c1152865367630b8d9d1a5944be8ce8dd69a8b18c43198d451bad378635184da9b3b37846ce50c98c820a5a706c4a11bd136766cc83810c2e0f8c6da8db91a7e17d4017837110b61f1c43187df10b21f0c0178db90bea36646908d9d284a37a26c7c6a50da534a61198235278a34a49f88d8e9bef10446454de384a24e1a6dccdbf1b7236d42788e089b73378c26e8db89bc736fc2738db49bc308d46b24dd3804e4fc26dfc4dd241136a616793fa9b4344743eb4d978bd219c26c0c21704ca23fa6bcc7a703f60a626b9c7df10dd356e26f841728b1355e27f94789a9b0b8c15c4d458b6216d4049840c9a5b)))) (q (q (ReplayFast.packedGroup 6 0x89c3d195e71d3a57a2af5c07d2bd557a659694e32bd1579e17c95e72bd157ae8e08104abd31a0c5968b2108ee0824abd88cf121e2c343db8b2502a612cc9b495d729f612b435986b7164604b40978b2f1546165c10e80430a21579e113867d0d021e8caf2c15f05ee44fcaf1c3650d5e17baaf0c7990f46577e3168720abbb1ecc23b8a4d125a2c5aaedd57d26ce4bdc059493f927e17ba4a8c9510bdd254e4a985eea9cf1b743db94e70e0e0764489888f2491572e351852882ab1b940aa879f0f4622b442095caabb3572426083cf07a657642945237841204c491b9218abb307ac08655d782a612cc9b484e929f55756397817b0a6925562928954911711d4068888aaba70eb41f155d1895a1442ae7c2092a6e233c45687f70dba054c28e935702da0e1c013806aab9b2a845228a4f026e28caae5c51b263212b49ccc2a70d611e0e35186d48e133d6c9cc8e8a8e0b1c243c18704ab93130429255c78cfa19baae2c4c1227d570e1b4838320b157061c1909cab7f15bc58f53718f6a1adc19c95bf0aa615ac2b985590ade304c55f8c0f28b650dc60884ad26e156fe35b87b52b7d2d3e2b4856b169d56fe2dc95bd919e233448789050e061e1c8f855bb868a1de2adcc4351d9956de65d86bb173956d685b906507664232ad9c55103e214b2ad8c13504120544953488b82aa222aad7c72902f21d463a895ad90120682ad5c6bd171d541e395830e91170e0c372888aa0b752cc1d283a9001a016482d9507020956a63d8929aab4f1bfc85b554987025522ad2d1750a1d55be3d686b52add1d56055833d02621d52ad1c58f24b956460349590ab4344d4381559f815604bc3aa537b8dbe4dea3aac65b0af60694404875495e704bc579419d86021ed40ce55378f6a1702a91c4ad0a594aa695480f6a54f48dc2dd4ba782be0bda587c12f06764a9c2b988cf119a1fdc400816b03ba2292579c33b2a6d2ace0aa851a95532bcc5548ab295e704bc0988ba6955304d45794aa1961e2aa45504b0f825e04c458752c5aa4653ea0cec337041217044668801025e53ec96281dd01de06729bdc35326f556762478477137535ce024838f1ae601aa47dc62111f521b64369464ab3705443d9936726d61a34accc7f9122602ca492c3530dca24949c05597825e290aacac1e90a99222e4458446ab2715741f59060ab23054cabf916702e1563e3cc9244ab1b164428948b3a4a219ca457c36907d6417a3fdc15107061b9428e88af116622343fd924903b205c2ac5cf331e7a0ecc7ac55578912555aac4c621216d55fe0a9957eab0f07c417b558582a2520a3e2c06b0fb21f12ac1c54f0a9206248fd55818f6a55f2abfc3830dba1472abec209108955ee3db85c0aaf3157462055778b0e153a8f2cb29148e08245238b2916222c8459687b708ee2112088d1e5022155463109550a9eb0cdc565541d809253d4a0e5091a12239baabacc3d0c423002ab9c49d248555c624484770d062ff2ab7c5750ea955b65b2856f168555ae2418477168155a673b86871cf1559e09281fcaacb05443db929aaac711dc9b350f9a1f23ad475484191d5955863a687492021557e5b4865516895576aae8e690836387aaaec4191cc9556e84683b520c95566aac847309121a0c5aa55599672555e23b868316650e463008390aaab1064488544b831e061c26c4ea19cf2512c8684e9d82be0bd2709ce131d3a0eec7505553891226f2aa8c7b31259553e00b807eaa9b2c8459283831b395516aa28b3308f626da848d06b076a4242aa5c20b0b82446e88d80f6a8cb1804a325549911e111aaa3c32b06495516246847313753fae7ee8e3b076a3faa18cc1250631550e6d08722aa834344776843320ed544e0829513021154fe1b49078aa7b049c26c42318706188484e41d59cf241e41da9098834f195482541a5834a07540d341d788ce17420b9c7a7222e4d440fe929502fe08c4010416f82e6075c0b7553b83ba0682a9cc1290a1554de2b992a7232a069aa9ad227234a0a4aa99c00106dd270e532829d13862a7a5eec29d13c52de66278a9f853a27b24ebc187221d268e4d189c3932a0bfc18089c29347275c5c782fb134529965328b8f16f20bfc52f4a65953e0c0417e8a64953f2f7417d8a9ea027404c7ff86871ff920668478819054954c6026908eaa5f301c14e89dcaa5b024c063552b8cae19646315529982e31242358c24aa2b11ac62f54ff831e0ca2642cc850cb6317a8d5d1ab00e144de36f9137259528ae06f94fe902b17fc39188150c452836a798a0d145611ac50154f3984a11e462450f58f3e1e64a79483b8d761f2609a8f5c82fb545409a883a826731246128c4f0416034423c87b5088e4ca42e041119cee43d472b409983e6026414940658d6e1eb406885ad040e1c0c489890b0ff2223c0f393af11b605b40b8844502220224394812f026601940be87c886330c6415e551b8412546aa93c15125f5546e36f81510f6a546aa92c65901560fac76f551b8b82233c3fb8841121e546aa91c0272979546ea41816d05921c0a7a5d51b1e95548634184a0aa3f42dc34390b8aa3b3cdc72a8f66aa371a343448f649e973d343438f4aaa330834a8bc4a10219545609a86bb05b1544e10884a0aa231e643d18720aa1f1eb435b8702a3671b7c0a891b2aa1b1ed4a85c2090b81) (q (ReplayFast.packedGroup 6 0x486c8a351bd865e03b28a3c7b52bb5416e2608528961f03bc58747518af21d427b4c1471e2529263d68a489ecf1884aa64a49840a2922795c13106d23cca5b3c21125d200e403c951296cb05dc19791bc96bb051c7904b53841204d42b5949896a31e7c3cc85970d9a1dda2dec2090b792d0eacc816c967b3da434486871e9e3d9c24f8954966f15cc5264aa58c7619b2550d21b0e09254e3cf879912a5292619d8a4894a30bdc527d175227d2936100923d119e23343fb88012a7605b2524c5730d6e2916ade923c9467082409781a103ba4a9a403d389066a05dc40349558c0618ba4a9d5c70ef1253e1c995c8929319fc8a348af8f321e8c4574943840e5642457c62d0e3121b63d686b50e05111e489890b111e20f4223886d05c109161228b2a8e4748d40b5429f82be25549b7424592920a7c122867d0d021e643d187230d964e441208718888740dca629024848b252414f867d0d021a0c3cc8b3d04224bec12285cd0cde0ddc22183a51286253c2c38405115e293452795c314952546009801d0195253e4a88a4d1496254c5284943853e2cf412292fb1491110e97d83770cfa1a0434187a30886253c5248a4b24a20da45228147146604dc7994245853e2cf497d821101b6252433e86810d061e643d185cd06ee2d0c9288587080a2d441d28aa5115e250c36493910e32051c550824516673ccc79e83b51c5122be5ae8b53168a22bc5b34aa58cfa1a0c2028b33166a2cc45528b3702620fac0a38f3e96a3494497d879904220ddc33e866f0d021a0c3cf87a30a2a1a6c30e91eb0d461de49c88719028e2a8482d824504763ccc79e8e291df20ed44364b43a5f60ddc33e866f0d021a0c4a783a5163a25445a18b5107062c825a8d05906d22c7a5a1cb5116862d944a9c3830caa42624a8cb5d168a557ca9f494f8f3208442e692fb01b619f434086830f3e1e8c34d91eb0c3a1abc26586a30b424e4438c824504760414a6981c703620c9469449438cfa1a04341895112a617bc1c180131286253c974813106d23caa974c7a729292cf65238b230d062cf4a829545163e12941bb92e8a9fb0cec5514b5b9eb61a1c7ac4b3d92922c8c340867d0e461e643d1862d0e322c3436481350cda2cbc58f8655256a3d6a4a4c29f12922cf45ad8b2c96db1314a1b4b5b8d024bec317821129fa188433e866f0d061e6458f85cd21a216442c28655080a2db45ad83eb21552cf614f894925f654c459e8b630d0219f4317866f06ee2d341b4954d2aaf1a1c83c5531853e252497d83770d0218bca98862116462c7caa6c36920ed54c614f894929fb4bec58e54f98d061e8c8f593ab221d503e9d290f4a70718841b48f36a5f7127c03e91b49293252452352c5a0163f842198eb096330fac856494992922cb459286dd02a626d410387b3053e19f43cc94e3161a252c5919179154619bc09794030d661adc87a8b2e82ab243c0aa86b326d1252e09a86bb2b4125263418949164211ec4da4949853e19f434086830cea1e8c5908723162e2cb458886df02a20d4c8f289b5129625241838b0d00ca2cbc58f9251154603240538eb0962f089c0af913f12ab1abc17b429f853e2ca249fc0790439110e49f8693149d0a7e52387a30d061a0433e8443075e556458b80db053e0824abd88cf115a2c644aa85ed16424a0459293ab258a2a8c1069519221e02d425091baa58b1edc586924982a2082417d94fc92ab25442f7928106ca0d844aa4b19841255ec34187a3246e47ac46588871092233c4568b211622089c1828b1929a60bd41788b250492053c15382b1249253e458d81df0f0e0c5291bc01304390a7e5238b17129a47ac596868316421a0422183af01d2556433e87a3041254dc46788ad121e55fc5928b5923ca0a7a5acc227154e057ca5982f72bc64dba58bc6830f6e110c3d189b52706232c443954d162e291c58c8b1102a24bec5864b19844e0c1474e4b178d06110c34083af0952556431795891659110e2218b289627089c17b94d3056234a2553c0db044e470410e8105001e07ac94a82b105ed24d61138305048d110e2218a46906b4704084481b85f62c32391c94d0bdd1a4e260861d8a5214940ae83a88887110c30e87230d0655ac349472385f2578458e469384121edc33e868116220544a7d8b1d0f321e8c31686930e311a6e1b283610a491a4e4a68b0d0bde04d43658b228c3b089c1828b1d0c5a091c03d821c88871a0cab58b2d0d260824abd88cf121e579c58c91e50d0619d439182092af6233c4878841115a232c3db91e529f6169c588844306a655f436f951b0166520c25993692bae147446d861d2a62044c34a881b11f220d434d86c48d27579c34989350f6e1a0458995570c5e2cf4abe9367043e018c12349358cea1a0caf385150886036c34991e50f6e19f434087a300fa24d4233868d08ee04345ac8b1712a20834aee8151154e087c91b82472bb22d428f2d40f165924d659682092af6233c48786750d06579c28a84430e4703a414f4443965a2c4417f84428d27579c183463782a2566cabe8619a58a02ca14fc7b7053e2c448f288292b3602cc88e8722888708243db85a7165a2c8458886df2ac611dc1a981512af655f4a7d88cf119608544368047004e243c44388db1b3a110c03580b30e061a4c31b89350fae187430c8812abcf) (ReplayFast.packedGroup 6 0x544436890b121a20f49d7890529062fa4ab782a70306551a16ccc4b12aa0a7c602419d81a6091414e80670f3227a48bc8245053a27bc16c819d13bd0b6619c89c6833b091414e89ef0cae2a7c4f1956f123e20e435a89c7060204d416c40d3848a019c341879910121d5440c924512aa034c4be8c2718a62b3460c91eb0cae1ebc100833d015615ec4908923188a06745f640d38f32491455282450d021a0c3d180d312fe30a46058c1b23d6188432c8693187e08c61d295c081a71e649228aa5048a1a0434187a30cae1ae48f58693074a034c5628abd04622b0241ac56718251ae61af896512a21ae44b540d3867a195c3d9834f20aa18845bf80d317f5206655287a318962b244ba8c4d0f660cf48f58657159208046268c4b17160d3c180812f0d6e500c7ea8c39162e0c1a3aac80901b62a9412280670d061d5440c8c53159a30cc97d865716ce49ba40cc24500ce20243aa80db154a1a0c40c8acf186a4bec098895516ce2d6a40cc24500ce20243aa8aa5048a195c1a791d3028e1b647938b3d06721ad45c2475598962b246268c2f0f661ad43aa8c1490132a94122829d0f462a7ca9d89ef134e1ecc8f58657067a269c10089ef138e0d3c180812f0d6e3f54a018307162e279235cc6212a810ab63d682ac8c6f09147b2827523823a3a156c20102621ad49c4429f8c4243420cec585098a4e4a099c83705a9034e35b959e80cf019c53c806714ee019c0698955048a0a74ab8899502660c1c8ec8a690c424022099ca690c4225048f5868314da19f434087a3106a2d6417c94e714e1019e0338c4f01a61a0c0339347041225542db8681048a1e8c3db897d153e302461391eb01b6170446788ad02662f149408c3d033a0be415694b329f214ac0f5829f021608d451542ad8d061e8c06d82470452504c29581eb2a2d0676341934704121edc0998bc502a2036c2db929b29f6018ca8c8809159904ce341934712aa19f434087a3106a2a9c5ac82f900c652d461e406781a61a0c09982ad033a019c31b847108fa323a31bc6832a2a31aa033c0670c330bfc5e1406781d2019c5e682ff0c31067635c82ad0266034c4aa867d0d061e8c41a8637180e11c44c391eb047e067231bc0d312aa04cc41a82f90d720ab433e86810d061e8caac819d16b2018c9ab81531875019e5e182092a6e233c48787b526ce55f405980671031186630c8bcc855b04cc06989552ae21ae415682f905fe20d4ac48bb4855b1ae40698133041255c4a9b88cf121e03a44aa867d0d021a0c3d182ad108a562431b4845833a2d640319357216e054caba4835844e24fc12346378c6e2ed2156c7b50d0647ac4b28621055a02cca98895c8d73034c14fc5b72a4104ce06989550b6e1a0c12286750f46439c254952f2a8a56242db8b8d0602546c5e189eb184a089c4a1813318760e0414f4155807644b2069c15514ee05540698c4e8c330824a9b88cf121e1ed40a888450c324d9a16bd1071d35034e069807d02aa034caac82d708ce20d216bc2d714ca0c1c8a38bc285af1e8c553415582aa29e406995590f460b5c8ec86b9048a05543d1867d2ab2034c3418c2705ae2f1423b807d01b61e7c18388d3159a08340868105296e571c60c95a30cb2244c62248d3971e1edc92446b9848a05543d1955901a61a0c61382d708ee314c552865718a60824122879f060e47645c79505067230cc9b68fd5188a24dc1a743f18ae224c20aac3f123b20914aac80d301b60fc435c868314da11dc03e88d314c619f43cf830702aa28dc106810d020a52dcae38a6b2b461964539891387d63fda0aac7b7040a295436f87a30b82233c48781550e0629c435986bb14de572426092b51ff20f2428748d394f61e7c9b88a548d730fc43db80d301b6556434182090d72119c3468477177201f417f80b3021a244c0f4820d11a62b0491e92190aa647248c48c1c8d730fc48ec80d3048a0fc406d86b88c6f0824a9b88cf121e1edc31b49378b1a2db235cc2092a6e23344008307228e2dd4af5820d156a0cdc5ba8ab5146615c45db43f181a655643d182d780fa2a9a0cec0db021a04240f58b1281a7034c62780d314ee067406982d70b6e1a0c5e182ff141a451a0cec0d32ab229dc1138b8d06020672069c245153e091414e899501a6091414e82d70d0627844e78477070f0bfc8a340d3848a0a744ca8245053a556434186750f46089c06983858602271a16bc307048a2de43d19559044e0be434182450cea034c53b819d971a27ac10487b50b6e1a0c12286750f4604cca7983812a6e06744678acb121e0a7c61d95d726d230c4a6695c716a1034e3da8691075e0a744ca893713c2271c49c820908ee54dc46788cb115a20e4487888705ae279436e81530966573caeb80d285af57140af89e305ee1aec09a82a705ad034e28e936926ae53ec08a87d7070a0e1c35c80271136034c40987c109760fc42225559a46e47aa156c7b512da25044b88477041254dc36e82acaa8b09148f5953b92f60a7449d5531aa624dbc1b091eaaa630d948f5550584121ec42b5923d119e20e419c81350d7a0b62a62c2fb16212d4e3d88b52a3e30c1438e4809825e2e3a0d0c1a1101247c2a4cc5ad02a203b29c4c1510dbe5682974c1eb0a51459e8b3937e966f1ec40978b36a46b07dc086521b83ee042a8a3c2092a6e))) (q (ReplayFast.packedGroup 6 0x2576735895d1ff1423627e86b09f531a34a554f67801a4f7274dd42d057939f63cf87a32b6539b68008f0f05a23f2a6e5c2a9100d34363d68c4c99df3fb480483b31fc1320e3b79246989f0cbc5ef4c438f4e0484ab349d78316275a61ec21101ba12740854bcd887e5692439c2f304720bda1e2c87307892f1689f830696db156c60942dd82a20b725b3c6d50eed2d6630583ac96a340fc343903c967b106c79c4b178caa4db254fca9f0aa12c4e32a921e92a315c44a84b0996121a343438e6e961339b43448e7c95ff037422f4aa7971a2fac1978aca94871ed462449139226290a54fc54f098e168a54cc0d900c129368058687201129262fe914a948b00940138e8a946701240238f7c941b0c0452449e793ce28341e183b71cbd283673b83b9212d279e735908d077642da4f2d51f0d1a1a2486849e38ae2155c57f4987840a082451b497da092407c1e08e4892f350acaad8e6a92ef39ac83283c1216d25760b38f4692a7083405f810492a31edc526494ba48e12824a1c60b074924fe0f594f692730054006822d222e0182498c2c51f5124a66288acb066a2faa48fcfd71e120b247d04913ab2e04dc54c48dd9cc24682469c69b26f122060f5923490db29d41008ac8888f1a942234845850e0422416d09f20ca42c46ad90b4905354a44148c2308da3052414c4770906303240ccfad171d204e2bd8567195120162fc94d88eab1e7c3d185ed0d621324010472786520d32383c64308111ae606e84a0811f023c04681fc8d23010427e92388cb701641d4465385524c6231bc4e7122d187e0f492ea8c37142c28986a30da518661b2835f0a11111eaf1850e870725d44b5846b12d90b661e08e1c855b0bfc15642a583d6486a118c919274d06862b692a682fb1ca42b38179034105ce35b87b51489034e2b8924c80cf034c53b80d300ce1a043418245053a250453c8a75132a4bec8f5895514d218840be95c7281e05ca0beca6d14d218843d18aa514f6195c0b98693046229c20b9ca6b14d229bc1bb954c81a7034c16c81732b8e05f44bd940e82fb0e0c0be82d902e6571c069867d0d060ddc152897d196e33bc64191eb06d2111c2ca8af90d46444c65b8cdd1a1a1014ac944478d06320c67780db16122d9c79542a581a60e0c4aa817d05b205ccae3824506ee036c074867d0d0625e44bb897b1862305c60391eb0d22553430d861f054a20a44098653088e2d9c7958aca870705f4ac7817282fb034c62782d900ce3124122953b0e0e0914a9d91eb0c3219f434189eb1862081cae38c1701520e0c61d81530c6e09cc0be8b8c8c6f111c0648eee888f305c612859515f21a8c8898c43080a1ae21c1c9eb048a305c05495c72a7647ac3d19251162e2b2c0648bc3026215dc777815104e649b216cc24501a62a940b982d901d21a0434187990cea1e8c6278979184a25dc4bd8c510b5a47ac3d68691248a255460384470d26305c61d83a50cb61b74abf8383115a42746e588dd0c36187c39382a5105a178a223c799248a301c6188c1706ee196ca9f42d9848a034c0b98aa5088e0b6230cc3011719111e628879922f22b2c0648c17067a02ac32d834f1d8d0b6634180d3184a27ac0688c51048a54ec8f58c4f154a30c460b846f0cb6111c61d82d92a5e0ddc252836920d5111e4f582070f5a2e340a986dd070b0c044a542d9875e1a0c61286750f46145458b861917861b7c0a8844710d905ce06980671891034e3cc80d3070a05cc1088929070a05ccae3824525f60ddc16c8c33181230641b4865920f10b66069838502e64bec4aa9251048a1a0cae3837701b62d9c16c8755048a1a1c32c8abf026218da3aac75524de3d9c55e4755957e2fec09886211ec90b665ff8c0f0c4219648e98f6482e7034c12280670d0625d461191eb2b8e05cc9d28b5112a62be4564832b0aa6162c1008c41182a05e41f5865908da02ac0d18805086d05ceae38385048a019c4ba8c4b0d06308c06d80d30cfa1e7c60a865905b201f43aa820d020a02d48c680bb2b4605cc6208bc107d60bfc1838ff68eab30bc9388ac8870b034c122829d00ce54ec4f483850e0f571ca074385848a0a7454f953b23d6019c4f4868313c2034c33e89e3070a269c2ca95c715f21a8c88989e713be101432c86b98aba42ba1c2c245053a278ca9d91eb0f661a0c4f0867d0f3e1e643d182010262571c1c2877915f2161ca7589df13ce1014a924385870a1acc35293892806273c4f28227174d0a7e36e8153033b44d438340d3848a019c069819d0d720a7c3cc9178853f034c0ce824500ce1ae414f8c53186a306c97d895506ee3d9c605429f81a6067412280670d722a9432b92fb06ee0a7c6198c092a7e306214fc0d3033a091403386b90d062a9432b92fb06ee25543aa829f17fa3d9c60e429f954a25543aa8377053e47ac4b28f6712dd0a7e55289550eaa19f4341879f053e2ffc35a857510321624a1b86a321b120662028b1918051d5614f8bfa8d73083406d8aa50cfa1a0c3cf8c4b12ea308c62687b323d6195c35c8c1508da24dc62087290ac60fac3aa840521460414404c07d09411d563418c230b5a25d410680db0cea028405d80b502e62f041a986df11b6220421b46b98d06308c2d68c4b0f6625d410680db0f3e19d461782d900fa041405d80b5182a05cc5e086df05fe) (q (ReplayFast.packedGroup 6 0x37e2b13c5a90b4e589a911c4e506e2488cb15c5a90b561a5425a52ff9b660ef46fe40fd81fa4fb22bec5a90b561a54270857d25fe12d22bec5a90b4e1d1c270857cac53024c01056278e8e15f2b12c4251c01588e9f1961a811b0234049881eac4316b42d4863307e50e262d685ab0711587e04283f4ac3b00bc273836d2446586e2d485ab022a12da460c86511814f262d685a90b56169c6548c8b193e45dc2e5839303d6149a462c0490715227e2d485a7113e23149e4857c85571a7415543f98c660fe2abdc02500d537162ff804710b2371488e933ca5c3010c10e451daaf64b8428e56198f6e16fab0bc7490bee197ab0ac6c91291584e37687a885c31b6c3d182e1043e0a62a29c09d28a5583602f960cac2307b42315439802250e2b07cecd1daa0ecc776560d8c260ea2b05c6f30a55582695b82b8ac0f3d8479c84171e8556ae35a95aa8d4f1aac35387a8ac0b1bbc3d486ab0a59326e64e8b970d6e326ab01c0df052d5806350869f0f5157fe39b8328abfb462c39f864b064d483609f8141244916e63d8856b0d7a1cac90685b89b17362c0fe55fb8dd21b9c2f755f98cd217baafbc4ab262d57d613e9306abe7400c80684e51fc157c62c885c8abdf1bac38c55ed8dd657ae1c991972bd307dc231544fa89e44f41fb55e787260f92af1c6272325576e3db95daabc31ee43bb55dd89320e4c9a655db8416123c2e055d98d92260a038c6eb0a5501be2688550800301c4000806ea93710cca4d55d78f7a12642e455cf8c1e1ea2ae4d48f0c5d2d9e2f48b66ab8b4eb46054943a4b60a643418942ab871ef42e64b678e662d9a029c021244a014c14c4de18a26378428555c186622f92ad2d5a508b956f635184d2ab67179c31755ad8c0e18ba72cd52f136e396459d5105964644145c24bdd96462f746184b7996f22cb2ad3cb8d053a271a32dc5e70cb5222e33c888aab4b0eac02c881e86f301041bc55a38c8e1012ad0c6cf2b3f165c3bf559b949e453aaccc7950f3a1c62acbc79d0eb2260aa10c00b1bfd24063de85d090ab012434385f10bfa0eeca10472987d619e43d786550ac61ca4347890110aa223c29b81df08893b261b08ec8ab271edc3d88c509a23341c6888567160545462fb91508fdf00ac3f7554b8386552aa9fc7bb2a7d34363da8d0ca6af081c9ab505b8dde416a521c7b3148555de39a9576ab231bbcae453ab8dde4eaaac7c7bd248924de39c8936ab0b1cd4ad14e9d8dee3a72a5bc643296d4ea60ac93a8a68b0d149a248918b5a224276cc44f28253b2630585ee99af3b6466b8425085a104c764557faafe10942168ea8aaff3abc2198fdcaafb454c1b55575a0ea3bac20d90a8aae308442e7472384121c8aab7c43108463abaab5cb41169211dc5a550eb8c86101266bccd7082a109c8314cd79da6103c76f4471aad643ac66b8471191d55ae8758cb119af43ac23e846919ad559e0f8854caac7231442e555f8aca15c467351b1842212748d854d18f6e53442df41a1840a04c40d0555b885a104c76d55599ff238f41e19008aa5354a462f5215a45651528e1c04d238539a608a84e72429398e731840f084a39a2aa6c4251009451e2c59146aa9700e427c9232a8770044a1d46c58d2a1b12872d0e518b9551e33d918b15fd3ff67ee8e3b07823ff2aa2c46b18d554fe2c885cea07b40f47268e43077a391a81ed03d07860f0480e503da0460efc81e51ab921200a48d551a7805e13c48d350938d5e424aa92d4c10aa14e268f28a469f3b54947ce8c1509122fea7cec48308fe301264bc55b192d261e17f938890db261c436426b9dce40fc1358f9caa77049c26a55378f46182c30e8942a1cb439463f55318f4e54f27a9cf5309ca3cd2a94c47718a9478e09891e2aa4b305c603847d1891547e82686ff2091041e0f581f7020d545e094850eaa2b09440c18341064d14d639481790ace14d2999d5ad0ea5202606d92651012254a907c11f0d6133c6999920f19e12a7e0c48a9e85ab20e416a5191868e4642a82ce4101de3adaa6ac5592431203e3da94d5101d503ea0789eea9f31e642e885cd0b0e53de321844b08094d96a4181dd06213b762c5877681a7082c069491d9dba4d9448e84350862418aa79c5892481539e1988be081a7029c06954cda3a63c4aa55ceaf01de38eaa31c9ef0676271a032c3010dba054c0324b0f84122c3a112c04d04492c3e5878af2a4af15e492b542b895a44faa07c9a7066a27628dec12f02a20bfc1548177237a56143c59463107d08c61188312a80707ac2e653dd8b221dea9d3c32f06622b3a9bcc58924b94dc67e28fd508323f225f6c33117d905f619d817c906b20d460d536d895e3d429b4c5910ef94d5e10089a6a68f1b647ae52eb840204bc6e552a79ff2569c85d52818c7619aa938cb9105fa2f1a937c20b2a6d49b63cf8799050e0a0c3bc4beb86622faa3a7c9050e9d47268e489eaa237446c2df524d87264c9286cd0d914d1424e09484d8a0db161c3bb49ed938e27b4180899483c70c040f14e71a0da424c1da8e70a46b123c2428c16872301341c8521b806201fa90cc7b128f1078e3da806909164a740f1954aa393120c4ef514789b6143a4a7c7a3129e252289ad0652172106484f512d823e1422883d1752952142a86cc30116fd42be72480ef1d81427676a83bb1dd9) (ReplayFast.packedGroup 6 0x16b46678a1b2c7e230a50dc5270a4a07dc3d18462892325546fe440185fe44da1fad5f11436289c0018e0708ce100426e8cbf13e612441c9839f0c5e0fd24f9c9010dd64ba2200c5ad0b52308467a8467144e14a40f585d10f3224040fb869b0a4a286c0018e070b520e4c1cf881f13e618bc6f9962b0f9a217c9e68e0f187a100488c802319a244e49e591b099a3000c66891b91b7530f68c58c3c99eb289c23387970ba207ac29392430b5233d250dc4671c0e16a463387bb2486286c65f8cf599ea0e4c4f94cf58b5a57a250dc5a90b56286c64f848719e9289e51395f18b5616a461b4c678f7657c2513ca2708ce584463385ad072657a62d48c2098cf16b42d48c670ba21e5c3cc962f0a55319e2d685a918cd32fe2d685a9197e319e0f581ed0a561e8c6334cbf920217443cb87990f7614acaf48cbeac5f07dc633c4631841289e51396112c5e0d9400185ad0b5216ac23390fb0f321ef43dd89f319a231c46338c7918fa316c260846108c619541cf862f0bde18fc7074cd18b5a16a423396310c5e181c2318c8b08fe3342b18c0031bf943eeb0884670b52490c4f94a278b52119c70396112c5e43ec4f9ca2718f227cc62d4a27ac62289c23f89feac6312042468caaa1f7169492182110f321ef43dd85cb024e32fc2d084d509b2118423185e90a4243ec0fe4cbf8b5a16a42488cbeac5f16b42d4962f2c62319c62d80dd13e7121c4f956318b5a16a423f848d191603744ff562f8b5a16a46688c79195603742408a26ac23169c2d488c30b4e16a42d68ccf08ce58fc9a655e781ba2894989c4811951353e9898daf09e2353a989c4e526250fd626e83f4a7c7117422f87a327c307dc29653c9890e3282989c4e91a914c2e22e845f0f3e4c2a977c5490a961e7c9895285831e4a120a2c5a70b5a2bbc26e8a931a6a04c46d38d49082a051401c8d309bbb37742078dbaa447284c73ec48719c9370e6528ca70d6a3252248c5ad0b5212426b3c4131b7934d621184e5084e103c2788dd91a6a352caa58dd099ab39f422e473d8e721cf42f741e589e213bc6db419d8f1e076c0f287850339334e06e846299230124b1593e307152d162fd9222929f288c35a8a20918731dc44bcca908fe341a44ac09b0815224e3d184550a5921de06e8ea28afb003c6b344978c0a1bbc2f7449599261ad4648449199a61ad466a43f59be60ddc2728dba86ff1ad466d40039c0e000c5a286850c2e16b42d3846707ea225443b84970afa37e41bf838910d2225c248842d092a36ca1bfcda51b8613d41bf8377006e0f922bec8950d0a16b42d384290922224c3e1894f1b8d125e1fa88951c0e000c5a28db30afa125c6fc4895876e371a1face0700062d141fa8db3112a37e42bec4290afa37b244ac3f5092e0ebc1e19638892f000c3428e070b5a169c43b8ded1baa48fc6a884e92c56227444d88951206124424b9151085a03a46cd8d39038e226601e809301890fd67038003168a36cc1fa8429085a37e424ac8991a710fd69778e0700062d146d983f51a7212546fc889989ea438224ace0700062d146d9803d0d0a16b42d393c91186225424883af06f50fd69778e0700062d146d986850b5a169c1fa8d1f27c2137427a8df92c4e230c44a80f309290fd67038003168a36cc34283c307ea21dc44c8dd50086231c9e48df909ea0dfa9e4d1e72c4d4bbe7038003168a1a446d94b458d0a17cc1de84252c6221dc44988950f86216c4a7914306d646e448484e5004600b469c8dd506c6024c6e38d511a3e37b408f80550041030e01d80c2968316b42d4962e929f0edc1c443f58b5a169c1e183f4800738040018492913f039401046398f7a1722249d3c51a71000eb1d80031c02185c70385ad0b4e119c44f804324120dec26e83e50c7237e468f842b168a03c427e84931bda58cc4494639a412137470384f51bda58ac44e88950c71227e1af8e07006e4f2c91c83cd09ba227c4a78df909ea371c5a08dec929f16b42d485ab0b4e119c2a9842b0a1a4bbc6458c9f1952253cb0885caa5df16b42d585a7098a12fc6508c890b962524b08489f806e48e426e8e0708ce48fc27e8df908564f24977889f2c5637b2977c63d0c7e15225a2c35f1c0e16b42d584670aa610ac5a2837723ce3254af38c86a3cf13bc6a84b458b5a16a42d585a70a1a2d148f38ca11912327c2e48395098a4c54930c63f0bdd479e2d685a9072612fc6454b458b5216ac5a24b4187124f8cb1543f581e2124a001d63b1b66380400183f5084e2d021fac3f5005a2d061438d3887eb381c2f985ad0b4e0dbc42d868d112a1242052c02d2c3e21d41b740038006103cb2040038c2e381c2d685ab0b4e119c5a086730006124c074866f2b8e18fc1fa80c91a7202948f38add25de2b821fac5a90b4e4984ac28ca8800717cc2d685a911262254432885b06de000c1fa96418cde18fc6ea46398b5a169c34680f3092d0fee2d685a9011618e41fd563f8b5a16a42d585a719e60e4c667563d8bca19bab1dc3af077a0f0c6d99639a796347ab1bc7bb0b912306b1088c12c4d21de2d685a708265884248889510ed58d63de95eea5bf10b469c4b4598b212fc62d4b418b5a16ac5a28b3125be2d02b19c89b2c5558c62d685a7084a1a14248562f90d21f0c43c885907ea000c1b7561f8b5a16a4b0f562d89d6))))) (q (q (q (ReplayFast.packedGroup 6 0x30320a2ce0707ea041c233819d0b9205142304495900e125424388f6828b14ec313923f02891ad66618a07090e321a0cec46707ea041c00187970e2e06742d68c1d0b5a041c3dd819d185216b470381070f7a067435a8c2691ef337c35a8cdc913f104c2128da6900f284435a8a0e8e2f16148e681eb0b9506762338003033a18663cc87972bd5067623383f500061e5c34d8403020e1ef40ce44038bce0e7c89b419d8c5e58c2001c1070b5a16ac20180030f321ef43dd8ccb1a0a340465284870caa23dc510400388ce041c2d685ab2486227c08383f508ce17242c292430b56000c5098e7d1929000e08384670ba207b41fa85c90b0a000c703819d0e2d118669a8d671b4d06761bb819d1bfa0f2c22f43f38b56288c1f98ca68807041c1fa8e070b5a16ac23388070c321ad420185c90ba2161c0f68ccd129e207a201ce070c321ad4403810707ea16b42d587bb199a329c2018461129f0674313461988ce041c1fa85ad0b56186465e85850b96084444fccc91412121c6444619900e041c1fa85ab08ce227c2c28c670c321724a1985cb262a07a40f6821107fa4f348c48463129e27f465185ef091a0e5462c494f8b56253c240848724c631d24a7c5ab1446287c4d586550af6382a47bc461279a380244fc5ab1855201e37d810707ea381c2d584670f32172492185870b0a370c91184038df61ad44a783f3890e340a083c3f51c0e119c08383f308061c5e313912888070fcc0838f9d07ea381c2d585a708ce100c44f836107260e5c1ca8ce30e7a14242878a270aa6162c2c6812d19fe328457d88f707fa0ffc22a85ef0e2e1ac4afd898519f91c5e2d385ab153604b43c585a503c2076c3c282a7023a201c0108bf9006600e4158915d17562f6435b833b05f62bd499987172afd23de2d585a703b64a1440f8bf90f4625249cc8806913f119c9a6810688070fcc0838f9d07ea16942d585a708ce0d9444f83df0806338c26384c51292117423183ff0a8e14ec0f692f10a25227e1b281071f3a0fd42d585a708ce0e4c1ca8ce3098a17bc1fe912887e7041c7ce83f50b56169c233835f07e623dc44f8393072e338c26384c506ea00844a483ff01c2207a44fc35f0b56169c2018ce3098e13141ba84f512924c2c23183ff113d23de1f98f9d075e000c70385ad0b5623dc6fe83cb1a3e37b46488dc6930b1adc5d548f787b237f21f9c3f31c0e0fd4083819d06be3e7400184671bfa0f2c22e8aff08be1e8c47b81f7232e16ac2d393c919f523de2d585a7143a0e4c201c4cb226d0fce70383f5020e06742338145247e4bba0cec4dd247201048f38df90a7605166a884e91bd9041e7ce96310c5605147ce9631079616b42d3800307ea16ac6638985033a041c1d785a90e7a100c26585ef0c62371c68f8dd500920e2c434887907e60fec2098d6f0c823802201c55103e2100c2934107828a16b42d389850b56331c7ce83f50006041c66083752372100e1e58dfc87a706240104107800637f40a284dd0b5a169c4c285ab198e3e741fa8e07020e18ac9f583d2820f3e740a283cb09ba48ec0ce85ad0b4e16ac66384670a4e041c5058d1f01e234e21e9c4cd099614ec2f78403004201048f38df8828b06742d385ad1f3a0fd4703846707ce0f7c30383d319820514313cdb309ca13ac6f6853b1bf105162d685a71c0e0fd40ce8f9d08ce0f9c1ef860707a633045eb8e0711ee16b42d383f5033a3e7423383e707be181c2d58cc707a633048f38df90c4e13340a248f78b5a169c7ce819d08ce0f7c1f386070b56331c1fa8627099a381c1e988f7001e2e7c66d958502952e7e2d685a7173e33025ebccdb173f1af45cf48f78b56169c2d68cc707ea189c26689851f3a067423383df073600fc01046278b5a169c70383f5033a3e7423383e707be181c2d58cc707a633044c2873d0aa207c429486eb2b210f4e2d385ad130a1cf42d58cc703b64c1425f85090a1e516c5eb85530b1604b45778cdb07a64a145fb880705522e7a1e9c5ad0b4e162c66d89850e7a16ac663945b15de04b42a9930517ae12fc0ed86670a860f4c20485e90c4e00445cf82bb0652372c5fb46278b5a169c4c285ab198e446429486eb173e1adc66c43d38b4e16b44c2873d0b56331ca2d81e5801e23da0cec5ad0b4e26142d58cc71f3a0fd4001939d033a12fc2878033191a46e41e98dbb1bba10942138e0f280235020cece0700060fd47ce939d0b5a169c4c285ab198e16946608dfd29ba4ba40ce85270a4a353c0f881eb02b2125c2a8840325e106767ce807b1c0e0fd47ce85ad0b4e3304001939d08ce0f7497485ab198e4c945eb84cb130a58440f89119152658940f2854f080617bc3138cd905fe0672974c5ad0b4e261439a873d19b6189c97456258b56169c2d68cc71982381c1fa8f9d273a119c1ee84cd0a76051466d86b50c5a33620a2c3f51c0e16b42d3858f028a3232b08ce070b56169c2d68cc700e2564666c86bb173d4e762d685a7130a16ac66383cd006e46e491c52e98d6a33628dcc4bf2b224d6c293879d0de607c488c85ef080615428d8c9f518fe121c62e51379292117423183fd03ee582c2f74df79b660ec46e34df39b660efc68f4cf583e207dc6fb855099a34e742944cbfac4a36ca61ec3fd0bdd289e0f984570aa10fd62d383f50b52119c51385ab19e6) (ReplayFast.packedGroup 6 0x2ff20cec1450b5a16ac60f4107828a16b42d58107183e000c34f845508ce1c5c001869f0d461a842f4846708aa1c0c0a285ad13e614a40f88551231a501c1e98c0c820f119c2d585ad0006051422a869b06ca116c0f487030e7a17bc0838585097e067424a8c888e071eec2c385c8820f119c2d585ad0006051422a869b0b4a1b443de85c90a763034083863b0f521bac60f469b88b607a4230867b0b0a1b444f98c1e8cf715343ca85c888c3161c0a6445b8ba2172c48087650b0a1b421e9c46108b636f20c6c18d07a5189e01896288c33169c2d68c228a5b17a436b4491828a37cc97f94dd1bed118621684251a61115e96f8e0088ab16b42d381451845100e3b8866a833b1cf422f854e828b06743cb84610d36119c30c845708aa05143cc85a7080617bc1fe881f01ba28048d844618b56115c2d3898b08aa05140ce879908ce328467d848708fe287463980dd2735115e2d58457182211540ce87bb0f2a000c23384610b0a4c542e583fd03d219ac2a684fb092911860ce87bb0f7a260222cd3ff1c01115e0018145033a1eec3de846708aa1e5c38b86d088ab06742d485ab0b4e119c22a8cf308ae186463b445788aa16a42d3889688ab000c0a2819d0f76115437d86d288ab067422b819d08aa1e642d485a708ce3424af688c288af16a43de8c4488ab16a42d585a719e61ef467b42ad8422172a0ebca7305fe2efa0a2c14503ae57c2152c6211bf9075e0ce82a50f761ef40a280030d46179c3cc879708ce075c1c98529227e18bc0f581f70b96207c2a982ad08aa0ddc97f445580061acc3c7878b0b521e1463d8c7918fa2f2c54082ff0e0637f448686850e9d0ab62f3862f0bd2000c2d484670a020c1c8ec92ff18b619ac8c5957f1b190a962d381450b52119c0ce87970f32000c35185ab19e6075c1c98c770bd232a42408a2501ba207c8c5879708ce0a94294414580061a8c0ce87990f2a119c22b814527261534a1b81e903e20ab44038455033a1e5400186a3028a15340f887970b56169c2948ca088ab0674233879500061a8c0a2854d03d2172a156c4670b96000c36685ab0b4e416c67f8ca115f62eac2bd833b069a367a0a2c19d000617a42d381450b0a1414280858d055a2b945468b9b025e3542156c0030eca19ac65f4145833a000c3b28145055a115222bc45d144e207a22ac5ab0b4e33ec67f85e9194219ac4a742ad833a000c3b287bd0db105160ce80030eca1a8c2f387990f2a1e5c23381d70726289c40f8377227e11543de8589279a18bc97f82ad18ae051463742ad86ee4bfc70082ad084a36ca22ac00306ee1d942f685e90bce1e643ca85a50b4e1b648d7913b25fe31fc640894f18b9075e9f08462833b000c233819d03ae26ac22b84590d461a7c22a93e30726118467a852888c3000c2d485a50b4e339c63b85010d96580497f86170921115600184590d4626ac2d284672c02115450d445988ce26ac22c852d0b4a1182296c36506c60d8466a44619292100c89b873d0bde0ff440f86270f51116622b89ab03ae067400185a90b4a169c233898d19ce13dc2808a1b07260e7c63b92ff129217bc22c879d0dd6572222cc52903ee207c32387a888af075c22b85a90b4e310222bc9ab0006119c22b92ef26161a8c28f84590a5a207a22cc67b1d91115e4d580030b4a118422c84572c02227a230c3fd1356000c233846111261a8450848938b4a000c4d5889308ce11841fe8a1186c617ba449c6a30a9a07c4449960094171cf42f783fd0a9d26ae1fa81d7a50e075c4d585852be126ae0eb819d0b563254672847f090e31b49228a12828b051470049858d421a8ca1b49818db2000a2bcc18f250a135c2bc494f8caa380235ac18f0af31d0419243f39bea139c6de419d87e606741fac5ab0b4e30e21f9c19d0b5216ac23385c924be490c61b819d0b56161c1f98a71033a000c3c581e103b61e142d58ac50d6615e419d8b86833b119c1fa81ed03ee03740ce86b50ba216a42d38a251a1224f49898c76927b1bac8cb46b5833a0fd40fb84dd000616a42d386fb03ae1ad463b92ad232d23de1ee93b107c91ad60ce83f503ae16a42d395e683af0fd40f681d688b7109c6a142ad98c62f2453e8ad1055a31820cec3f508b614b435a84670c4e11741fe86f3033a000a44fc36308ce44da403cdf9084610ac6d9923b1a711ad622d846707ea14b450d86278f3a147c513452d83ee169423387a90a5a0d841cf873c8a5b14b42a2845c88b70fd40fb87a308b614aa24ac4951b6e109470545798af24c3c92b4495884610a46de44618cfe0e7c23143f58d060fd42338463072643ea22fc36324c10fd600185a508ce1a0c40f846306c60ff41cf96010bdd06761b19418828b10943428dba820f227c6ef840f1b79000e2338e0707ea041c001819d0ba207ac0f6814508c2253c40f845f0f4619fc33d83610a52132c2f74461828a041c233819d0ba207b40f583f50b92161492180030b4a189c23089810929189e49e8495880612543d18949099614a224ac73d0f52207c3778c3c88c305140838467033a0fd42e485850006121c24095dd18dd051608383f508ce06742e48585248616b435a810708ce06742e881eb07ea17242c285872486000c70385ad0b4a125437580710e3227cc29e87a92502189c0a284608c4f0f2c1bb44618b5a)) (q (ReplayFast.packedGroup 6 0x25cc491858b12de2d944ad4ecb81b617b400f825106860a4c90e8971844e0aea394c72912e249444ba4971a5de0f844b692370e5225ec33c896b24ca119c3db89708e5326041f08ecb12e625fc4bd87af25de25b433c923701b64a944af926508ce02fc1af836106c634cc2a9896b0caa0fac39481d92116418c4ba83b3093e2592765c3e1246e4bbc95d88089a670d7c1b1891d12d520360a88353101a4ce258cc7a3052905ce104817292831064850493b803a17ac3cf873704c20a5a491c36306ca51721f0c97b12760a744a692ef12da19e423d80d106be0d841b1896b124625d4253820b0f6e25044b8897f130219542b7921919ae41aca6880a10c2e446c03183b507c225924b8d2ef12da0d9488992d112e6257c2ab81d892831edc49d820b12d619e423d80d1003a0d7c009836106c625140628571014e335c88d94791d96193c03183b529a24e544b2492392d624ec4b6897b003a004c1b1836525fe248c9288945018a25044b987350b0e15224a0c93b014e19e423d80d106c20d8c1b283eb02f234cc4488941029e054c2938970924725ac4b6897b12fe26043d78655163225ac49d801d00260d8c1b28945018a15ec05389231dbe257c1f592f0963325ec32a896d06c64aec58c8972a577162495d52ff840e2502977c68325dd4bc69428972a5df0d841b180e708c94ba60f881eb03994b7e860907509ca433a96ec4e71ead4aee0c2931c8f03039c3c052ada78a0742943c43f22ea04940a652638d56134a930d1750a51497e98d94130531495e3b4875d0f5108c619a8230a4771124a2a52238d4e1362859d065217613c47a34f4f9e9e139c859521f8ae6081490f51e78f7a1c82307c60f0dd64f5a8e2c2111201470e1b08399283231fa8dcc63b0c7a1ea28d8c15105fe4daa8cfc6f72bc9465e35186d6a19347ac86485ee94832aa4520813714bd44de3ca86b0a1f71d8c3b48512a1df1bb486dc7b90e41423e31d864124a5420e4df94db16dd3b2698d87071d9141a62e585c903da1e6414b4ed18d062d62764c667052939f63de925e9bef2f0c53b82fb171937ce2618ddd82b231fa6e5c7210f721b5a6e1c6c90bdd3636a7790d09acf1e5c294410b8422042a6a7ca7b0662299a6a0d31b0ccd34d69d38bf706762fba5a8d0ef16a13416261850e9a071e7c14a4d0184f208721b5c36b0bfe4be267fc60f0dd60eb267ec26304390936134824c99f7109c016836e849b18d484780070499287650e8ef5143a3b9450e84251da133d6abe866299cb168c2cf8cdf8a76143a66dd35f0b452a7e54f859e99ab1414a804c2388de308a415c5e9105533460fb8298999b00bc1b74ccb8c7e3fca664cff9084a402a65fc3610732056429484cf0bdd02566d8809505311f860168083015a1f843f488a110c609342ea836e994f1dbc9e64ca58ede19aa64ec7bd19371bac3904c9581b60a62648c03500fd32063db8b8c98ff1bac294472988da1ca263ec3d32bdd31ee22294090a3530f632a8b80974f1bdc5d3482b84aa47b21c7d45f071d208e27b8c3c85431a1c13a94a3104620ac15046a1804a1a8263cc6470a82102a63ac4492c1931bea29922f080d31b604b844d080d318e2c4814698b71504ad14c598a060de262bc44906f6003400793e70751310622483a8987b1a8c29d84d8986f089c14c48fb85fe23ea612d0cb0d0e4332610d1c50da5307e14292e097f314049044bf7955a4e9c55d4bd98a76481a5ebc2a91f412f2ea109600917716cc95d45378aee2d920ecc3eb0e5e05ec9488537117607644468444977f057c37b822705ed2eae0c484c70a952e7e2809238962f08340e64aff809218040358da126792bd61a981511015229e2418b1689e748f427988a711992b462ab83eb0a6f16fc96e853681a712140694ac58bea0f04a0a4a9b8bce1b5a248c33109212a0607386a72a79289e37687209447326cad595b6944325ac0104a1f885610a476942ab822e0aaa50eca1d084e10cc85f4a1da10610b48344a1b8c7e102a509ca6b176e0bec5c04a118c5217ba32bc6571955227e212889e93e717e42fa85fb21b526ae7f0900309ce3c4a4c6d19f085a1094766498b9316556c84f84211dc1262e85c8eef082a42b2234c469184926062f5866a929f1794317490d8dda0bca461d2cd0391205e40b8222915703bc05646238bfe188a44fc3671256109c2118ef2912f2214019814891273d6c83c84e72189201e31a86648f1f2b7c64e857319311c5e021837a8e0708548e146a181de215234dc48316a919ee98089088b8f120cb0c45a5a01a400c27284e91fc248fc78944bb822a13a434a84ba892b00f4062449185fa0aa436f872b0922242ca874491907a21249b242d585aa213222dc55f124d115e375852488ab22dc45543d38d9617ba0cec6810f51051610680bf039d041e30383a4800711540018467020e06740a287030b9617240f487bd0cf61a8c27d86d0828b05142d685ab183e000c0838455033a161491c800f028a119c1e985d108b61e5c3ca85e90d46102466843d3820e000c22a819d0b0a48e40078377279e0d7c0a285ad0b4a07a40f585c724220f4c22b8c0c87a71cf4a2a85510d464ffc2f786eb0c761ea2083c1450b5a16a40838c20833b16b40a295e8820f119c22a84910006041c2f3845b03d605142d6819d2422) (q (ReplayFast.packedGroup 6 0x15746eb85af0b6a08642b084a107ae348210cc3810aba375c20f84111bfe018c10c94211a5a0fbc69b87d987ca44e21f7c027077601242d785b5094e03a4a5d42199a5a37fc1dd80490aba375c20f84110aa6009c096835b1ad616bc2da8de91a76382425390e10be603a428694891afe01ac10c869702261f5c3ec88d907de1f022aed46d0ab9422e02380491b3115862088de88abb16c42da919d1c0610d469d41658b5e16c40b28af115ca157457e41658b5e16c42b0908b193103560b280d4a74f16bc3dd873712752a0634185b515014e963d8929ca74747ac97f4ab38dca2aca377c6ef02b2149a9cec7151b1d4e6e375871ca733123c4075395974e0c1a9c7c4bf0a4d415e39c84d1286d017602e9056a6d7063c3a0939309ae0c929b2d2cd03950b5616a917a81cb0394010535f818202e488c444181221102377c525264a1bbc15d535d9cf241e41df90b8a6831824303806100414cf601c811b0352050a999c7350ef14c7e55a8a3715920e1c566531d8f5e195499b53158f461e6438d53138b0a17340f591cca61f0d1c0e8530b8c121c4489d96010c9217ba864c27925c124ee30595ce88ab115449d4013802643226e1c0131b854c0600995f8a5ff004c98f482b802620aa63ec01318f928460098a1087a7004c1e946278026189a505c01314151cf6009873c892f004c24b418d80260632461c0131185014e0098052a41b004c90652cf80264b3a966c01325994bd600995e2a5e3004cafd528b80264a2a977c0132c294b5e00992d693af004c4eb52d380264b4a49cc013127125260098948a577004c97a52af80265092955c0132749442e009910aa553004c9c7528380264e8a8bec01322f947ae00991eaa4cf004c94151ed802647b202bc01300ad46de00991b6a35f004c8d75199802646620e9c01303a5464e0099192a22f004c88b51158026445288cc0132231443e009910e8043004c01045ef802617ba875c33122f524be3338c6f21d6580a35fc013227619241e94087925e021c35f52378682050a912c14d069917b62fc85eca4430d0c955489f88ce227a052c41b01493b7639a8edc8d271b9c349406f831201ba8fcc6e72bb1315e1e48c569b57000c6d54deb800637aa6f2c0031bc9379e0018de6a3d3004c912404b8b52012a8d9c3532365446e105911aa37b0cbc8de44478bce111a2b3c5672b5d398e1b38e62a1cb11c487251a1aa8e334a46ec6f111b92cde19d8b368d27179c3494af384022bca492c5ab124935ce1dd8d72a14f0d4c9a050a18de24682845c5772abd42269179534a0c70c04a8d506181ba207a802c7bb255d3fbe01693c2924f1cac2b183eb24cd115622a892688b71b9422d4fd98cfa0a6a7ccc4dd247226aa78fc20f0b26072a76fc6830e0d3b2e00986cf0f3a578c4c14e678386024c93d426984d250f271cc3cd0e2d34ce27684e7200926e62478483137133263748614986f07b40f981cb039a03041a54b6590fa2472381c6010e052b4619a8b9094433afc81d81971e3d266e1028571090a029c88d49818aa2152c39a85a292ff121c236899a92f7004c36593a292eb17ec1b8497387763f624b8ce39076638fa4b7c3b507823fba49dc6e5127525b6316824692d71e7c3bd49658f7a577a4afc6ed05e9089601482248b7b1b7c2de495ba1fa3aca4a6c79d0ef516f617f85bc88b724ec22a845a928b47a481b9025082e4142200c7b30c42100249dc4af156524ce10494fa924717d425185fd23f1248610680bf29bd204606d8c368e9f1d3c466472d81ba1192394c4770cf2534234cc6ed2721196637682f08bdb0ec421e8cfb10ea0fda2f5d02b0766412229bd5b507620ef484b44bd8b5616a425e43e1890a082c954438399923f821b0d35d06c2417c2108ecc86cb167c942834c86c755d41b1905f083e3b321b0c41906c10d8e20b84311db50d862198eda86bf18cc20c866086ab143c3b9850a8497395c73284191cf10896a6b806c83b31e743ca871c834f1804112401fa44241ec7ae84e7218d007638d80198f3a1de2009c95b0e5207641b28363034e4a144b9894512fe0cec977896d003e006400e801312f6248451041a78e5207644a2897f06760d340ec897f12d626040d3897a83b325ec0ec8973124625ac1b183650b1625bc2a9928512be1ca44a2893b12ea08142e388cd100214dc4ad41d992f64bbc4b6896b12760e0c32c824b0eea1d74394894512ea156c1f080db0bda007c2f586790f6e19bc0ec895f04a248144b8829284971ca44a28179127625d42ad82050cb2193c977896d126617ac1aa835f06c20d8c1b2896b07060fac83090a7211225ec33786790f6e098ca6881d915a217d42fe895f0d321cb412888111f32209c125493b87c21eec10885cd25de25b41f0896b127625cc1f587bb12c91966394894525de25b41f086590f7625ac49d897307d615944a689658b2225bc922896b06be0d8c4b2836920bd25361af836106c634ccab89061211203fc24f8e67076a259249dc58712451966394894525de25b41f080db003a004c1b1836516ca25344b580cb01563b2c4bd86591dbe0fac4b9893b00fa5492765c36306be25ac00e80130e522d940658cd725de12825b2c01f003200740098a2112ea1ca44a28571040a0f84765895f25de25b423585bb119a200446588b52522) (ReplayFast.packedGroup 6 0x19742f74da38bea52c26ccc5f5102933ee2fa92f919f536462458b8a935358f431749a5a1b230224cec11d0041264e27d9196931f26744d28993026e263a4d2c131026a26924cec99d139604bc4d44d8b8f7236168c987769aff06342a64d7b853a2e326bcc09f0041152639e85489ae304840b04d6b92be0bd46b2c6050c5d34b610a8d2c9abf091414c4d5d82560c9c15c4d53824207e230ec6eb0c3934fe1e981f48bc3178415d4d3b8c8e103269bc73d0a9d34b6319835b0bee1a548af915a9a5745d492c94708317062c690c1870041346672483b52055344e27d837699d70c1498345b3841a16ca5ebc2fb17ad321612e818b25460a5a59fc7bb25252c0628f853d0a7e07ec0058ed8956311249134a2984f6470250ac4f928e524ee27b95bc8d3711b434d48e98bf646fa46cc505277922f62948159029122e645c88bd1eaa13ac79848bd89be138479d48b99ea63d8a44bc62d28c122164428b3f16752216a958c8490b7102420386470a990176ad986d08017002c02e483180164c2a3f8c00b12751afe00586be8fa3002cb0447cf801646e23d4c00b24451e9e0059256833b002c0ce47a58016225a3cdc00b2a751b1600596048d87002c9f846a780165722047c00b011d1a5e00586a68cbb002cb0046258016584a308c00b29291836005948e8bc3002c95b45b580164d2a2d9c00b26a116c6005917c824f002c09345af80164ae22b0c00b23951576005860c80af002c02b455b801646da21ec00b22750db6005913083fb002c44241fb80161ea20fcc00b03f907d6978871c83df002c0d4913082e3002c02e83a881ab17cc36188e90c49012e5808ab080171574696800b02e210f4017804b06da450c27380d51bf638243088dee809710f402584270f4d002e005824310b61f1c0b8804b087a37fc6b585f5283d012e0258171887a0d9c2da85b300160ebca348dc91a7e090c6ff404b887a002c2ad81fb03f207bc0fa865d1bd20f441ed8dc91bfe35ac2fa804b1bde34b473484e70946216442d911d0f8e05c4a10823f1b1647bc17f81a682e3382421e84e50bea128c431885f0fe223e4362404b8cba002c6f483db1bfe0f446e48d13087a018c2ad80d51bf616bc2d985b1095a18446bd94891c12354c6bf802f09e2128c2b0869710b2218c42f91a710621fc447c86ff0096178445e936702a20804679916702e11b1621e84f1005e04b41b3855b01aa37ec2d785b1095a4504362850f1bb5158621e80d51bf61844a448e090ac235fa32ec5af0b6a383221ecdb5142a37a43cd88b90f4a36d4005865d27661c646ff85b50b6251aca498dc91bae10f411f868d1abe337232ecdb500164ecc6ff8d6b142a524c45c80d50b6216d43e78e091b9237bc7018de906b21a5434287d11bae523432e84051ae234ec318826f11b1285600585af0b6a0f5c25048d999d623bca2848b991b236d23d3cd3b0b6216d4207912e8ac317ec2b0400b8f4e4f2400587a70ab607e43cd87a50e3a2e3c8ec8d5f05ea08dc6ff400b801615746ff4637846e0a62005c7a70c2e34b431b8a290f4e185c696863701aa37ec00588b91b09002e3d386171a5a18dc68c8a150c2e002c6964d19875e0ddc6da400b82ce002c84580272a8601b250ac7a70c2e34b431b80d5142a37ea31bc00b01aa37ec3088d2103f607e40f781f51b1637bc6e28636811704541ad82150116205a656c5e70da92e66343826896db14041bb4a2981aa37ec2808db4922f52b448b4a15917234622adc55b0f4f1e9c0fd898984660a6242bc083042e011c42b455b8ab64f2246cc0d5117237ea42bd2fd29451e86006929e8ab7156c2aec2371af1156e3d381fb1bfe262469682cf05961e84a108d651b7236646d18d0f25c237041d984a310c61f7c11a82f90ab6157469547a185f21e940fc821f05ea1e6c39091088dfb09bca4d4561859248b22aec02700da374c9e1455b9b2235740b38d2a8a63181c1d643ef85f62f0210cc0330285059650a856b145103562d882191a6e03549eb855b27c21e845b6879b0aa61df43d381fb03de07d40e78281052d03563d08b6d0f36154c9f0877d03de07d406a8165278a073a06ac553043234dc5b693e10f421e6c3bd86b30efa16c42da946b0b5e07bc0fa8857173214c40e683ef01aa15842ae88d90df92e662d985b10b6a327c6458b99195611dc65653e18b6208646d68d3696db34dc10c85b116da34dc2ad82190b620d1c6d64d37843234da656c6b30d9e23646564b6d96da2afa9ebd4871475355e60c8a6b06022e02298cd571bae14c46f753c983f607e40f781f51b154f0e0238d989b5b306c2ac8c129a6f16bc60a455ba56a156a499c1531265156e10c855303de07d48e081cb0ab62afa64bc239192923661048301101d156e2a981f503de47040e585b10432325c2ad8d5311b2158264bcd530aa607d40f791c1039608642d78ae50ac204bc5464ab195162bac2ac8ae29517156c2b98cae91b304bc5454561843216bc2d88ab08abb11dc573855b1955059610c85b102ca15742b68c968abb2b8c2aa8ade882317a433743ef843216bc2d885b5191632342ad8adc843308642ae8dd6843316bc2da8411083e105c10c84a11b5a44e469b4219882e36d410c83d50ac108662ae8dd7082e36d42ae8dd7082208646f485af0b6a12841e48dc88433)))) (q (q (ReplayFast.packedGroup 6 0x18ec119822713853726011826301b64b8c80c902f04c64b8c31d80230692097c67e803b2262091c1158227051a3724893513184c6036c11982991df7019c8fc91ea9cff39fc13a8efaa24f47647a1502f84c64b8c06d802304c60d3c80cd1c7295d270e38f89c31e8540463dc87bb01653f1e34b812723f502ce89d826316f2270c0598bc29d231db40fd4e159d22478470a4f439d623a4613a900a967b2cf47a14e879d0a3a4420c8e869f533a0413a8f188ff30bfc5db43b9a1f246aa059d37510861fe41dc80b323613bd677a84ed09de3fa277acfe309e2404276bc4eb1e293b1627884ef20e9099e7c482671d6118ee131802328de471c10e801123963b5c31d9307052e07cc0f68ec522c2072a76bd1cb04c608cc7b14ed38fe20ea2762c349069e1dac2f095fe8de31bd437885ee9d771a0433e83d329d13a4e3dc870d033a370a552c64703f5290e48e91aa921727bc14e8c5081674dd441e890b14860ee40598aa52b010ee61dc8c489d072e7c38f4e45a4d2246499b47238e46542a709c70d0e2607ea220c0310881380e92d8110812b025414a4ddb8c8217ba5e1c9cf053a2f0a68cd1610a250ee614e89e8876304ac8f442d78b6a06dc0d58dee84e73ea4ac042719a32407a132cddb04ca39141d88e4284cb0ee41df90188047457c13192e105ae0994139918304e2090c11b8241043a4ad492b931b1d26449c006802328c2011c75d83b528ca20743ee8dd300d6459c741427184c64b8c139915f04e2449c132826325c20b5c92b82471d8a089c755427184e609948af826325c20b5c119823f2636495c762827101b6544a139ce1305ae098c10e800d046e4c6ca308273006a09949708db91cb2380c7e34e1384e6098c10e8035048e08ac00692e105ae384c08883a91d2f515c917427384664c6c1208263043a00d4006826525c20b5c6dc8271022240f4a0983a909520a5404a93a7281909c616b952e84cb457c13192e105ae09cc13882651d2e449c7698ef5048608dc10e92b51c3e4c6c0068e9128c20b2c76b83b516fd3bd6138827322be3a5c77a826504c6488c132915f1d2e449c139827104c64b8476982d7046a089c70f83c11d572dfc5da82fb14d13a5e74b82d704c60874006823726365184132803504e2457c9708db91cb23aac701ce0303ee35ac8ad4e9784ca098c10e8035048e08ac8af8db9234e44c44d38337138d384e13182d71b723962132c27104e6457c13192e1048208cc11f82651da63bd48dc83c11c3d0996131821d001a08fc119824104e209948af82d71d2e40bc98d94131c260a3c701502f84c608cca2b82949d2f098c970915f04e609c41208233047e3a5c16b8e589d2f03a406d8e031da63bd474b94bf1c3d3af675e8e489d7740bc13a8ebaa307409413a8eb89f8f38d47e283b51f8d3aae70a8ea9076a3aaa8bed04709da3c82897d1ab1d92335a762d12f04ea3b141e08eb8a25f41541e090249d9b170c0fd4d7ba82e29a2345d2f10e350b6677682d91d990b5e8af82d7225e1a2c1319259048618b495a918322fa35ec8935259a25e1a2c1319223a5c6091a8f7d51f1f9d44be16b868b04c6090411f92e122be44bc8bed17d1c0519c63e787a70ce146fe11f824107cd460ea6094b8a25f1a2c1d791b924ae3a4c911827520aa366481248afa4fa087216bc68b04c60b5c120862d00ce22bc8c182951af6515c8934d7ba276098c5bc89ed060235ea457c26305ae18b4033868b19290b5e13192e3115e47bc13192e10d160ebc98d918305ae199c8dc8e93225e495c8df91672445495e72782751c2d46fe8df85d3004a3ae2916c66719ad460e01d9182a4473b146cc8eb8a3df098c3458f632397098ca2b4e479c8e3afa8dfc0470ba601acaa19022a37309cc1388e1f1dea3a5c6cc8ed2915f01f4131868b192a036c3cf806723d6470410e94c1001e4a5419286a5115d46de66b91ab93be0a7460b4e939d2609d47bc463b8d0218ea74cc66706c11a2e8af82331d321a2c8934e4781e603bc72351a784c6465e8be8411002545f60f981ed256a07228b3c27501de393a74cc2630466457c74c868b844e1a2c8ad4e99a8ae3a62898c29d29ea35ea893d13104e609c475a4e99a24e09941388e98a2bf098c8e0515b9bee44ec14e89cf05f6271a8a0c1671eb544ee4ca829d14ed1a2e11b868aa2633a9c13a8fd4a25f110c13a94caa24f3a9c1338f84a1b3489c1f1508f9302166a75ec1671e411a2e131908f2382436424d8db905ae199c24f80db01d20ebc03e8233044e041410692e108ce3af472790551faa409476390371bee106c2fa868b182a46ac55f8bb724922e0275ec2751d8a3ae475e86870832305a86cc2350211423e13191c104e609c41318db91ddd422e3dc8778a053445c0fc4053802e014a7b1d5c705293d560f981ed03993d4e3ce87950e353cee0de81b103f13cc637b87ce8ba700a402385d29cd3009c42a4e0d803e2f72552c68d01ea27aa31dc7a30f32019c31d8aa51b861c6a704c3bb2839380eae382989bff0154b06925e8ba701aca6c87d70ba650ba6cccd99053a52fa6fdc227060d37be0b081f89bd339241e090489baf0a343048dd6856b0ad42f74ddba052391c1da901c9baf18bc6e4d2f10ab537163b1865c9b8311942534db9a11e19ba063c03d018d209689388249b6b) (q (ReplayFast.packedGroup 6 0x912133c9df04ce305220aceb1082a3fca4c6c98d20f23bbc21390b8856b061c15a53e5a0ea41ec2778f329ff73fec9f2541da8ce51c2a0cd07920ca10a483a54178a1e144c2c684daa0033f7478784f120014d2e352934a82fb08040be533982ee4ce294dd29b1899504e6268c150aea30baa06cc1b0ae62afaa03d11705e54ffe2a8854f09ea168a839ca69025e2af267ec4e319fa41ca7fdcffb084610a47f3529b97160cec5644d0d986a0cec5614a919522343494d8c14a7e3154427a8d3686ab0d0c8ba8354a7af0c046194ffb9ffe3f742178ffa899f133c668442b9ffa4f5c2158ea8a7d71a5c294472784f21c9a94dd29b14d53fd620c8ff4856b0ad419353e5a01e3f8c2128ffaa7c7306435b8c1a8bdb3f847f68eb120163fe42f68ff2a7c31a9436b4269808e17fc13453d79ffa3f8a9e4cac917160cbc5f453ab856e4eac15c5081a066412c20c901ea0e31dfc999859a856b096415a832495a32b445bd4cd1a23214a257bd08119a241c445c478f8b6e2bdc3c753c3824e1ea23c7c78f0ad615b457553bd8ade15c4567474f8f621d3c2df53a78dd6436a9bad4e316594d9e08180fb03f122ee45d81fa96d756145b55351a9fa2cba621cc43056d4d2e351812aa66f4bc48d2930b8eae07ea04dc09b080d4bf605a80bb0041398e7318e5696bf2d3c5af52f9ab7e2cba2d9c34f0b660d2a967c53d0b314ae60ae9182a56f197436a52a98f3e1df2951ce4920920f0c81c4ebfa07e3afc219901ca3631e748d84eb9884a10b475c4b4f969e55b294fc1cf03a200cc9665293831a152a93ec33915591b4600d809b0da10cce1998aaca4f3135c00f5271864e061c2f08322a4d30084a2a806e912b063444a4def80365152368c5611bdd14de32e86d0876f56d429b9059076e41da362c6c52c1617ba92fc6f30c290c6e379831a82e705cc60d4ffdaade3fec2138eb29f1f13440a64e9f9b861de271fcffd1c7e0f0c1df8fe49c7f38dc1de8e3e85d307f4093850e84ef179c368426f85d20582136c26f04ee09b474f426f9d7e09bc7c752598812335a381c3590e05495e32481fa9f7f532c2108fbea4474ccc2d151cb8c0a1be28cac06125990ce619b8339159d32ee375816095232a4465995a919753d8e95494ae8ff31bdc183406794d61fe49f24023a32a019c011823704c63d8a8cad1cb00cd457e37882f2a27705449e993749c2b19f469f40678046090403342758de20bda033c02304c6090c95a80672276457c13a8e14997f527c65f93a880eb01d493c4a7d972629f462e4275877209d44854a438eb61a9a39dc3290e76290a0d2d195034947863e7866e80cf457c131802301b6090c11b931b192a544c3168066a39f105c85651b98f461e6438e473f8e761cfc50851b78c0e582a8d8c64d092d46ae39d8328a2cf1e748b351a786c2355a8d2d2f10e3119b63e7866ca30702d496751678c9a1bc284ec74129fd418e9fb866c82fb04bc0be4c618d2e47ea0b9cb8114d605cc60c4bc998162dfc35b8c0894fb2f2453e906318c12aa684e85e0952f2aa45208a96a2b719743695141819600f41f34d1180963442898c00b075544be10681caa24f1d8439a95a31239427617682e5048d28663ba8a18a033216c48e4e918ec23a42808c10101f207e27d4c6f103f5014e00a80529e8745e42534f3980160e9a77dd31b094d3a161d581109cff39e483c83c121a138ae3dc86249c2350ec8b64dc985160bda377d1730ddd36666168c0f0aae30ba67ec4ed1171334645c84f1210128660f681f329150fbe5c583ef14e924d631e873b0bdd014e0068052917722ec37985ee8c77077c4cd4479a4e2314a18dc3990c29099e23c8c0c82cb13743d4801e82ab0b3c5c740c3a13a3872059c1650aaa156450c409984122652011c26301664b8c061809900464c1c8af915b04cd026697180db238252ba011c26325c202cc97180c3245e18ec11994d3052a0a4c8e080e3256a44ec0118e5928260442011c02304c6026414981ed0396534cad3922f075e0f9ca768bdd026a24d413a831a8187098c059863b00460d241a7873719a24c1c123822b19fa494c14b95a703e6037c19480c31b321c7c0aa4d99a39e22ba0aac26302a933f6033867d1b864c52668c02304c60d3c05982331df60a525e1d2770652290e39f85ee93871fc48d2431b9cfe0c6c7158d991e7124d673f8e8f1c223664742490ba28239e21dcd1e11c390c767478e1107823a1218dce8f04ea3d9212ec03b298505565bc8f4305fa2f0a059cdc904c64b8431d802302aa02cc1a291f504ba08cc113915b238e0ee212ec26300460d148fa92e12636087401d8a43236e165425340b382aa372489d95a704c64b8431d802306960c5c12f831d016633f401f80350076091c49a830704ba384c75d91eb17ba1a8c09a889304ea3a2a12ed31b0046098c1a5825d121644ecad3831b17ba144ca76912e863704d435e8f5c8167008c131834b0636097c6e481552276569c31d821f046608ac113915b19fa00fc01d8fa90bde04d45ee8f1f01661b2c4e141559b92098c970802306920d3c18b825f063a33f4006803502aa091c98d8935060e3a4c8934935926a1bc40338cd105ed05561318dc902aa008c1a4825f069e087c1158227051a40648088db4a24f260c67f83e31cb240be2528978a033) (ReplayFast.packedGroup 6 0xace8f6829303ee0acc8f45255a2ea52a4a1087e69a6b523417b4bf7a4aa1b4a568cd3515a22fda232d10122e6142a072c46501c3038407253c197022afc1978be0a1db28048768c5ea777120c553496b8f3225aa96fd41d22e949ee3cc8614929b1e5c4a6494b9296129290ad21528d5497e1cf925e9bdf134c8fd8def2b05403e2ae93009a8b35148075149a29214a20d6c1b9035a07e292bd257227d498e00793c08f4f18143d34d79872e11442248d78a0374c9c88886ad269d155693d85690aaa304a5d4d11705ed2e8e39a9262863b06640cd831c94e329c496f4559975215645d14bafab8230d2538ca7109d6406a538d3bb20f5299e2aa856b175d298e4958b8a8d571e5c8a44323a8ce424c19183210d56512a22aca6314ce29cc22a8a70a4f755e460a5257a126519c8ba51538f2a17328a4c79d0f4622ea818cd530575406e270906e8cc31fc42f746478c8e46321b7c36f0cc13ec639e85509e53071490b47038d3a1c0a17ecb8517760bf46194f01884a104c80d4aab937a029c5554e47aa1e3f42630c0ef289d281671a80ef1d4d0b0616082cf05863c02160cf2905823ec24ffd1930ef127f600581f902e2038401049fb9c8e03cc07a8e168b5f16bca7a49db823a1b0a4e8c01118c125ce1d283a70bca51024b8d1491d6125be4b9896f12e1116e50289fb13b627444fe845b13fd357e0118d5e9d6b38f475a8fe0a03b008c9ba4da38782368a6c8cd91138d403e22681f88e97558480b874b201d3f96321918a9deb40748188419207d3b5e0e1927a9d6b0ed47f649a7a8c6269a611cc2316fd38de77a8f0b1dae3c6a4d9c991138226f41c389b29a53495c694474f8ade1d3a696c5ff1a5925ce7f289731c6d108ea0c8423084a43321b7d15306dd3ace0f6920d0395312e5c58a750602312a754cea91d6610c4219900e9d673ad42178eb29feb1cdc1a44fe7858e0b4477f4fdb9fce3f6c2178ff49fef1e7430a4fe79fce403c20b8ff6aa3700eca965517a00a37829f5c6cd0bdd46de06080b925153f6e7f1841d1fb5023e04780c49d533f9c7f184351d51125e8db85ef092e4faaa89c69709a5096e12d80c4aa1f3f142178fd488d71c5c7f0425b8126096c326426788d6099aa80d09d0b3d53fe09f910aa9fb130428754ab8ede19ca67fc4bf0a3e52b21dcc0a907712a3e24c8cfe950f2a3c4ccc99908f62a1a35fc6bf29b947768ee94aaa9f718342f749778de20bd214dc68305350f0e4bb83c31cee0ef472b43c387860efc83b50a9883242a214dc0e7053553d695885eea9df00441bd46f983f61fc437c54e787c6539c1f346c78de20bc2322c6450c9210f2360c6c70bae1b02a73c49b0759538e122855aa9bb1c44385855b22fb197436b507f824a0c9a7fecd5305793b3e49f895e885710ac7fe8fdc9cab539c60d4d0d884e4092626cd0d1709308e605833b15791d0e389865d0e85287e8be901e93c34e4c72a492b97d20cc4626489f9256227c50f446b9846121423589e09847308c4f44a1f943e41fc2168ece940f11b42438a069e5f277c23d8c0c9dfb3bf479786fd1d1128ee09b81351475536ea6d8b808e871d0c70954db98360cec55f4ced8f6e1ebc67654d78ec61d5c7d454cba8a644a29a8c1f126a106ce0df81b303f114fe289853f0a1d530ea888c94a977091464a4bc3830e2f0a0ddc73d0a9906be0dd81af03f152c613d8292a2cf1e8c8b3413d805e04f25abc46b16ad43f66a9802099fb50cc3394af79d76325245ccaf7117213bc67e50d78eae15748d74ead8f7a1eec36c4a278f7a289a743d48b07a5256e87e895b21ae105c7564b3d9d0e2cf421084331e5952b63218404a93f07f40a44d53824a354a29fc53f09b541f6321840a9cab50dc1a64d3b8b124e2a2b3d3570acd1c6e3dc871a99bf547472a907c94ff29fc5ca812f15a932e666f8512954b1b3c33546438c862a92159c2b305ed32c669d94270c4905be097816e966f14ec26a4ae7951e32c465c8b3715cd2e869fb866a93932e84243846d13912e864e6846f174131762388c5ca93713c45cb54958a5a19aaa49c75b2b31523e367871ea66f47e48f59336867b0cf45c8548d823a545a406c1791019522e32486451c25159e0978566a843165c28452558e265082362d2550d89427e770909f083e42d286bd0fd1d513956a8e8e5509da435a9f3c7b90d1540ee22493e729651dee3dc877a9e9307b42324ee3a0763b8c0ca8f48a9131ee40fa54878d6a514aa39c7bd094d51c677581951ead51b68fd801ea8d31c1c63c81faa8cb163c0e8545fa69a199aa2ecb4b13722d22a2dcf471dc2065481c54558a5614940ac882298bb54a462e53bb89be431a262c4c50a914cde3dc933691cb23949dd5451a19641d41d9909488c72524231543da3d60a62a1dc79d0f3e185299fd33f221541f684284ef20f950ce3b191e0a85f1bc494554258f460bda9eac023163d49e626e9278a24b23fc89293d4a8431c343e783d2a6a307ac0e44cfb877a33ea19cc33926a12a2e2b88a8aa63b158c98e46fd805a1bf2223c5e9088d0a8e01182a284bb09ec12e518f840a463a642c0df1909493e23d924e80df1ce403751c380f601dc010480d8402203240bd1c300e1085610a88168cf700a433d478d8f661e32a0fc0232879290626e8a408b730cc42dc42458046))) (q (ReplayFast.packedGroup 6 0x10c47f04a1b8afa48cc0a68a1a94cf18b438f455f8d9a1d5c3b1900e8ab315645338bb10abe2eb262ec14706452ece6a7833105f62eca545c6690ed21a2a238c47118b9189e7b3862690272a2c409503b87a240ea7c7c7bb27b91bce0c48f8e87331bcc1cc467f8cfe497a0b2c79702c905ce6ab817295531e5c554512b8f4646c2893c73d27e109a6343826894871d9c5214e9f8ebe449a0f7c1e903dd245e2ff891690af009442b492386b2248a6d1c7b91d3d36661df954c8aab15546cc4ba58052368a2acc5591749436686c8246a20b18ac2f746c191f21b02841c3cf00c126f6841959d137a11ec5aa50fb8252008219bc299012a07cc8fe432d866e0cb455d507f828204fc0104ee3857641fc15c4a2194423b8a798c2450129148e29181f89d1308ec11c83e699d3532c14d49b9848a0a52242c48528b90ee691a91c886170c2c95a83b8923f0f9c1f184a7089e0e4c37c453f85760ae409291f687730c2c800853f061619bc10e801128ae26e420883b923b20c1c15d891f2256480488286bb1d110ee610e801128ae571c9718411077208cc14a43b9a5c203241138e9d23f6007cad38c0f13da29bc1dc93748a7f0c2c800853f23b20c1cad3453f8616515c208853f046647b229fc30b0ce60874008945725c2104429f91f7057a453c11382f1228e253229fc30b0ce619bc10e801125c2104487d8f310a7d0cce5bd8333161926e69e28ce8890b46544dc8485137d46564de848716dd40060118b0c99d30c2c95a8ce89abf089c74e4ce986161044a8e866f0bca004a5f6c2271abd271687b90ff232a073a3f3d1e90b2b47ac14b430ba1d21f9c13e830b0cd618f49a78287280a502ca8f803f0b2a2e3c98c8013241e483411b9209276a27122cac30b280a1f9c13e866b0c7a4d3ca0582872a3e00fc98c8013241e483411b9209276a16544e2d5f3142e47ba2cacc5318662fb435e8fd6861743a413e922f050e1f9c968931919d200fcafa920f264e08d411492cd0616083c2ca81ce8617129c13391dd1f963e1c7d18fad06162712674c1d12a561654904900096e7082c4e34935926a0c9a3f3d0e92bea33a4874828704fa086c8ec922f094e099c75787e71f5a51dc73647e7a3b23f2c5c787e71e1e065498f47e79f0e3f2c3f391d7241e3e8c08d821f06160c845b9514999a244648a45001894e099c8008e6d170933a68748ce9280a502c13e866b0c7a4c1cadf42c18582247aadfd1d9056a44acadf55c985e20bbca01c797280557063209306856b0aec15a82b8ab7f2b447e755b787c60f9c24c83acab6b00fc30855af8bce4a0aad3d00d1f9e56461688f129d13474c78d4ce9ab2243a4a6694a51d1207b43408ce8a99b051ca665591a1d24c66afa91d8a4af495c8a75177845e0bd265acd53056d210642093189027204c65a4399873214926e0cd2b0a192b3e7978c16906b20d455f4999ab4e5644567497f92fe2662518cbeb146106068bb952a813f060404f4cdd85ca1f3a517d47b052e3d54062445d88ba099a507cdc1095511b6236848708de3372236ca2f08da283aad3c5650af6311aad1cec12066107c82350f1a1e20082ac8c563158d3a263dd919327b927d650089f494433a24510558787924c92274cf57219e13a486040e58792039425344f38ad613caac1c2292215285e5d78b84816702cc50b4dc187923702abfc233105555f609f8056aa5f2534a975579a9d233222f5c5eb203d46ae8f6829303e646aaabad32f036e06ac2b055718f424cbaaa7c0112a9d460698d9180831b06347d8556f84a628b28c0d1811dbd45263cb914899b7336c28741c9841e0722ab6c3d1095555863d281c8aabf08e498d4627a85a189aaadc0552435551e9f68f38a2db45b45684fb59c663ecc1da8fb4a8c71eec92350eda45e128226dc50921da136a4a1c94301c6039c1d35277a3da49dc5165417a45e1292685c1ed0b9932d665a85651a154ea687b90ff00c14cde26483b09d1306640cd8e88a25b1d5c3b186a6a1db44b428942b18de20ac4ac391fca1d3090499b4c438fa20a44621504d83e23ec27d7cfaf209a3d741628fc2899347b42648a2c96fb47b49d48a2da3d20a4a50bca17145a157c5124b7396e6294cac08b7c84e7087c13949f5a1da43a4243848313e93ebea0b82d105923ebaa0bcf05058e3c82174c2e9282d429e0bd82a9214d4cde1199337273e518aaa2c5130a12550e08f91d6a5db13740a392eca34b1ef48d254ff8422537a480d22f24a60a5c25281ed1201460633391808f0348bca298780a66f19a499b94f584fa53d27b1d4c11ec652e2872c14129fd31768728c5d09065512a5fc0b9281b0304010516d807245b43f3811b06412fdea02940b17ee52529ded16d1e4b34bc08c811b20213bde9de940c9c4b3c747928e25297e3bdaa9ecb8517ca0cbc561465ba45e58348f6865b052554ee01f8233241d54d601f92e6864731345688323117154be98091930d6154ae2cb930eaa5351dc8eb811905ed54969fb8275060d0ec614981f303ee0ec2a8fc0132a3b07cca87c1ed039153d6183821b163308cc159cb190565518e9408294a89f0f9c22883e2a8973aec14a4f63827e05047b150219eee392c81094bf209d483e14a91ed05261e8c3cf91e9023a483aa20cebb284347a414b5419a4c6052488b811d05ed) (q (ReplayFast.packedGroup 6 0xd640b9891715a2143412b90fb064905ce49f810907922a641d782891ec603a43bf8ecb1cb613d4183879705b60bdc96b8aa716b655a4522817321a23bb486187ef21a50d6608483c9093e3d8c49f94c101d21f1448b850d130256642a7804b1e46413c8168e4b20a20d647614981893e0c1cac38d2b270a449c0259046922f167c27a912727fe2fdc3ce8e2c8f8b04241e483af01d23b2c18382db1d823c847249049005605ca192c3250f3a5664a42476b8d0e34b2393c23329760ac406c823329fe0a24393873b9972514a393cf6309ba0be40748fe306c2536c5c0897d15ce008c7218b5b2ad227cc6668029282a218c00380470fd202b474a40d98562036414292e11a31036618e80d886b300ac42a421586b201243e2404d86b2013410a40d9846603647fb92e082e728cc03587d7223a51247be88551f050366158893f2982042411981730422563424f8105069e0d3406b80d9043609e4010948d1a0a2f0c3938f0d287505ce158823315ee05ca2cec727069d0eae24d95d282e70ac42898233060e0eac2a98172875724fc64a87a3048a0d5417b42b185620c7610694de8563482418e90e9043a004400682b10ce604244c191f90dd61ba48fd859d0756007c0888f8085630c74874821d001e1cec11983070ce6534c3208db1192a0ac48f5459d89360f8cb1e83ac863b08cc3b5823329761ceca7f8233021248247f182890b3a260481189171846313494d831d19e2337c2b586211615260624d8667123a536c8e490468b3b0a2410d83070212482449f94c1046616744c09023204f51f4568502392fa4bb45ff4fe39fb232524c0c49b07c63f8c2cd86670f2e260417b86af09ae04a415e839b25ad1cee119873b0ed753a464a473ba04653048748307069e0d243b5963d0e75408e8118233069e409c57c8c94a04f0d3c81382451d21409e3d18c94a04708cc7fbc27929a5396e7ec8e5a9fc7488c2cd4fd98f321e7c3bc4fbf8e6e3eae3dd87789b97372c38f4f918dae1d6421e4b5fa3d6384a5a7cb4f16bd3e363f883aa989f313c5bf4f8180462cd278ad5b30da92dc6aae8b709c9b08cca584a8b8ede2a2a382c6210e091be63ab87630df138c67f18d331e2938b62a8879f1f0117de4f985f10bee42123c7cb5f0f1e2d3c5a4477ba3261dea5ccc9430f010ce619c8b99282a2b142fc9054973338b47268e311c9e17fc5cc4339867240927b9cf91209639247ba82692091390eaab9076989f313c55e48419082233a19cd0231c863dcc1348f8c866f0ce419b4f6587864ee44bc4f4180462c7278ec42f239d0cde19b8b0c8137150c04d4f1195a2110a58dcb1b065e2a8a765cecb2115110e7df84429e1b5304aa346b98d720422196c32d06653b1e9c992248d731ae40824b57a4ce24fa34dd56b0d362d5c5b74e898aca341a4f4ce89040e27a275cc1f702560382164d0271f560b2478e417399ca0d840b94e8f84f60a520b9d4db02e63052744c09914e909b63d885c084d709b41354d0d9d72343270fc4251c3d396e3bc8ff713fd34366868ec69ca73b9c7a68195207d37be7b284331d1d337621784191e812dc672d8e5308423862538d3b514e1130e00d84c319a11bbe99286ee867b1dbc786429b847e0a6c19e891f8c5a0f9a19ec29b16e60cf41f38e890c56247c5b8934327292dc683186cd255e376c14a491f96e60cf4788829b07ce0cf45b990630d9a0f7c3b187571d124abc4e1473ba8ae19bc66e873a8ebf089c98d433d9dfe0c2c3b5829b07ce18ac8c98e8916e60c1c1228fa90c820a5219bc33d24f90a6e5b98eff0ebe0a6c78887570ec62dcc3868dac85373bfc3af8b730d9e0a6ca5283070cde515c0f68b711fb10a6e77f875f16e6091414d86cf0ede1d5c3b1877116e6119419b823b123d36b612281fa96e30b9ca19475f9dfe1d7c31689830dd60f8cacc94e90f7208cc4e1475f9dfe2dcc185876b0ebe2dc42088307264a1bdc3304b719dfe0c2c3af8dad1e1a2dcc5b88499082237bc5388bdc9b5b3bfc7868b73256a144a5b8c307044e3bea48fcb73123d155e6d6856f0aad02661058098969f2d3c2ba8b709fbf216c2a546618f9e19820d5c1ab02853c4620886d49387270c14c4f0d8eea0c2a14dc4a728ae50cc173829a923f104448f4eff96e619ca740c4e31fbd3576a80834c998f169c2d585ad198d18ee31d80d296e70a14215d19516e647f49048d5d232a2dcc33487570ec63a4c98c91fd0daa1a8c3b78dc50d064854352874504fa0a1c77f842b094e3a04784d251028d3bfe10d823525aa0ec487b81469d0307448e98e811e123c5477f8f0b1e223c340cd93d0a3fb157c366827d23d93a4e6e192f1033935765b991950eae19a474994f4885710ac8ee89de96e74654900899323fa2dccafa827d04365254316897b0d96510428381f303ee47546ae5201a3fa2dcc8ca827d04364802919c2fb178d4806917862d280a52548f687e7046a37cc86c51fd974246525fbc79724f52dce5fb9194960f2b4482345579b5a155c623481396e62e2a025c81300962b94583856315f93486190943f1a4147263c794129f0307ec30a873c922f41d473a90cb219e3d5c7c084f1122d46c65118fd6a32b0c2c8748a66a28f19a4a4445318a620f7a231c09708c543c64f18b02a01f1dbca4a4bb1855e43c25d6d0071d62) (ReplayFast.packedGroup 6 0xaaa19fca6f27ae2e12155d01f05b61d1415593f324c64b9c85094070daa0062155d06f1e66007c16586d505561a947d942ab84c60aac4198853067d17b64498433084a106431b84e71e8e3cfc2f687088c6f42c477490a50bdb02e40d881bd18da40a2215c52901bb4d7c9a840d7868e494421585ed01ae128425580dd041a02fc9698073253e52e42cb87a481af035c21585ed043601fc027827d25a9035e928842b0c6e17b403390e90cd20d1c05f92d3251a01cc75181452972035c6528a8b133a4a9c40c463788ce11c443b89f48bdb0a1c21592510bda12ac0c0806704fa43a433482470c6618dc32d8e508c6f26948ee89dc8c671ee486b93e68bdb10ac928820d017e1ae2215cb7300fa24845b94181868e10ac0c08b73017e17b491f92bb028a5244a6045ed885606045b980bf068e5474a9593b112a510ae1a385ed085618cc9e78f551b621b3494146338bda54ac90445ed90fa10ae1a3959f2411019e1a3842b0bda019c05f8fd9046e097414a4067868e10ac2f680670bab1ee431489fe8b4b090c4a9406788560d1c2f68fd900ce547431b4067868e10ac2f6877f051246b48c3959f24a2064431980e703ee1dfc91f80190e8a175425384a1079e0f6c06c852b046e28541b082f500ce169460745d5a47e335c1448263046e090412182f50212099c45f83af0ba922fe91f95b30c5e44443038fad172518ce1a3842b0bda1dfc0dc959f03fa086c0a445ed92ee0d1c2f690f708562c1c31b45ed868e10ac4bb82890b1e514c10d8b9f0bda165c4bb83470856098c9288745032208dc12082430512248431686d50d3e18ac97282f1075e4c6c2eac4a704ce48b476586330baa019c7ee45d58baa455c8d4802d1c3518ce7738fff1cde03bc4d145d58baa18cc45f8ee69d97019c7f84e8997520c1a550caa12a1925de11b8347085625dc5838e2d94520a5253ec82b0bdd25de0e18597018217b4316823714521b5435186a5076117b62f68ec3046e20aa2f6c3470bda38b474445ed8c5e181c304894f08560d1c9288a7d1c5a4c3c87b90ff1e2a04fc0a085070482090c4bb93410512476404e84ab0bd929f653e8e2d8b2e3c5253ec241085649444fa84ab227218bc30386090c0a46dc53e862f0c1203044aa954f25fd29f64bc91d91ff629f2215c3470cd238b43b787630eae3a2421586a71d871b245084e89817e090c87b89529c5b38b472dc243124138b68748e2c830306041bb4e2d9c5a03041a3842b1cb643dcad7877b0c5d396e1a3875d0ed2183421587690cd207d43174e2d868e38b411b827d0526483ca8e4e2d868e10ac1408e2d1c9718bc4aa8609052938b6874914680331e5c00c4e258eae18348d74b9392f22e4a6e0c7650eb21974a7d4181a27206026d8c0c1247132b63bf877d195a464a66ed60719ba3cd420e8f2c993f16ac2d48c9e9ab724e41834d358eee34ac3998731142134b6ab183729a573d4c3bb4d19a57243fa45fc085117d201e7f792c1100d34463e984a89a0b08e4a5d4cf1a5a6530266fcf131eba3d6466dc71f27f514de3b78536997745cc9c9933091ef23dc1bb4c5f9f923f347e88d5b1f89293e5278ba698bb189465d4c558dd607ec24b9596989b12942e54c4187d6493a611c30517ef1bb498445318a620f9a5b1c1c327792d8607c81ef20212d0e928916e96730f3ca3044f989f24ed2178c2f10d4a17ba127c635049d22fe01688bf25652c6e03e847095cf2b9c86e4b17a0d6417420e9066928310bc4a04b0ba206401a583c79925512b9e57395b920f12bde8d190b895cf10c42178eee93e7181c1e78c409047049c41149f18b0a12fc98985cd0f3a56524f1c1fb05ca1f424dbcc5f13e211ec62a4999967626dc2478b3891d70d4c5da467f8cfe1cf241ac999106922ce06488b30955067e10180a7033d07060e093bc8eab5664af0406b80d623aca2340d98eaa4ad406c4755924203640a387a103ca08cc01f94770ea926060258b068eab036c64a87552879245e3cb91368fdf054410087b316851f16108953e8ed72d843108b628a9f459c17b447d88fa153c59847278e4e4dcca3847279e423b040cb904681b3090406c45af883a417a2a7cb3b09062ce223ec54f08fa11fc5b7454f969212245a5451189ea48e20b2c7a302c90b8e17190308673127ca2243339732128218dd0f113c63a2206cc0d9278a08cca5d876b0c3e1c9c2a780d9007608cc05f80b704f61f1419c837b0666519cafe8321064e1e543cf92450b5e167c18d8dc08673187c2888ad106711446a3383270f2a144c921859e8673220430f84dd01d240f419c804500422d442888211238a4fb418385130b0a46748b38d348a2303a466d85112042131c68847c5846609ec05f861f270e03a44f28aa71ee50ba62898f3b22320ba2199cad101b209ec2a7823301d23dca196c32d16360cca393c54f01b208cc3b587272976187c58b877f04f6482462e87c48e4f1dac2a780d904661c9ca5d80bf04f61684904946715a21f160748b51152e38923b5c0d9046652ec07c8e4c8e4f153c1198fe28a9f03641418359846652ea158c27d29a5036606c90e91b7105ce77590cd219639d4350909481b31c9c02182b101b208cc97081730e2d0c96011904f20a63ddc82890350ed6410a0b9c2891ec624fca608109093e126c1e486671532)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x91a5e5d1d52a22193226cd3d90a7617a463684d928b2049a4fbc10913ed02c634480b0800f0f042fa800697674624505467b88660dba003d4d9000e19ea5d2c41906dd2e7e018952c97271124a004b6b8c7e14eca5094f700361ea43b493cc942b108479f4977873e115a33fc67f11751e9e4aa862f0f4e502a416cd4f14a91d2e90d93df009e014479d41b58f3e50dca1341a9a56a06d402b823304f60a1c1418e4d245e54ec41591ed052a28ac0f981ed0d46179c0d4840d1dae2c1c36c95c3028e36c42a7c4a704ce20b20dac057046609ec143828300723934917953b056647b414a8a2b036a07cc28291010d964624a13854e89a719f4269455190fa42320d4c73d0aa2399c2a6405784f64c1c9178287050600e402b8d2f038606a405c88db015e306c5c881b5276a36c43a5885b128a48cc6a741b5836a070c01c957d16d51d2e05c81b50352070c01c93b5293e36c44bb40578e9634bc01c93b704f648bc14381c3035202e443e885b00ae3f6c5c9957d14292e4e43e8a2d027e28565858c0e80af09ec983874523b2015c11a824312db544414a405784f64c1c8ec887d038648bc02b824712da1c4432d894b12f23aaa02bc27b260e37dc8ec887d036a00e41419101142a4edc9178287043e08dc115957d00ae527c36b829117961ef46ee84a721b242241db95c516a11d2e3a2827b260e48bc14382830072483c11b8229172645b40e181a90172406c46d957d0e964ed45d9885b25262e0c5c28a1316f62e242ba83eb1f6d2e4e01c920f260e48bc69781c3035206d405c957d00ae1d2c0fe93b523b237dc148885b1ea62d4432684a5094e4bc44b2436f80520dba5b5d2c714592a2e15f82cd1f85285669080e30df927fe32d811093a30c1c11994188a9f475c18381190a9d25de7ed8ffb089a216a49dc093207524c628383788e971d2c7eb8fd10e8e3f52491d25116d523d65c88347155923ce129828d0f46086c94548ef97520bdc05e893e91d307a40f981832b69237637784d691b7060c80d8320908b250c9a645238a4607ea0d5c11b0355171e4b59252887310e411b82b0887301f46dc88450eea1d743b482b10aba36e49808877291e165c2c8807d050e09f4a6091f700fa24fc24d8439247e416c86c44398936119c2a9864f11b623745c7886d00fa0f8c66f91ef06ce2a9c9e093c90b8e23344418439032a2ab246ec3c929fa489a46dd27f2b4d0ac61588db8917f4eec9e0487780fa0362431c09d21f9217608e9237264d1f867538f850fc23f12429c18b23ed201e6868ebe900b1e5c17285e08fd312fc2c293928dfb4b6490246c18f7241c233bc51109ea2742332d143059e1b0442f466389e223a22fbc4331009177e0a380bf015e525414445d98ee2418a2c1c049076a55ea181c167060516061ea871686df0f0434385f100462e942ec836e8a67008c3468b3a83df1e84027800d03de06d42b045199cf641ec1e090d2897345d49b793aa877b1cac19a921e873741f400d87a8816303d450140af8bee0aac06b818100ce0d1c1318745032236248058d871fc240242fc839b10a64b14758802d1066201c7f9900703a24fd488990031616246c37e83bd10b2218c42f885d1f123fe444d87e9118e23c428c80b1015e16042c186650cc6112400495db0a661edc2ef86771fda232c25c851711b5214e06b82ab0bee0e6c033900903023f848058347018202e44298383085e10648038ff30b1e1d940d881bd038624ec8d68c6d296e101c20584490cba57f47fe8f1320063e647c486311fda3e9434e82171245214e05f818105563f8406b900b00ce402413187450d0e198c47788f5114244744308dcf1c7a097411a8f89049a3dba1dec5f907790e6e0c08fe1201617e4033900904c61d149d38877018202e41cd885307063fe426e83bd877a1a1467a487780ce4e9c0c08fe1201617e41a38263258a3ac440392c321fe074429486a309fe1b521cdc067274e0d1c92880bf018202e442985972586234c261839a90a74b9436a81d30d4633421cdc021073612aa2fbc067068e035c3bf959f055606048058fe1201a17dc42992c50386569c78984f11709214e80681811fc20d1c13188071d62070cad3949b1e25201e3a2819110663fcc8d688071f1120ce04288f325824aca40cc2c10ad33f9c4988f1a8557035c0338347055647643dc856900391e961f1844907cd1c264a484a68bdb2dec9a48b888ad30aac8ec80d70d924a0c06f834723d656843dc919100ce31bc26981d321b5134e399928e8557035c0c083470556165c9618e6109a608bc8c9877d0ad2030405c957d280e54e40104569868e035c2cb92c3030254ac87f814105e62ec492a44d3a36e43fc17a42ab80ce43bc19f92511896035c0c080670556134c89f821b0bda028405f80b913da355c88b856906d22694384806323860f840bf80cf1e7607e486081b525b91c2612383e707c6489c558944f1e7618de85490cc8bdb134c89f821b05560cfc06b818100ce17b40a492e7265a08bc11a93f30c6d17b610d911301ae060498785ed1aad18de31b8e85134918de8ae91a689a7086c06b93b50c6e1c2426984d500362372384c58f230e261436a4637868e495c8a7827b28ca424a155c0d70302019c1a3901f04360aac9da8f330596390c5c642ab8302035c1a3833f0322) (ReplayFast.packedGroup 6 0x18b42528e7c80af02bc10d82591b0e20ac00a942f002e0adc0228b81145a09e416080e312f6355c7e74045815e248404f931b048e20ac10d80570cd609646c3829104a609e4a1793270b6a011400b93f31dee4e8c3d187990f3e1a042a88d3f1aae25545028ea71c6a3f547e283af0bed16d683f92090a9e18b444b8bfb094a09922a7cd571f7d0a4698d920f052621f4071920d0db218b444b902f17f5027e490809f0522089c11480af043608dc904805724c63bdc4ce93b50232153c37e8d870b6a0a2c94181ad20ae31bc5098c5e8b6b02bc49082891dfe27fc5fd454f9242027c148821b1dee4ed411492cd24c6267402b9209046e08ac05785b528de071413c80e710b634dc2a7864d0a5a3d4c7e4454f8bde153c48b868b1f93355c4ef8a232a09153e36c865d0f7a153a148c229015e2484148828d043606a49319281004216d4144409f84524834872907f2afa1a0c146809f125e24dc8f54fbf8db246c27dbc01b2add3946b0682371ca127e69f18b8088e7123423989f89def560c97f4b97ab0229aa587cef7182915ce37591cc834b04bc2b9833b161e463c07981a495130fa49424a598322051c51d8a23268d28ee0c88b97151228ec52c4b97825e04c45cb4fad828e3d1a2aec60d0aba091a4b9c44912e53e6656886fd066d24a6494940f090e4f023e7d0e9256919b6388870b0c521f3c6e1866c9f271dbc65292810c7a10f45d04f85807e1a9408e87e69f034b5c1168256884b1094851841721791d0e3a186d89ef3238c126c8a1223a09327bbc4eb1eb93dce121810893ef119c34689f69ec72664aa989be9e6b53dc225858709413c9e92884a09e473b7c9294f1b81b6094414b879f19e10966128927684af096412b942e9c9f0d0c7df4da1981e30d432a8c308dfb094419081f30df933c61288c85064e061c10d8021178b08a45164aff87b6420a4d3c71512a922fe37f8f5c8fcb1f949ab8a36825713ec09542218442528a0c0c6ef25bd022e0c0808b0d9a4822045c1810d3e1a9411f823325c2022c90486cb117e02dc4778306917f4824365823f046624fc75f4709817e0e9e678912e8117060404586cb2411022e0458bf91e46269c78d823328523afa045d20925c209ec0d4828303021a8c5fc8f23047e08cc12086cb074e2b4444c8e4f1ef241548228f271f26022c81b43a7a5c20a0c11992e91d7d060645f83a703021b4c36b8f351e46269c9c687091c25269e568834d209522fe1198632874f269c0c0c18104660e9c9048c67263636821d3d20917f208cc02192e1048213ec3678bc523da20ac9d191eb263609e42f78017258618541e483a6830303a45fc92e103023c8c11f823300860dec904887d075e1b3ca31830705b63d6c45f83c91cf23e0c84c802715fd22fe0848283117d3cd6791823300864b84120879d0f3e3cd40c0875b232618541bd92090792319c45fd04b217222fc9e44f358e2e1b4c36b82410f3e1e7411989a70792185474391ec934f08cc97089a704f647b24d3cbf90dae141c11f92e10466269c796c27923d9269e08481d11dde39e44d3904a8f0713ec3c149a781de269a791d2e104a208cc02192769e37141c36c408b804e011c2ff808a9b43099c85c458381de088c6d085829e1b521c8fa4ec5807609ec9bb42238092180411142e9837a024c29d93d909b231b42f482e89c1303d44df4b719c92065470e44ef89d213bc27190c692074f9476284ed219d0dae2fa836a80d70eec024806a873714eca7b839a9157009445548d9804e382223bc4772a19226e87c8b7102ce2cf2410c4390ce51f062f791930f9e1df225dc6a51041038604b80e10811032e0e18f2511b1024604881c704fe032a1c6c38d21561074865438d871a12ec85545dd861245d2110d11f044112ee20c9076871b42ac20990b7071a524473b43ed81fe0f5c3a5438da1561084776803d071a140c0e18f2502950e368558f5908423bb489c83c9212e4f3c01e851122720ebc8618049004e0d6c08a90d312061f0c44d84bb07da0fac3e085dd0719240e4819151238e412276bc16700013b2e07f83d703de4cba65fc18125c127a614194ea928317a465f44398ede10e21afc5f906bd109621289408987004426144c58bce13123e2c7bb0f8920163d18804888303fc22042ab85f20aaa04cc09913d13afe6c7952486470cac19145678676159a742c32b22d9096e12d80c895531e8c5544e6f841a460a39cc73924d10bfe17f913a9c3719cc24f8b729b0f39545c04c6b890e11bc63548f9a0e62dfa464c6cf2bc11ffe10885852b851e2692887888f8b1cd48364789841a02fc057823f0d7111162c4834126d5067e068817907d6067c3ff8887116a11143c488c88e0351d438044638816118c202469b882219cc8708d870f8a1a6a3f2c201040626523f1d0e923711f8612180d88f8f09f4a2b463381b650f22edd0e9050a09f45fd8b730bb618b46ab80d7050e01f40748263021253041ea938727821f822edcbfb16e601f406b80e90cd2098c3a2824704fa0a1c14286332982355c9c393c11c6a3f4c7538f85004a001c9f78fc50fca1f8c90488f90f8e13742af91ef0bb63f5a6e7c7b927ce1d5c7494d87a2fe34864a490609507036c94149979506265c2478a849a1b30142478c0699eb305c3d78c1a99bf1374a364c919922)) (q (ReplayFast.packedGroup 6 0xcec3a2805314d643a4097836b099e0d3479081471a5e0a2411982551a8209048eb91a5023e2a7c5d5804b0649133e186805286d729ac09782730e8a014c19d87151c263aec0a38f21069a0c36119821b04b109ce60d827306860992139c27317c10c261a18f1a85a71b24541427384e60b4c16fc0c1176d0b4e5358bb7051b089c0978d5705be277ca698c950492094c3d1828d065e05dc186884d10720b4a16fc75f181a16b4113812f065e0c24076814f02a6304437b8a50851b0a9c47780791751079e154812f02a224540f39483183109ce154832f02ee29ac100812f02a20bec0f382df0f0e0c44935884c83cf0aa4197883f106e0b4a06ec75b0d922d7a060c30500a602c6983822711e6325204fc05301b6027c9ea8953101208d498d409f80462c7c928809f0f7a4e3402980db0b4a1c7ca88917c813f014c06d809f25f6494467a80b112a64994952807925a64d9c060930704a6445a060d251176e30645c08c1b09222f82058c0231696292c5a68b312976188410f8227125a2c5204fc053013e09144088056813f036c057895324ca018c969936708ce053c6ab8a9080af008c1228b4b14962c545a48b4d04e63252029cb8114d64f5402980c10f3e1a0c06e8a13013e09441a087e5157e04bc60b89df176e303402b835302a216b4068806302d21ff43f9817502f2221c1948c13249e45cc544409f982e29ac4ef8207018202c41b5828d043e0374509868300a60cac9ea8023176e2f84606835302a2027c15485ad01a22afc16e80af108620fc60d888f03ce212c927817b224a541a058c0b127a90dae1b5829301be038c06780c123021e8c02993d50486086c1428c9123d647a403784cf01ba284c06086830cea1e8c029832b14d6327c2a89013094e25945db8be11832304c3d9937a8aa3280c5e98bf51956328c10390a686d7014c13c93d4843355d410c40dd80a603749ea40c180a64f5406080dd84f24c1a060c9df27aa03740578c1b0182284c029832b14d6008c60b8bb717c20aa41b5821f05ba210c41f888f1096541c8bd854f84924494917924f18190dae02993d5052309e414a40dd8182284c029832b14d62afc1a689df025e2edc5f08151055246f40768c191a8e35d43dc89da81834f541288295046a02c602b89de80a729ac9ea89df00ae02c455f812f0182014c06e8a130522536c91093c085233c846978147265e3a9c26e83af16e603cc7ea82351f96090ca488f6b1fa63f14343836a81bb089c9839311053209440fb93c105de276c79040c1a7aa1e8c060821b052103063418a6b01622afc09793d513be015c0318207142630345db85ad01a20d4c0a887fd02ee05e45f0947d182502c605893d5015e277c02b8a6b01ba00cc2a8805301823bdc8728119023a153c37e8fa1121a2f841548bb68aa31e8c3cf951517c20a445db932717ad0a46113930704a64a2a06ec0b127aa277c02b8a6b1e4204d460780dd0f321a04341867d159e3d0c7e58d57059e0f4c82040dda7aa02bc67a806314d6014c1ad8c15246a0304a5a8fcb1822129cab680dd271e1e02060cd5717ee284a058d3d5015e33d46c38c1704a24a9437e8c852a2a48bc98388db2a3a45cc3ce87250f3e30345098bb701820a5433c8cd1043e24946084057808a2afc02b8d2f01620cac148809f17c251dc8eb8bc3045646aa148c04500ae34bc13c80b1808a02c412893c1140a355c50986ed11e64c22058d22f260e0a245098b73094a477202bca6b008a2afc097805701623c849e082658e6e33c2058c057008a2afc195834317c209e404fca6b025e48bc9838c0d142652645db405794d6011455f812f29b6015c790834d043609e493b4057844e284c7894045924202bc60d804500ae089c1158b811426027c1328c0f0d7a02c2132ca6b026a027c60740b19c463d74a4a86d91e3202c478782651e2e48241b78f0a84cb18b4a8494dc813f015c1138a1304ca027c02b826504520114148445b84f248ba148c593041e0a0c10d936484cb09944908057044e284c114821f008a02bc1ad829108b6361c1288c1714d630645db8c15245e3cbcac0445b9c6a3f2c07a89de86b7083c2c99213258e50340e8429194262e043df84a729e248bc12887d122b62062132c92100ae089c5098b81045608a402280af271a099410d8237259a116c148835b094d116e133835b81ce25ec38f42919f9639b46c392f307a5099602b82271426027e02b8921046e0a0c13c8285245e129c8ee90131405015e02280af1242064498d824710562e0410d866b04b2361c02b92cd013e13741ad862d0c524e341e9889717f61c5c2528267212239c413291c704f20a441678efc86b7027c10d8057259a02bc12c8d87105619ac123931b008a24846ab82911c6a3f540588fcb29da160430d429184364c6c49091c704f23c7c14a8a2d29e2099c8c0810f1fe23e1c7b68eaf1c763ffc1ad8856813f02bc10d82591b0e20ac3359209013e355c36c8a230a9e390480b8f711fd2471c13c83571d6e28b47c5810f10ad027e9048057015e086c12c8d871056091c98d89210c5a284444b8bfb094a09948e38279260e0a545168b7d230201bc22d8a1323b9015e057821b04b2361c4908b811056091c98d8045002a005c764942f1dee0adc9d18a2d0f3e097413c81d105821a8c02b854f289a) (q (ReplayFast.packedGroup 6 0xa7c3f78c2b17762efc06d83090ebe357c25c8dff01b108c66198b850db230d435b8f5c8413053c0118b2318660cfc06d8c31170a254c03e824317fe09cc3c486210db230d435b9014829f053c0eac0231645053e06d8c31170a29bc0ea8c2f0f6e08c423382092a16233448283f1158602fc4a9820d254a018c039807925a62f943c4949f26ca07e461a8baf0aa6053c39595a923a20b3c39143f194de30c43db924917760c1405842098462119c6188c2f0f6e29bc10480db170a01f44908c0f1586051c8e985712c32233440083f10142530423b8be524e6378c33e8da10b4619ac7b04477865e4ce21f8caf307e230d40ba8476846330c461787b701b62e145378ea31586051c8e9823100fa042430f8c0f0142120c57983f1186a11de0bb8de317c908c66178bff09123d1a0ead1c50f7a08442e6849d0422036c2a9823103aa52543f187c7052d08c660e8c0f24a22cfc0a391d3185a24bc1f58f3e83ab563c5ff87bd186230d46d087af0462196ca69925308ee090c1bb81d488ef3a8411c951084633074607824904a2199c5f290ad04620fac56194f31859103696186150f810ee6122829686d71dfc7fa8776864b2cb45238b2b08022c42189c4ef09d23d742708f5086232e0c5bf8b8d16ea222c5c3430fa39a12fcab342dd96e644e2153c4ed1eed0a3600d92e50daa1bcc20641878ed62cd20bec53f2439033e8f59252818343e4022409f80ae3f0c1688f031c420f047834057858a0b1c7ae40458046011458f4053804601145258245169a014c5a58c95043e089c58a80572aa24bec598404582fa030404f817d019e019c60d8c1906d605f4067806717024f8c5358c1b18321eb417c818703ee011498d8c0d0b5a396c4ef861712d2259c60b8acf0cf20c345f083510e5601943808c110db649845df4187808a4c6c606817d019e396c4ef80671836185c4b48967254a2f841a88299159e027c33a82f9018230641468bb714d62e046c389f900ca2a846088c15177e057c1078187273a45d47fe904126de56cc57f8b38851b30641898c1a818305f404f82f9008a4c6c0678e5b13be019c60d80c10c5a2edc5358bfb094a05449d28e7d18290116067817d047608f402240cf82fa0c4414680cf13be036c64b8952819f0a9c60c828d170203045db830d17c20aa40678d87182e29ac17c831118360c3c32982dd1822087c98d8299052a30340fb82492a0e213c4478d9d070201c2187c2a718320a345c080c1176e0c345f082a9019e306c3958d87182e008c421883f111e212c875854f061d0a9e0be809f2afe033c60d817d064a305c13989df054e0dae5db830d06d50a9e18880cf183625a44b3875f044e303414a8a6b170219e4068824904a239545f0835100ca30445df82a722ea541c9b79549109d0dae1898be0864b05f4233926513be03d40678c170cd62b3caaf8b08862305f4341809f064a30641398acf06210c960678c1b02fa1e7ca8a8be10e56027c17c8cf50cfa1a043cc867501822edc5358b811b0e05449918c1118fa303c5a986bd026a305416a94f318250c460be80cf18361e7ca8a8be106222edc189c49117010c46067817d013e09cc4ef879f2a2a2f841a88683181a19f43408675183625a44b3822714d62e04032919f1821061e0be809f0df609cc4ef8c1b0f3e54545f0872b06a21a0c6068c170f3219d44b4896706562e044fc8491176e089c16f8ec914d64de40328c13182205ec8bc8bbf181e0a9c9aa89190621033e0be9251068e4b4460a8be10b4e0d4404f8c1721d20be40c387b713be0ee410580cf0f4619d43cc879f0d021a0c33e8fd9160e46446d18c0d0d66154c6098c1901a2203c02d947902f6304446588d70702202c45a814f2a465752067c17d24a2305404f818707720be48748c17068e0c4c5db8315019e30643dc95a114d646445c08c0f0aaa56c218ac00f00363bda067c17d24a230540c389df0416033c10f8b96819f05f49288c150f6e4b445f085a726363b2414c8c0d2b0a033c33c8c1302f61cbc8d98a6a862705f49288c15013e061c1dc89df182e1edc9688be106a21d7c11380c1181a0b7c764829514d630640689585049211dc60988cb02f61cbc4248803062a30441538bbe85bf003c7db428d813e05f2139c0db047e254a0f3c3410df9061e06d89532abe20220bec18705be061c5db8325099e05f40f38cf50ebe089c64a867504e6212c60c835118363034608872b0b5a1b744704273864a089ca69824903ce133c55f83130519079e19281e7044e534c1288be083cf061c5db417d94d6061c267832504e6079c5f0825129a6089c55b8bd516ee2964506817d17a21fa45e741e783ce2afa146c36b1739079e5358187176e0a345c0418794d62afc10084cf02a20b6c2a8832514262e0409781e727a6061a0f3cb8118362afc5f0834d03ce4bac2d288350ffe2c3a2d2ca3b16b9061e128927529a61e7c10f822905ba0a9c19489d7030e499ca604551864a0cac78d93c084e709cc55f44cf899e2afa192cabf064a133e3a2827384e62e02192c4cf13be2edca6d8b8100a60be455f8a6b060e04bc0a883250f2a1e7c2a8834d17c21f441548d7701d915463cf874124e620d460980cf0b522032267cabf00a629ac5c094db025e089c415830d0de20d34a948f2086d709cc575432584e6) (ReplayFast.packedGroup 6 0x36ec1c4886b118e21bc3ef857f1b4e0aac68b8049282115fe434887907f652746b442ab8c7e00cc05285a90b56169c33793cd194a43a43a287570ee21d8c6db8d831b26066c2bf84dd0bf603ec08182ab0c2117ee25584a524a2112c45d8ad687ef13d46dd838910d221e41fb8da70bf601f431e8dbd16e645fa31ecdbb07121f0c47185fd229636ea2fdc4f507c50fde2d683fb07ee35a43e38dbc89eb21f405244bd87120dcc69244a38d3a045c25e438f8c7e44b4335437f87660de63b584a285d3316c76641718c7a10f2052c0a51a7205c46df81712412379c0b8837f1c0e0de427a85fb1c0237e41748dd5071e524468f438f9bce05c462b8dc70bfa0dfc70085ad120e0eec3e188e322950de60b88de722420de46fe81711bce381c2d485ab1bda1a541c78dc707db0f2489c437986f214346f3817107da347a1bccde702e23b2c33184dd06f2347a331d0e102e10de62fd8de7035205c41bf8e070b5a16a42d58e010d0e198c6f6869506f20e3c6e3466389fa1f8c24d8cc28bf7379c0b891211bf90de60b88de706fe381c1e48c5718b20de426e8dd51bf20ba470043738b5a16ac46242e9883a23020b8cdb302e2381cb1682e902e237e2174c37f1c0e0ba4017837285d30ba43f2837f035213ac6ac43738bf63802174c17106e60ba43f28de706fe198a1b9c37302e2379c052837f1c0e16ac03186811a6236f46db8d49020203e43a3803903fa008c0a4836d22d22d844a9959f1a322da2340c8030d0117ee2fd874a900737e4275c42f00890dce40181711b660dcc340842f1bf10dce0138e07025a13ac1bf8e011c0e17ec1b9885f118e589c6fc4803825a05c46f3837f1c0e0ba4275802f1006198e07f86630089200e70385fb014a0dfc6a18d3d0e9710bc69696268cc7348c2178d2685d3379c0528d3101fe345a0b8cdb30fca379c70382e91a3e00a40b88d5110061d2c5a286631bda216429d87c3233a19d42248dc68e970ebc1da83c11b8e1d2c6fe41719a3e00a41bf8e011bce381c40583af076a0f046e38dfd0c0e552c6f684e50fde37547338449020205c2405ce07168a552c6f64809805200bc68a4171813605c23a5c44913e6026c25085c500150ba63f28de701fe0ba41d7874a90070dfc7038e011aa2375401784f10fdd1ff607f874a85d31f9470382e909ca13c46f6954b1aa10ba61bf8e011bce1f9407f80311c0e1ff46a8802f168a1fbc6f682e91ba91ff601881c31e4a050a174c2e90c4d1fbe32988752aa91f9669c80a59bce1a0413980a48caf16a432b8b468fc713f41bc40a5814a36ca3e8d35b0f2e27c2052c0a50e2d1f2e2c4820f22a650da3c3c5ad0b4e331c25f8cc0872316b42d58390814b0dfc0528e008d030dfc70040a5814a0f241ea83d71b8e1f2c6fe40a59b6602941e78dc7075e00b434088590f8602941ed86751a3d02966fe83af1b6600b405287868f971a8468f47879b8e124e3b58680814b124c1d78e070bf602943c3837f1c0e16b42d4962d1c02375429d84330892322a3c3ce070bf60294016837f0b5a16a44ba885f1c02375446384332c4e11246fc853b1915124e1d78e07005a2d146f6437fa78a34e41bf917f1c0e1e1c6d985fb09260ebc0528dd48f0f379c249837f2c820f541e483af1b8e52442d685ab0f0e0e241c580491a491e1e434887907f6515c6b744938e2e36cc9e284930f0e34e23d6c7690ce51e1e20d80448927375431f866f06ff4f14249878706fd1e6e3e392528f0f379c62b863f29221c5c5b9849b093e24fc66386ab0a550dfe2498e07278a379c1bf871709250dfea4885ad0b52169c5b9849b0792127c49f94c1199e331c9088fb1224e01c4265930119820dfc66c4085810a587c89e88aa8c834a245b944939bce124c3c38045083637548748d890c8237f470387870c8243a437f879b1b8e112438f85ad184d1e1e1428e0721d2360c6c982cd0c82336c6dd4641a78a1e1c3d684930c8201143d387891b65190632090e9291219aa320c2630c7e19043e58da71ad20fec43f882711fd1f2e022863f09261f0620d8dd48f5b16b42d485a716e601f424d83cf093e24fc6638cc1271e333a3cdc3b311ca0e223c4c4311bf11e1e9e28e071b6658b469c84e51bce1374022841b1baa2dac6f6476ba2c60e223a1c7bd27351d063a0922f28011d0601180c90b52169c49144eb89d613c46aa472587660e22391c4a118b6170c7694715ac3604543e5470188320112379c02318c10d7e20c835f2c411b6e3e6961a86bf448c1af468b805a1a062fc94428ceb16b42d58049076a0e2a329c4192c4118de24d8b728b5f3c742d790788c3718dc83a45f787360d822dac3db095516963398cfd0e35155604180851f2d154612194de8a9f0e3485f44538f36544c22984a48a7f14b43a14277910a224a02ec27700ba44c408844efa1c20f8a0acc15924cd13a673794ae89c3341406c44cf841a4b4c07f956088ef162425043f1923a0112184cec529fd0a7e962804484e710cc022423183f61cd4a5642098f5e4df2100d49f006600e4082414f829e0824561814723a6008c5918c3118660cfc06d8c0f04622ffc10086211e2a0ddc79b8f1721d239346f742318462008c591833f18622e14537830925f62f94617832f12a108061188a6f0402008c5918c3118661ecc19f8bff0c42)))) (q (q (ReplayFast.packedGroup 6 0x124c654841b279a3752249c0a508b216348074459801e169c204858d08b232645468d51026a2e6a22cc085097634e2204c0851a7216a42d384bb19510e86007808506ce34e42d685a90b4e333c1d08c8d0866102429d858d0b1e33049e683f31ab110266f385ad0b4e16a46678185001e44bc25343a18b4e16b40428d390f82323219ac49b1dfd0ca61b48ca8861f021469c841b086237620ebc0851a72029420d84330862377c1fa8dd8801f003c019c0851a721f04022400f8066003c0e9c6f3008905364f88797061d017629294030a4d003e01980a5001e13fc0528de70c7e076c04283670b5216ac335917f21d22a943ab92150c6e1a9c225844929ae22ec02e8c7119ee075c677405d8b56169c0a681e9294a30e2007c0a51bce18fc0ed803300ba1a8c8ff92070a8a151c45d844b0e0e571c940800f01ae286a02ec0a51bce18fc0ed803303a601740f0c63722fd076e3b1866a80bb02146f380a50066074c225805d03b618fc9e687571175076e2d585a7081231ca0e9c63f242a19aa02ec63f014a19ac3dd875703a607ea019cde7014a1414019844b0892017424c8329014a379c2e1865d1b8e124c2fd8dfc80bb00cc05280851a7216a42d585a700ba3284679843302bf0ff46528e0080bb379c0198449089601740528bd90a0a04b40428d390d66076c3c285a728aa115c3cb85371c0210cc5468bd1130e32ca019c0a517b21414019812d1a7202142d685a702be078419a8c8d08660294a2a84570d3e116219ac12d006602942828bd903c2379c0af852703ee13d20f0cde702be316c04d83350b8a170c0f08c6d29ee148a19ac0a5010a34e42d685a7191a10cc194cca71c0107860528de70136199c62d8329010a34e4359878b0b5a07840ed87850b8a170c2c4858700163b4c70d8e010866321c56e8bf319260cd43a8405d814a2f64282805d227e057e6f380851a7216b42d485ab198a331c65e8c890b120da41d08c6480bb02945ec85051bce02141b385a90b5611249b7815f0812017464f836919c110262d585a719420da4671405d875e2f64224936f0a820ff42a1844b0a0a17142e18587093a3514312815b265e01720afc0a51bce141431e80a517b2379c224936f010a34e42d585a70932126c65083f5097500ce6f380851a7202942d585a7220252a4019866102be2f6457492e7001e18f4204844909324dbc65084bb88663802204c09b0812199c25d92b08c7b02945ec85ad0b5618f489f8c648c7b02945ec85a90b56169c224936f18e2318c639415f9bce029488094a9006616a42d5866302be4e4c340863d18e1057e0529101295219840af4663814a379c88094a900661984973800f0d4a1a748ff86f70e46198c01980a51bce4404a54866125ce003c34e872311ba48ec37985ad0b4e3232391c0a522021a946f394a90066198434e924d23fd1bce0428d39086610c4705469d8b5216ac2d393930d02112424c869c8cc302942d685a90b56169c28284ff272644fc6798cc5093231c2019c0a5295244046f3808506ce34e401986f309fe1e2433046f3814a379ca5486a522024b9c00793430dda1b5c39b87b91c56190c22584088db752a43529101256a00fc36b88e926860c147c093868d3b4dbc67946818b5a16a42d5913f1989057e0af800f25cd057e352910123fe1bdc0af8681089214aa340c4a10cc7102475686428cc316b42d49393193e322c31ec44926dd00ce1d786a5220214145ec92e7006617ec088913f12e517ee36b86d51e6a3e42249cd39010a00b41d98492854b16a42d38d09054a341a2bfc0a7144902166d980850a930ebc38b45218c7e0e3c9e687111c49107e304862f0c7e3b0c335430f8f2a0c3a1fbc44900aa1c8a1fac76f1dfd0e862d685ab093e12645768c89014e2822155c589030a083c0e540859b66379c04280a50b5a16a42d585a705560e842a983f7083e0fd463b8c6918e626140c28a0b1292072c1cf8f4887eb154ca1480a507920fd220fc2ab285216b42d485ab041e072c0c2841f0792126492093a11989107e05285a90b5631c41bb8d131ace45e21fbc2ab0aa650a405285a90b56315c1fb820f0396466c0c2849918e2344c29343f78556315c2a99429014a0fd61fa852700e21e0a1d0c0a517f237e21c4c4990b12101a155c0a51a72524415583c907aa482426e84fb0712345468d8d1d2c4612f21c4cd511b8e0dce1b9886b0db637b2155c0a516da0ddc68982ab1aa2065c6fc42ab814a2db42d685a90b56169c5698adb15ae2b643e8839f18ae1522042c0a5071234e415580a50b5216ac2d3808507ee141420f844908a200fc27a8c7718e60e841cf818d023e14840d6814a89eb00fc28285c5293d107e2d68bfc87ef34e405282ab07ee021420f8d390bf636da20fc2ab293a196a042cd39055618f401180a507ee36dc1e88d171a7215fc6de84f51b4e107c042463d9a7202941fb83d11a2e18f40528da70a0a00942d686610de636f2330d00f014918f69ed80a5256a184466a82888c23329c05245fb9b7a15fe21a804489eb1124052923b279a51ac91587570ec64fd4351851f0cc10fde1e4893085570294155887d1b490aae05282ab071321f46d542ab855613d41c482431a2d0e26012804906e621bc3ef93f8855713d46dd85fd07121f0c47182ab229636f2155c3f709ea) (q (ReplayFast.packedGroup 6 0x43dc0e792d3295d061e1a38345030e48bc3e391f507e1061e0c38f27016905961d38165030f01f418e41658b2e163c05a820d24a21ae4121807900e603ec46183470366065400d87610eda1dcc3ba8023008a09147488c5d02ca061caa04195894244645cc410d99ae011205ac20d2376036c05a820d021a02fc8878d53268a08d494a415f81b606a2083d3e512060a9c7ab40a3804626d40518245102102960118b288147021401182f91652008c0d08151162102160118a4680b33b943438ee6801f16bc30d40059cae39d42768e288007028c0af8e01010a37e46f38005001e0294019800309ba141427b8d5100b200bc22487ef1ba9000e6f38005001e00cc0ca800300b300140078de7079e181c30e8106800706540428df9014a003c3888059087a1d64385815f1c02379c00180050c0e16a42248dd508321cf464f8caf0b42195c0e181c7085506560428df9014a003c3888059087a1d640af8e011bce00142d685a9259e065429e85c508324f0c2288c8a80b3379c0428df9000a003c1e780a51db2113c02c84a1020e54dc2e286a309ee2c04a98415f810a37e40078f93014902160028de7008a000c20b842f1baa2e4c7004005800a371a007c0a302be021400191c71bce366c6c4800f1aa2059c1658a5482bf37f400180051b8e379c68f893b1baa057c9e28e0082bf008c343835e810b08fc68f8003278a08cc0518dfd1ac6021470040a3800a000c6e38de707da36ca042c5f507821a1c40a403987a2556a019c6072861003e001803903524ad408080f9017e0db2002c0051bda379c05286a3010a074c00783810222028c0cd81d702be154ca1a8195006638020afc1d301462024042800f0702044425e87c310b207842fa837102be35420f0c0851bf9075e0e980a3101202140078381022212f43e1885909ba0dc42fa8dfc833702940cd800283a7074c0018031000a02946f693b71aa1074e0518085000a000c6f68de71bfa0ecc392837f10d213742768879032a00cc1fd8e01088235ba0cdc039276d0216007838100060294042819b0d46074c6f5817107be01f45b98eff0f8e1d020e9c0a503361a8c0e981d702e34abc0b885e50c0a502c0ed930a82e34abc31781710bdd075e0428e0083a70214700800303a6078433987410936075a0f0cb730c6e075e24f861883a70a04a2b419b810a003c0028daf1bca37d41218d1d0cea21a443c819b03a637441fd87c71ad9074e00181e12801066e002800f1b5e090c68e867510d221e443787d5014a1f1c6b6822307f6358420f8dd0810b090c0078de7033636cc2fc84eb09ba021400280a503a620241b888590f8619d468e84f71a45074e052850509fe37c20cdc0a31a3e021401985f90cea1f0c42c8909085e00146f68195800637e426c8dd48147003c6d94085801e36cc1da8d1e806716b42d585f90832194c5a0886507162164a99400f814a001400190e109f637b2002c003014a12b400293cf1bce37e443e91391aa252441d784e306e6347a002cdb30006029400284e709be379c6a880cb1bf1001600288590f86003a002c5a90b5600ccb0d84a3096e12d400285d706e20ebc1da80031bce354468f8d7d007245140f7899c80672274433800f8cea0e443928d1f1ac608f46fe4003814a34e40428de7001e00cc0cd8dc700063544273961b06fe22743e68dfd10ce217c33a83911236347c6b18e0107b6107a001c0a51bce00cc05180030b8a06546f6419b814a379c01980a3000617140ca8ded014a379c00180330892028c62d85c30b8a026c0058ed30fe20ce41fa83af001e021469c8d511c0210ccb0e41958a7631b441140a3801e354469c808504e638046fc8003014a00cc31f81db2482028c0428d390b5216ac218819715be2b8c0a68ae081470214051815f89da37e2051c00f1aa1000e04285a90b4e000c0cd8c77065216a42d3800319ce16a42d38003033631dc0428d39195210c40ca815f0145066e2d485a703a6000c57e85ad199e379c69c849b0afe32a20cacde70b52169c2d68003199e11242d58cf3014a0ebc6fc84f708ae0a941c7840882bf000c0e980a50b52169c65492a1061d028e2048003808a34e400180ab010a10cc0cd85ad0b4e028c5aa815f0c2238020afcd39010a10cc20d800f1a96377c0ca82851b29028e69c80850866066c052815f1a721f0404240038336074c6f380851a72029400187910b5a16ac2d38ae515f62bbc21980a3135a126c5818a3f15b60da457884f7260a2ae447d8b0508ae31fc4bb84492099028e69c80850b4e074c57284330b5a2bbc4a385ab15f6066c0078de7005a0d9c1ab80a501d2028c25581d7075e0fd41c9853b1ab237d46e683f30e2a0de40248e0f07b6349a0cdc02303a6379c04280a50b56169c19a83a10936066c5728afb15b62a8c18786f306d20ff4225852115e2076c335855f0cfd066e1d0819b008a021469c80a508620c3c3798d9f07fa100a1d0c1d3001e021469c85ad0b4e2bbc6468a9308b210c40988d54866b124c0e98de71a72169c25583a116e61bcc19a8ae4892734e413980848337003c69c81950336355222cc00f010a0d9c2d685a70f0e142c66043a195562d2219ac00f1a7235640cb8e0a83a711640e98de7001e116405281d10ee20e8419a83a70955116605284590ede021469c85a90b4e) (ReplayFast.packedGroup 6 0x1eec3b785c8807b100c03e924522d6127c10887970f320f941f382ad279a19ac83085e50ce601f40848075007a02dc1d6851119a1100e201924516e6515c20485cd082f07b41dc440988064914316833c88071eec1fdc6731dfe5014541433d867a3bfa1fbca8712fe2a5423789a087e7008c3448e08876b07cc75943b394be1954530431f87a20fda130c31f04c10e9e2168044874b0b7c76443a181ea36621c8c8a700890e3e053804487171954022437f84be0d221a3d25900890cd619a834714710de6acd91d886e717cc899435f8602309a1abcb8314da0bec5dc43558eb21d940fd4347826204dc52b43459c52480c7394335826204d4557414b807e1b5c033814a84030574a90418d828e0834100415d82ba06348dc8954831b1f840aec6030f32269c4aa8e15093a08443cc85cd048a154407c815d017a005c13d8bc482bb090c3cc89550c06154405f87a302ba004400d9469024e063416985a082bb499ca6f4159927e05740ac40ad81d21554056405188961282027cf6700a2013a194c55714c50c96284869709b50c764a2804486331e743758f8c862f20aca17430f92e627cc224800d002e0574250809b0b8a27f2185d18b001d06be03380c8809f013c0d742ed884a2c5a172c00f00890b8e5b991e0855f094480042a58d4a0a9439b82ae854b0a94352823f021228a406742a58d4a0b8c15282e529163a4a172c6a50f720b8e8798632855f353431942a5854a07a40f59011055e088c0338023064e0a2455194a905c61d9439342e3848a278a157c6a5054f1f1c06742a58d4a18cc06d82e2851b1eec9b442238ee6088c1859107062e119435291eb23da0bb40d042238d4a1b543b987670ee21d6c35282230c4a06849e382bb19764bc418b801b18de1932111c22304890a0636a86ed060a0a946e542238d4a0d0c15e801124721a941a182bd02421dcc94382b906321d9c3b8875b050218940d08b6705da0a9c14690110446462c83042a7a63624bc1f842818d4a0d0c15e801b0ee64a1c15c87710daa252414083f104471a9415e8121002e0ae48ba913f04460c64146901100fa14c2111c6a5055e1d9c3ad82e50c4a25243b9877111920a9c8e38377061e0d0c111430f8dda471c97183051b9608dc76742a7855e1d9c3ad82e50c4a0a9c3b8830b051a1a9415787670eb60b9431289490ee62324111c22307e10b9635293c705760d0c008821c855f1a9436a82af0ee60c2c23242af8d4a0abc970834329de0af2157c767061e1d6c35286d503421bd4172831d06321dcc1929107055e0ca49238a43043a4ad4971800d1bc23e345d9894b08e204444d28ff886531dc43b9828d03390c961a194a906a90c7635286d50dee4aac0d042238ee61d9c35282bd250e088a150d0b71f3642e41508ee086171a9418582b9061e068417687670eb63ea4033882b06910c3e35291ea86170d0c97042a786860912152c62d0da90a36033828d06860322146c6a500ce3a6a140c7670eb618949778cb08447006c658828c83372c945948b2d136a4e6459540af889e0e92033c0af00ce066c3b78771256a4ab2001c00315e907be00191b28327000c0c941e180064eba076c00301d9075e001879283a7000c46f41a18ece1d6c0fd419b833602bc8e08cbf033b2b9c022419b833632fc0e98164833702bc8e040c1887a4ada057c0af00ce066c2cb87650eb208cc06086d50e1a067453e40c1843608cc033869f05be03020cdc23321d2066a0afd0f702be3d520cdc347160e0a5414c827b21ed030635286c91d1102d6972918a812b2674a034067812a019c0578244812b019c05780b50182019c9848227242e25341a28094816b019c05780b524a2066c1a281a103ae57dc87380231cb20c944d941d78336019c05780c103661c7c1a28237012906ce3dc8d348343030403381a103661ee43168d2a836747640d08067015e03040338cbf23823aa402241a183360d1403380af012a08ac2088a190025066e03380af018202d43bf894d2c7a066c185862d0e35066e060877f00ce02bc05a92510ef647640cd88b3256a07420cdc0232002068495a8e6c818303040e9819b0366165c05a920903ae0434b1e919683af00eca1c93c504ba47a47ec829683a7163c8d681cfa45e24ba0cdc067015d030603380af0b1e019c05a925123e6066c3dc87692622129c9178781235a0f2412e80c0833702d40d991f300ce06fc0cd41c3a44e270a0dfca670615066e05a81b323e64944a78858f00ce00643bc819b26121cc43999105094e1c6c9178781235a34a41e480c180464e2406041b38b2e48240d981bf0eda07141a385970b1e02d492884a7150238320d9c775038e0d141a385970b1e4c5c4979209021906867b18999091612345b74067a4a202d465f806704663bea033d1bf0e2e019c1198241047e0f0c0228717016a396416f8ec9068e335c7ec8e8e80cf08cc03394f528ae4b247984067860a019c06b8233043a004406b87b9048a17849a28f30832b008c2424067832a019c314870f29c5066e39b95ba832b1ee40ca80b529d2260c00c92170dd60d1c2c785972a264b8470641958f9e4ad41a3803f00ce567c0ca898313a106567948018830f04fc97f40b5816a02fc8e040b5997e02d418e416586c2011205ac165030e07142cb80b501f6133a0c3c20d030e))) (q (ReplayFast.packedGroup 6 0x3fb40378439201640247fc80071c7a508c47182350f8621447b740f180de001c71e803701e210941bd40f19d623fe4079806f20121a3401180071c7a00dc4df837b1ff201bc21c842a80df001c1218e3c800f001c80480491fc208dc7b7804701e2402c03783a11ff101be0039009046e01bc0b8827b01ea3fcca5b829482e301247f080f12016001c804823702e235043808ff282e309140039009046e0a5207ac0f1201601243808fe081e34f1403740c782e256cc36494048093001c8048717079601bc8908ff900460124805828722fe100c34d808d848a1172024c00720121c5c1e58fed046e3dbc300804900de44847fc80f50d12507a037c06f1ff202347f083bf1d62109c0788007201208dc2e98f6e811b01bc046900b25c2190438b406f800e40242c08007201202348058eb11fc2031c03782371ede160c7f680450c0e3f847588bad08360c3c7f940c7811a402c758917f22b20112046ceb1000e4024214864f053d001e12e8617018e109404680072016018c10a821b07923f841b78419085e4b147f9900701261e9410b80c484bb001c8058ff904ba0e9c758425d80c6031c30b83e700864bdc7b783e500be184c003900b1ff21a14212808d050606a47e78f1301ea26844e682c5025e569c7d289af0d4a4b3403385ef25e628c2063c0c7000e097438b8382818f031c12ec46b000e0dbc80540c7811a001c80580c71fc24b1420c842f04f600ec7f99007012652dc929922f18de11dc06240c7800e402c89c8eb1084210c47f9408d811a001c30b80c7078211aa063ca4d00462cea046c617084a031c04642178712129a063c0c71fe6185c21280072016085462b8fe10cf6546c75840c7800e402c063821507922e947f04215800e402c30b80631fda0f8c350825d1d61031e30b8425011b3fe400383f32015001e0038ff9042a02348bf84150089023610a861700c6001caac8ff900460914299842507ce00f4063808d1379085610a82871d6108560038ff901e2028430b843900c655644fb4007a5ee3dbc30b806307da3f8401483c10882098c21c827d050e3e247588971042e020c003841b175a3fcc63a8fed009235cc10a8ac50a2a043c25884dd166e400a220c3ed1fc211049e28eb08883008c07780070836332c33743ed8c2e1c5c021843904390976804913907da0ebc2128fed04ba3e2431a92e10be2098c1418fcf0d0e292447388f12c2e197c806874d279e401a21cc42516e510c662b86a11fd910ae1d3900a885316041d38ff8884b01f41d780e9201210a4153849b084a402c07c8247008a10ac7f090d9245210642748ff31d8a52dc14b442b8d0e0fb47f68a49054723b441782a2885310ac7588429278a402a214d0091ff21a3403e861f08563ac421880bf016e09ec14180451f9e10a42098aa7200e3fcc63c8326886310ac8e08eb0885701f48b844259d62402403e8e3d054e402c212867b1fc11096804807d1c7a009407482a70792402c42a8fec883f38c46998e8085d31264174405d808a10942c8805d0a1652940f59211083e00f436787bb029a5774215932519fe003a215d1d9060e3aa48ce8fda80bb52940f59211083e319c2c883c909f60172212cc670b2249440a695dd007a4ef40f28045080e2d94a5281eb2422107e2c887bb007a36120a6c5850299105e3dc8edc881311fc23442e38a9e0112156c54d0a961e7c0498cd310b5074e45881d2854f01bc6dc41db80ce051a0a2c95b0089035e970806f96e6035ca0587c700fa01bc01e8287050a53049e689351a6e05144c0415782ae2d5a06bd0e9050a01bc06b82e316e5035e15383d501ae19a45b987c700de076c9808dc30d46534c93f8b0b029d0a9e06b82a7055a19a45b987c700fa24fc90483e303b64c04351869f0a524222156c66916e61f1c03e80b7017a438427781db26021a7c4a09088854f2dcc03782e281af035c3348b7300fa01bc15383d5055a0b8e4b5879a855b157c12342a78a26076c9f540d796e61f1c03780d710fa171a06bcb7300fa0a1c33494c1075e176c03782a72602076c01f828701ae551450d836283b701f40ed8757082d0a9e33487c70bce0a9c9f585de854f179c06b94772a8654ba037c2ad05c601bc1538439028d01be20482e3055a01f401e806f0ede4f342cf940b0b4613dc7d88287298101be15682a7087248240378b6b003e053a037c2a708120ab403e87690eba1f1c21c9209082e4c04171803d0b36126c037841f2982423c26594d3211208dc1f1441f80fa1da43ae87c70872482420b9301016e02f45e28738882f18343f883e2854f0ab4a0282a688130ab403e94ab01b20ab41718821028e0ab417191612956102403e8a67007a2084208963d082e45843e3859b28ce104411b821d2382004449f82bd05de476478980232b99105e3d687c7007a20842cd94672b8e19c403e83e314ce0874006801107560af437b851f23b257cc40c8b848813208490442e3855a105c03e8920855b00f45b98eff07ea0cf4a2b87ad05c61bb43758a6700ce2dcc337863f2b8e3bfc3ae84110f5a4584253829b141e48fc33b8ee303e6423c1ba8eb8807b00f45b982ad25c20a6a156c40308121c7c01e8b73055a1eec19e83ac882f019c3394409807a2dcc15687bb0ede0eb62e69457082d0ab601e8efe805700ac0138e1680eb) (q (ReplayFast.packedGroup 6 0x280a082c0d70e2d02461d781050122008c3a2813120c648c43178b2b0c420e2c868413181221adc082802326ea001c595862121a6090c3f08e7b00d226d2048c1050e8a02445bc4105826204140c6938d033606960118b2a833701141228745075e19545ee86730d7a0da486a8a9b06ee5374721418d8e8a02940cd80910319066e3d882450046549c6118b10820b008c551810503360694594419b831a04c63a28090820b008c551812f06761d143de834f1e4207940a38105136a490c3ff92472ae619cc5b18407008a140c221410583ca1e843a2834f00462a8c1d780e900d24c34997838f1c2d037e0518023090a06bc0cd80a301be2de40428305042a05448008099014a0be40118b2b0f6e4a7472c81050262071c5a98bdd04162c94375821700464d6c1c88b26842f0e041c98b2101a219e497c921884171edc0a886e5296a1474031838125c20f8a0d7c19b0146037c5bc8085060a08540a890010132029417c802316561edc94e8e59020a071c5a98bdd035e2c94499826d058a21020d7c245004606bc038893d0ae60e045908b2701a219e4a6a41af83ee26220cdc0a3031b008c4da40dfa002037c08281c681bf1bec3a287bf01460be40c68245060e2fb41138bbf0dee037c14a81fb0c9209820c6c6fb014a008c35b89b50416066a098c10505f2028c0118617047618b498d89bd014a071c8008b790d6e2a840424105848a08cc14a931b0146515c0d784a7048a0a540228d411315028e122881101460c1c1228811020a028e0988091048a3254115822924a61ee405182170c5a063464d92e129cd085e0988f40831b063406c4131848a32541198130831b522c6e14131875e02440338245192a494c3cd8131031a20c42ea837f1bad06361228811020904c6048806725c60ebc1228c95045608a492988110f36008c09893890e2e0ebc4b78e3f075211240228ec521f104c69718091075e091464a822b045204c4970811082631ee418c855a812302441228811060e09144088091020b008c04291e5000d02460428245012204149c692e30422085c92941058122091464a822b24a64b8c0828e8701b10416971824524a6041451494de820b041408092e3041a008c55181eb01b616cc19b92b51e423f3c0b38b70820b4b8c1068105021238444ae4105848a008c233810928f611f431691408123036c0c68090817707f42d8910f020902460a7824524a61e6c04880a301760c2409842179d8a537a098c0230f1e2a8c09885a31ec2221431694c71ebd02ee12280db295e438410680db192a08a4a5792fd024e5324274814f04561e6c13b862d0755028e011807d16390246971814f008a0da411e8023169e0ebc10b8245192a08a492980db014608342749519295e250c3969297017641d443180911e19028e01183af08fa03a455181310146008c40d8f12847b011410883af047a0df494b94de847b091464a822b045208f411d8d05236a0ce4088423d829e0da41228c950456494c3cd8023047a1afc7218b2a847b053c3de8211048a036c3a18fc7003d085e1228811042b008c58841dda3b2001a0e3c023165d05c635b870482c756cc3694161847e52449d881712766058438f85010c7240e458d826682c31c5c0b893b302c64ec403e83d702c247bc280903916a2099c63385cb0b92363c0f5879710e606f6532800682c30f5c03e81712766058c5a88161207105c638b83d7079a4d320b1c163279501360e88a210099058ea48903900fa2dcc01e819482c311b465b414baa22332209ec11f0d46052a091c285043902a605380a9154503d600380f50ed21dbc8ec81230cd207d2091c00701ea47643ba876f0822515c0be871f046e3cc207ad5c12bea19ba079c33514fd03c6ae68f6881c30c0400340ada6ea001a041c1dd02c62292037cb3d008901360118aa280730b341658f5c800f00dc00392e31c7900de01b806f20123fe40038e3d0d1a00e41d7807d16e6402c2f880831ede0134311827b11c609347c44083800e08d471e4039800e38f411a803700de40247b785ff00720134143827b20163e247bc914a809b01bc8048f6f0bfe3fe43468eb101e233ec7f04039806e001c71e80f327963f8201bc0071c7a090c0038e3d0072011401b949101fe4b1201cc0071c7a00d41318439050e0a1413e837b006e3ac47e78f891fc200e40168ff3083636048ef80ac80733f8401680a1000e38f401a90090072402c13e863f008a3e245d68083063e3fb42fe82351ede013408780e125a900e61398fe0806f001c71e8037075e4f2c7f080f3094a011407a8cef08923fcc20d80391d6103d60038e3d006e0ebc9e58fe101e6129411e931a81e73fe4037914c806f011407980071c7a03d47f09491006e4ecc91c93cb1ff24d4c21c900b085a104c75888991fe503d6079836701ea402c5b982871d622eb4213841b1ff23fcc25285c50b8618fc9e6844b089a2cfc6528591278657cc5ff40f586ce001c71e864f083210bc1c192c51fe6401c049862707121ff2079c0071c7a03cc2da94912ada12ac25390091fc233bc21c85f5201601149628419085e00c47f99007089a024c3138e67038e06c40de8f3b03223c4c7e785612232445c0b08d710246043c7d289ab058a04f2079cff900de28044fa8267087203cc1c1804481e710ec0038e3d079a) (ReplayFast.packedGroup 6 0x4ca402d4103a5c208fc00393b302061c7c095871700fa11040a790b721760a846d481a91e8d053e38b807d276608fc022800702061c7c20d94ce82574b8471c804504fa09eca2f898a824f09645684103a41208fc11a8103024e124c00341278a024b840938279276609f411a86cd25862c1c9e583cd0c2a29f2093c235024e1b348f64127834e040e11a85010a0e4b849d986cf289608fc021827b04f2074409582570e4e03fe057800681f71a1c54240bb86be2e0a03cc0072a820ea437f841280e703ec96a9491008a1f1c03980ff01f6040c03c80bb013a0d8203cc0450f8e03fc1b0818100e601e407d8103013a1cec0a780210176049c00f418d816247620c0c181031a069e11a823f25c6124c01b418d848608fc11a94c2830303ec0c086c9031906060c086cd01f6063694192e283034b949a1823f046a11a4003412b869a0c7a02bc2c900ae3f0c1688f0281c70ecc022402f81960904003812b030200bc8ec895502c6253c78a8a430d8e370421c850a805f534c0c080cb005e090400387110cb64c1c14a82930cfa038c75581f70d8a486c19b41818482001c316930723b104ae02680cb005e09041218007238e47040d485df1f0a2204282820b05de284a065c04d279e00bc12080070196090c440861f25c2482438b850709f60f2c095862d055a1a94218845d0859032e9e78241000e471c97081a9019606042498033082e4d34b1b826708d506063168629252e20ac1e940cb8482019c89c862d092500be8e0802f000a4cea017c0bf238e20ac01740af955a01b651b82fb156900be1218005046e00a438587110482001c314821b1d8628441788db507a64efc35186a51d5600bc2279536805f3e641384029805200141208007129e25540b1806714863704017872700672ab451b8301159900be0028955129e058c6e0824114863c543178609006600a400391210a1609ec0c0846880530014014862f0c12090400384b123b100a60148279046e001466a8450805318a4026813d046e090c3858711000a00a401f89310482001c14486450912063417886db117a08040578eab1f6a09c423b82bf0622271a014c0050052058c03393bc80531c440658477129500163168241000e49fc0268241075e0f3c1ed83d523b212d416d84b1005200bc0028e2f1f0628cc0b38dd30bf208943ed8433108e3a5418191c71ee900be01790991cbe17e4519816700da08943ed8433108e3b5418191c72055001601781a7103a1f744308dd31cf217e43458ccd06e2387420c84dd000a0d1426c8e64805309048ec84b1075e0f3c1ed83d5096a0b6c77c8e291eb63cf40d380290bf22074430837109ba0a0225ac2db1cae41647bd81a7103a1f746e98f33096312c46c7806728ed12c6996849300ce475a251c1d102822712140d1d905024b9435284688727181c1c9862e8927363c9fb8468891318a438882410c8a34fa23fc147080511de314870b0e2209049178683031911d6977855a88e7253c399843c88df1b248f5855a88d740e47a3945b03324f3c85a412b87aa0f2c440861f15324384095926686db00fc1b6441f883e3c4a234c6c723b11196603847b13b9117e033859a88bb46848ce4459877e4674403408d894e02321fcc343257d04a609486c2872308ac98d431f95a2058214dc29b21d2037a098c39102610a6e87486730f760a6c64190e909c20a6e8749457063e0a6ca0b431fa1d2515c1dc90e90ce61eec96d429b81ae0a6a00ec7b90baa0072176c147131e3c4a0a2c61707c9031e43c83f8811b099c176404d818e0a9c5b98245009a18b41538b7320c6090403387631f2618ac18f80c9203a0512026c62d054e2dcc8318f930b0201d443e906300ce0b7420b858122fe1764046804c88a3534c98d8295052612a43cc8d0a88830a9c5b94439a2e645d474e941c88630be494c442f803e0cfa216d12b22ce472a077c33d0f4d016658480ef00b110ae37386b0885319e43db932a884b103c1c64423a99e120c625441b890e27b2176c2ed0089105e1e595ac85370a9c14d4415882a122c2468a9c882b2684244899e8433553c10c44139de210cc83d4411859604ea207c68703490c5e9838253062d100e75e8fce854f36e415382870c810fce3559149098613049d143ed904a525a1c7ce191c3e4612160c38f0581082610180a704110efe77a8f01206e103c812400f95ce3f940074359835202fc1ac43bb99923a1a1d5cbbf060d0ea66c68006874f164401e88c887430eec524400d801a2f120cfc46f033d0e462408c6a871f00e42b4438b8d9e105a16ec2dd0191013e039804e82bb127c0ae40af8c1602ba1c4c66909a504f627f813c86434d3c0c186ad06410e0e3dc8c5481cb0394255437fa4a628ba1b7c1910acd0c0e1658302869f31740fd434b9b8a1be20cfc565033d0d2604b86d0867713c43324339883220ca19bc3af1ec90cd62b88044863f197422f431983d607dc7fe40ab8152270405589b0861f126463343098ade2c4a162c34b00ce0d2214fc4490942026c62d85c50b86002c76942098caa082213bc9d309122752136c0c72721098e0fb8dc884c33b240b2425d97122e4429a8aac849b019c296423d8bce1ba46e542178c525372105c42315ed06be11994d28337227c022418d83f6475435f871c826326dc2398c8f08ea))))) (q (q (q (ReplayFast.packedGroup 6 0xdc0048447019d00de0148025000a028c03080fb28ee012c01b849b0cce35741444037805200fc27c9477028e14140f2804b18f21ac407d80050b3e1e84250803707fa025417c8a110e3d025600381470052141409d404b805200fc27c80fb00c200940028009009500de051807301b200dc04a91d88097167c1b28045250a3c42014c02500c200240ce4025814603e4012827f005217a42ca40298146009413f8005017e0d3407c810106da002407d80730052167c2d18d5d031e40440ab8447206100a6051802504fe001405f834d0052028c039818f213a40440ab8cba8053462c030800905c9009605180bf000a018400480fb004a00a4a6d804b0b3e0c2a014c0450012018405180bf004a03e4080836d1e4201cc014824112fa23e424d918d210100a605180f9017e04041b68f2100520094030800900e63f3c0588945231a112424d8271134a25ec07940b1804a3f3c00480612102028c080800900e64634224849b1a8a09c40ab8eaa8053009405180f9017e04041b6800500c2002407d813b005202c403984030146040407c80d5058209ec6a9946724ce398465a40d5814602fc00280fb08ce297453080e3146a0ef478d8a528163167c8c5831c805304ec05180f9017e04041b6800500c2002407d84672536536cac9804b0b3e462c0148cdc8097028c05f8005204d00a6a6d929b10da167c025918b0b7e3f6c4658039116a474cae8825c804b17a405180f925050016012800505a6028a002c025000a0a940518073060e204411381572849001601280b1000a1ee43678721042e18b410040058162009400281590052572c36a4029814600943668a82800b01cc014800509360552002c005004900a60518025005202c40518073004a018400482470436056c0ac80d518ea5834227839f27d207ec3b285290d4617bc1f8827b0c990566051807302b1035605180730a560354469415b806e496c08889a48163002403987970f3a1574058816723b21bdc0ad862f134a380c123415b804a001424d80b102ce476437b807302ab002486c40b181460b4c012c0a302aa0be4058815505f200948ec87b92736299c030838b01f60cca012c15505f20184012815b003a47620adc061004a019c07d86c100c2009400c815500ce051c17c80a3001201cc19f815705e6007c8ba84d72126056c999402582aa009405191d905f202c2012c02502aa0be453340258332055417c80a3004a3a443738a8283331ee40aa82f900c234d20adce61229e086c5d8415782b6055a0b3c03701450556003813b80e6036209cc6831021044e1d7829f0221035605b893e80d70184004816480c31f1c15380fb21d90096100931480131c5c0308877000e48241e4849b054e0ebc2c0807301d2011401283a90012140c27e806b071a432c21a8eed233a024c99e8fde80d70a9c1d480070e3e04e2004c0090d0e17c437f8e7b1eba236484d40098046482426e8e771eb2434c1c680271dae059c16786670fae1f6c7cf88a10fda04ec0048113022a093c7e085dd2185009603985810e2e018443b8007054e0f24012806b000e1c7c09c8f5902aa434a035cf5b21a239e486a90991216009c1b940258e2e018443b8007241213741e482a7075e160403980e909fa06648688e7921aa431484c85f30d2a17f403580d5004a0b3477781c12095066690484fd0a06160438b806110ee0114003871f093604e4865838d086a3bb407c8101233a191c0fe943723ad04e634394ce80c3482438b82a70272022c1ba850109f606f407480730b021c5c15383c910fa06fc09c808b0936011421a81991dda03e4030919c833303a403985810e2e0a9c1e48139011621f40df8045086a126c07d840f0d0e066418d81cb1c3a03e4030c0930c8e216c6bf81f1046601820e5c0e90e2e0a9c1e481390116126c33381cb1f2a09a41198f7c83971a1c07482a3074106f607480730b021c5c15383c910fa14040df8045071a107479f8e651cd2421a0ccc20d12a602fc0f981ca82734b84022887d0e2e0f24153858101f601cc07492090086137428084fb0e12091c00381bf041606f4ab483af16b6059c0138ed70fb61fb40cc90c5022a04ec09c82cb032e412c8e38eee833310d43438eed2186471c08a9049033204e20dec1bd063608b41178116841703a403981bf000e1c2407d86cf23aa012c4f08d7f2726445449c8ad126c637da0dfce751eae432c8668e692129057662d809b080e53dc63681f9002a006c1a740fb81f6084403994de81f7028c07c8e4d017e03e4108849f093a01cc38b815d048e09ec14382832c1a0db408881bf144e1ef48ea95111d5649c462780fa837f091cb068111034d03ee825840301f63f4a0d3c9a5000d057611b815d1929060619f8006829f41940208047029e1dfc28181da829f21f4095c2a7053606fa023c71720c90106020823328de419443e9065008208dc023800721764a9c38f9535171e0b0c7dc404789ba141c28184fd21764a9c85890c9238e1a5402341178e7a35fa043c87d0e3d01068328041010e0a6c08192b5238e09e485b8f7f217239ac72e82691f35021e83280410206091a023d0bb216a42e477080871f3501068e38f731dc201041ec821880831a44858835d1efe0104735821d183e09e402390b91f36215c110811705b621747dc405ba49e) (ReplayFast.packedGroup 6 0x264209ac00113b1043e00089ba821300044f540d98002273a066c001135d0236000899480fb0004252404b8002129a004c00113dd00160468001826a000409c8005060e012a002c001009601f412080d90012001408791390fb20e540844001819a0002084c04b000a0f4c38687130d96042209ac04b04820024870810e826325e41ef8026821f01f4002810b87ce04061e1802681fb3d6c77781972199012e0258101008a033407e8006820301f4002810125c2247a084c6431a410406004827b019a48bc000c829000103f62118000819b084403e8005019903ee3db82f9091a008c07d8acd0c4249bca81878d119e1b7c438890f156a05c43af8a37158201a40f1842906720f1a07dc305156a549c51b40f980fa4f7a067c0cf2c1d01fe01a807d00fe0154121802701f2040c1db40f980fa08d499d40ed82c217aa075d491020503a620583f081c7015403e932e81b7051c0798f2081ab001425540a394de2eec17d8b84800300040514009801201f603e804a819f562c0cb9450819738dca0d841e818f3d3c27284f11e8902fe0748130816f029c01940b187c6009a039c46700e602c405b89f4817b10544cb40b788ce01cc0588441032902c601e8c6706ed025613b848b091a2f6a039c0431dfe0dea032c3b707ba009a028c0c70bc500a62df88cd1002233c3fb8069010600a40b580eb0325012e0518001000a012c06d810b1f39012e0518001000a02dc05e804b263648bc894934d108a017c12a9119112a03f48da8f9c8097028c02280010812009a024c2351ca1009e01380050146036c0258109021608d498d80488097009c025827b0145012e01380a3000a494c9178799248601262388000804f01240398bb5004e302436f8c070f6623ac4ee8e5914d2081c0a8804b16fe0e145ff805118160194248847b17be4c0c5fe405180e6009c5bf8d7b00a101963d9896312c227746058bc909222f7c12893030cb62ff433c806518021fa460186ef06de079c55e404b980a34341c34049804e30240398bb51cb22dfc0258c0b09220c345ef4027809208cc04a8bdf00e62ed44ee8a6902a202c455e8b7f1d56009a058c067181602c4602938d17fe01cc024809517be01142ba820f0f7a29a45da8b7f2b8a3aac62182a9026a2f5c7d381c51e2502c604a8bdf00ce302c39589dd14d2081c603848f008a4eb41844095809208ac0398e5904a2025411d873f2a2a3aac05f40959cb20944024822b00e6025414d82871d5602c405fc8f91e2600fc0a1811d178502c6128834103064a9446d950e812b025472c930300e6301c75584a52025025611980499cb202c41868c0700e602545bf80b10096302c3d78a6905360be498d8bfd0cf211945da8bdf00920aa43958abd264630049d580bf271a12a47dd8fbc817f01cc98d80b105f22f7c6038b7f0096302c3d78bb517fa19e4395932318024eac5348049157a0aa4ae2846517fe1af409a85b91f860b54602871329e6300a058ce59012a2dfc98d8bfd08ca01cc5da8247043609645ef82a9016212a4755954f056e3e8a058ce59012a20ac97891e6812b396498d8073176a2dfc04a803f04b22f7c99382a904823aac5fe8465094a3e8a04ac24100e6025475588f91e25025672c882b14224c6c603806700d6302c5ef87af0e562dfc6038bfd0cf201cc5da8a691d563c4c991813518021a4c5ff40739cb2089c41580730dda0c1432c8e612622324450886a503e901ce72c822700e601ac5ef835114d2019c6058c09180e1d7c5fe867908ca258c4b089dd16fe01945278c0080e73964113875f13ba2af40398bdf14d2313c47c89a501da054c6008ba7097251dc32d82791e4101ce72c8251061a4c1a035c2511a065452028c0070097019c72c830d05f22af4534804993ba2f7c0138151176900de10d8227062d00be18380068053446c0ef88a2804f04bc19780ec8003001401380630212009c0318001000a1c5c01483c3009208dc13d8283050e00bc2ea8036809300040138063000a220412082371ad600a438b862f23b2181c7f54037804e00140008717005208dc13d8287050600bc01b8063008a02fc81c935d234647147428ce4806f0014022828700021c5c89a4029804e018c143827b0506000438b8005008a187c05b80bf24a63c8c3cf83bf064e313a013c027000a41940008716804f009c0228029046a09eca694029846a0ac41b380051319000603e8001004f00147354001800a009c03e800107cd009e014827b046e534a000c027000200a4013827b035e001403e895d14ed009e0028367005202fc43e8041029e40e413d8e84800300dc43b802914ce0014153828300022d447a592a720260b2c5c740018052482426e887705060ebc074800500fa257400087db0fda22041e582371532499c0878f47009240e40138410806f001415389e5005209ec11b80ca805301f4004c109000b002400286e71506028a002c07300121e8c002879722b6036400380a300121e5c03987a3000a456c06c818c8013028c0398921001100962f38609290100260148005001203ec0398037009600942d180510b3e15040fd87bf00d6044c21e8cb880d703ec025802500a200dc00280a324ea23e4030c34d15a23c82012c02500d5012e0048061004a059400280a3004a018424d8667051200a407d8d5d0b46)) (q (ReplayFast.packedGroup 6 0x48e41f8920b046a47b2065c6c90d9e372c37693a723aa015408080670246051c0fa80cb1d56033c05740558d9247ac36792090ee61b3c3ac843d0f72015470981fb0dd21bac97880db01da08a4033810f08fe45741c4808481db1d64709843d048e036e3ac87b903f64bc4375862500aa03b408786cf00ce1dcc0b087590ede01ec06d8161008a012c0df84430b0e17141a4840681b712642cd8045037e0ff4221405581da043c3ac87730d9e019c3dc8b6d00fa4bbc0fd843d0dd6036c08285eb00aa25f2091c7b90fe252cc307847481db043c3b7877302021b3c03380ed0c5a051c7908b51148103b608787590ee61b3c03387b9020607ec21e80db2546183c076410f8d9247ac36787590f7207ec3758773024a4bc431286c902fa192c2bc95bd0246043c0808067170e2e248e9936c824b048c3ac843d0ede1b3c0338aa723a62d6a091c6cf03b5043e3ac87b903f61ba470986250ee61b243678067021e0ad40a394cd23a60afc782410f8eb21ee40fd92f10c4a1dcc3648067065a097c0be4105875e3e342f5410182021ee40818e130c4a1b3c03380a32999040e36491ea82031cdc3ad86cf00ce051c1544049875e012200bc35903bd003600b800c81170a6c04540f589060c22077c0431d05027e50e90650782053a02bc09f1bd2015a074c305006d02ae770929720c902a68e98f2080eb065413b403d8002004c14d8075007a08dc9c886e70dd2376c8f6407581ae1f1c725803d81ae01fc01e404d80fa0eda01ec0d7007a09f432d8027016204144f3403d9d2e0a6c06b80010ce601f4074401381ae004c01e87630ede0eb400040138e2e00f4334829b009a373c000807500fa004c3b787630b9a07ac8af80a923b233bc01340a98eae1d8c22788bb069500f65d0800107f64e7c94089008027000414d803d020202ac51380a91b1e03d438b801322ea0af4a53801f01dd004e0548673050a502c33580f525e607cc00940f5a80a02a614d803d020202ac513925128ee03d435286af0e2e111c05440f58f760a6c01e807f020202ac081821d01ea00442e681eb15520a6ca72410385364c0408182bd0e6e1572081c6f50022006c117928a8203040408182bb0572004400b821d024609f442941038bd219bc14d86a90d4a4e44356810122e600f414287171f1e001c17e9535003d0406a028101050a0aec15c812525e619aa080cd97115d03bea46818081d303d4b1b40d7807a0002055c29b01561bb413640ab853618bc6b2894f0c120bd40f5866b01de4af2054c147085e001a032c14b07a50006055806701d2032400080a900ca0964022866f0c7e0d8a000c0ab00ce02a403280e9000245fc06b825b008a096484f40a981520194074829b14ce1b3c33940ab81d219ca054c0e903aa03a40118065053602a4055812b02020d9c00080d721c201044ae8e5d02710406032829b0152299c0818101007e041a081c25900c902ae032829b0152299c03d80ab04b2040653881068157035c08140a981d24ad4032822d01d219cc074802300ce2a8c05291e301090196074867301d2019c0328f9d01aa26a406480450046009c7708b2b2b1202aa032c29b0152084407480d50b4a1bac92d8065291e23da054c7b900ce03a414d864f0c2e19b43148f9d01aa571c8bf80c9008a008c5958ee127362a8c0e580a92b4a08142b88729021d03a622080d5053603a40808287000e39740c64101848603a6220824b043603a41bd81008497110403f418d8536092cafa818c8497092c06cc13b011a0bec06c424b853601348dc8bf6842301fc12340e98882035206ec70d04820a6c8fc80dd23d60a24709835504a6095439a80e883871c64acc94e90dd6070a0a2c0630caa012c0a2868e832722fc789414f871e109c8c240f98326471c928859102b603242c387bb1c9e3f647d587a90d861ccc8c591c701f24a5c0ad90df003e01141088faf14b6053c034824a8423036c56a8b95065e2fc20c9d25101f208449e782410eca1d6492881931f1a0a92005d5b700160f8a145c28b25050ab6583840c8423471c108803b1452019c0c988528553474ca9e8f20854303547ce8045004e419417183c11cc508c6150823305bd0846154806702b610fc14d83ab0f721b3c38686c921c211bc94191eb0bca0e440f681f70706205c1088231000902c608880b08553019c064418f87ca279c013404f809e063a153d22f0096019448f960c854b044401342a3a45e012a039c283019100060008072817b000405e42a180021252140c0012ae103be00080ee84ef000417642698002105204ac001012902ae00080aa84cf0004688425d800251ca12dc00105b90966000833c84af0004229424f80020fda116c00107e908960008928844300047a14219800227a20d4c0010351084e0008b9e84230004626409980020262106c0011025082e00084848403000423640b3800202ca0fac0012a9d079e0008a0e81cb000407241e38002189a047c001011d077e0008d2e8397000455541c1800236420dfc00104b506f60008a06835f00044e4419980022de20cbc00126ad065600089ec832700047b3418f8002486a0c6c001134505c600094ec82cf0004500415b800250b20acc0010fa5031600080c4819300040644157800212a20aac0010425053e00089ca827700044e341398002) (q (ReplayFast.packedGroup 6 0x7ac0fb935f000602240678b7b0e56078437086e300a20cac9a895610d220f8a028c7b701ea1d4c8b2865100a1033e1a086b4817f015421d80a080d301a402a40bd80aa10ec0508589271616249288b912b56137436c90cf0aea2e02055c13b171a02ac14e8b0c815702f49288b9101562e2428a84dd088a2dec3958351171a1ebc52a815300aa19e43e584ad017e074c28d40bf81562e2405e85890dba4e2c5c740bd81562e2452a813b171a015433c847b17161edc214950b07d2233c4659585115a221c5c88d9d00462c3405e84ad0a2e4a140f08b7a817b01545c6813b1716295423d84b315662e3c0748b748157015421d852f014101565c6813b00aa121c5c04055970602ac05e80550932575c73e80cf0b0a474c7d6405580aa2ab40738683041a2e2c05e8b8d20024c6c939806716f62e443958b810caa1d3c359823314cd01565c680bf00aa400205fcb8d02762e440118b0d1702082405f40cb80622dfa05ecb7f00462c3401880e70d061ef409d801d17222e345c080bd24e62dec10494f3155902ae0558b830ebe4762055cb8f1706032c05584992bba2e1c3af931b269a2dd410f83812702210c458939714a902ae5c58b8f14aa02ac16d8307070d02ae0558b8281972e345c78b7f019604ea03dc4ad097e4dfc5c34069827601a403d40cf970204ec55680a7017a02845c684871712033c18784992bba2e140a391d31dc22e1c0ad84af09aa3d12067cb81171a033c05e80a102762dfc00e8b8f0c4248bc3c08b9928a60e4c1c640cf807a2e345c0813b090e028405e80cf061e12640a391d31e99033e05e813b01422e345bf801d171e032e3af8b750802295205fd30316f502f65c48b811722158c5c686550f5e0284800922f260609245bd80bd0656391205ecb91007a4004050930316f62e045c6813b04122ab491794530d06039c40f931b04a628a41149001170208cc11a821b14aa008496680bd0392079c44d40bda0fe07f443d81b907e102865c0813b171a2e2401e8b831882222445b8905014202f45c88023124e4c745868b7b06560abc14440bd82762e245c68b811706310444388cb11522e2c44488b710020fac9288aad0406029c2b28179034617b405f9000814304ec5c48b8d17022e0c6208887119622a45c58889116e220c40083eb090e028405e8b9124a22ab406482030aca05e40d185ed017f0cac13240bd8caa158c21b40af812631ba041c7350276020c5c7801d074e2dfa041c03d027629545c68735051a020c5c1830f16fe1004055c75f16e9020e2c58a55029a2e1c36e815324a204ec068847b0cf252940f4924b1d8e0fa42568c7a80ab2e2c3db813b00260cac1a18b7b02ee034c0224031827600c40348a5480632e345c580310382083400083af00f62e0c06a934d070201541e2407b971600c40e0820d0b8223443f588cf10e200041d7813b0876034407b80a1171a055c21483e9021a0d9c1e380558c2e2792018c13b0f6a1ec45c7801d172100a601d80c4803b152402280130062471c00e829b075e03544c6401d80620a6c00e800f0f721f1402a8c67294a43d42c881eb242e1ddc38c8733005216041924055875e0ddc03381470026003c02a8045238e120477090b3014e28f202ac3af00ce051c14d800f0f8a1ee45378107003e03e42e28257008a1bac2fb404d86d2029c0554031803a0ebc0338013001e1ee401e81d90e3a1ddc37680310b2202f406a80ff008a029c10c8ee08063003c3dc871d0dce00f40ec877723724e6c1d78067028e00740228377090229bc00787b9003e337c85993fd2a260624abb80d480531ee424b401d8052008c034801d161a0914611821502a206940118067032e004c3dc812f05f60b140b487370fe636b441e86eb05c22c9407387fb164100760098029003a01a41d7806700f600c40aa8b8b08e2055c097805507de01340a3803f00820a040a181ab06ce38ec6f98f3904820eda026cf13047e389a018c03d075e003c0189635128601341b38045017e01f40538c67015501361d7804c80f7116c0094031801e1f140184029807a00a2018c6291b16164403e804506ee090c4978e628053019c0118aa3003a00a400983430656003c3a287c511ea2aec5638055156a02bc01892ca80ab003c3dc86ed23e100c699a917a8053019c564401d80ce065c00787b9003a2ab456587b701f6549c38e86ed156900762db8001091601a4033819700260cac00786fb0e8a00c402a82f9003a06cc38f85530c2e16ec4678871078e320424580690c7600a419d8e0480ab001c1828b8d2aca2dd2018c48b00d2019c0cb812f003a05bc3fb88cf066a16ea00ec5b70002004c195800f05f206cc2a985bb119e23343fb8801010605aa009c00f00260a6c00c85d51305004e007803d0039003e3678055001e004c0188b07042d00c600786c90e16032a007c6cf241200c410e80550f72003c0098b070efa47541198e2d01b9003e0188d01238e1d6c3b8800f00aa1b2403d80cba3d6068203dc7a30dd64bc4386864d048e066c55880b0806300ec021805500260672007c1030d9e4ec43dc807b0062384c39b87350eb6019c36781470e1a00f402a8101143e003c9e0407b8d9e085a018c03d0d921b3c6e592f123aa019c03d8031037d01ee367807b06fa032a03dc6cf00f6015401e86c9047a) (ReplayFast.packedGroup 6 0x29e14d80a7184a15ac53d40a7ab260a6c17c8933184a15ac61f4091825a30c46768c2f14de039c41489331855023e01f814902324edc03386d90e1a22f4182871315364fcc1ac812d04821acc14d82f9011e02441198289047e022498d828f1da207f40d680b103fe083c08b8367011620a40538c31170a2ebc9b040a7814e02bc5318559015502be6a7892b2b2602ac279893319f1029e82390af014d024603386d9048a037c69d853e811f019c36c870d2a6a1c4c9318359053621f435a907d02c90126048802680430034033815b001a012413d803b28424aac936400d815e0084022808f009209ec01d922f001a02cc0ad8a2d0fce508411b86cb29d102ce024803b05060a1c05c938d297e4b3402580bf08b102be13d803b015e2c6401b40af860e02cc0108045011e0a0c14380bb017a195453280ae817b47647ea40bb80420114047804900760a0c14391d9017502ce0108045011e012401d8283050e02cc183847901774dc4723858d00a902ce05d8233016502ee0108045011e0a0c1438479015f02bc9b840b38042023c1418287060e0114059847926e102ce0498ec8804302cc05c8045009209ec01d8283050e06a405d922f001a0d6c01092cd14c620a402580bf0652031405e8002818b30a46288009188e0fac02d40bf8b1a131c7ef40bd97d615bc198865517c604d485e805b0b1a0fac5f340bb816609ec1418183016d02ce01d8283018a3214568408f81d6012413d803b050606a404784fb016648bc414804b01761b2c3f391ed1bba08dc1159089031d02ee6c786fd266e08cc113895d23b220b47e540b38506012404793cf04f600ec0d4800d20d20d6c89c83d504620dfc01b8ebb00e1023e024827b011e090411b803723da20ac14a85e70f3234fc038408f84f6012401d808f099208cc113871f00e1023e13d8049007606a404793370466089c059850c811f01240d4850d04f6003414180eb009200ec89c808f07ca02ec13d922f009200ec415829514560fcc5ac40bb8466089c059c0ef00e1023e917804b02e2170c2e2815b018a023c5168c8505d6310a054c5f922aa2442024c27b007606a402480a91b62019c9f0824d0dae1b6497886a301660ec411a823723ce0a9a059c6d70d464f8411983b08153012413d803b050606a4062815b015202ec00980b3145902ee9f0943f15a102a614181a90151012613d803b050606a402480bd0176474c7908061001a049c186818b046e3d4c19340bd83520a1c141827b00923f6400982950167474c119822723b23c4a024c0bb009206c4059827b05060a1c0d4922f001a02dca5f80bd04ba01f4533862d047e070c27740bd808a482403390651cfa166405e80c706d2134401391ed0c5a08d415340bd942e368481f40bb84f600ec05d82b300e102ee119822703b902de190806b256208ac2f740b3816e0a0c14380bb016609ec0d48045245e119c41481af1cfa080441d824e8177119c01d9209008a031402a8c85044a0efa05bc27b00760a0c14380671fb2056ca1040b3986209ec91781bd00890126904828705061dfc13d81a9016e02cc013828304f6057c917829300fa012205bd209050e0a0c3bf827b007606a431680b302be0dfc726931481670c8c0544091838e0214048900081570264ac9923d119e1fdc055845514dd02ae0b6815102a62ef2053c553016606140dd40a1801e1d52044c65d256e004c36b4083802a006c04b826f03f101ee7458a151eb501c618381dc8063003c0184069817629b2031c0b70329015604980c480a33bbc7748ea51db60fb4775404d801e1c7a018c0d70026578497a94928007000c5568031170a01445c5856d171a015433c813b08f6080c06887b728f20e0402d804d08762e0402580a707c23b8403183e50c2e4384a68841920c901460188b85007a2e34028806917221b64ad58c3d21a901a60188b850276000c5568055087600f45c080a1014e15dc2c3900523a6051c0398e8c80a3015421d803d00a22e4400787c5014101460188003007a2e348e98147187a3d6a026cb7f00622e140018aad02762e3402a847b08762e0403e804c8063015421d803100a2032c2c280a080a300c42a9813b00062ab4101805508762e3433c847b01a22e0405085850b162e2c5c887b70b7e51e44cd88d1070223f40a240318276000c5568055087600f45c68b810142029c018808317220a742bd865504122c347798b7b00e651f2018c003155a04ec5c080550876028401e8b8d08f62e2c0258571004642f402d8b0d0caa0fa40188687172213141718b7f07124412001c055087600f409d8b8d08f6000c5c28067172201a4028938d17162e0402586550ade42f2028c05508762e3c050806900a2000c5c28a5500aa2e3409d91790f2a4de4a1b83e900f65024927406980062e1402a843b0b1a0282028c13b171a015423d8a551716543446788ad08520fa40018b85087602840c2807b0a95000e0558b87027629545c6805508f602f45c587b72a1610a446583e9110e36741c080bf2b0a2e440118b0d00062e3c2de8b7526de132c266947f057a2efa001c0bd171604ec52a8207171a015433c842907d202fcac28b910ad611ec0118b0d030a14bc0348b7f0f6e542c46588871b3a0e04466890511ae02ac5c384dd01a2255c4ac862d264a01c4377845716ea)))) (q (q (ReplayFast.packedGroup 6 0x2d9c78483070b9a07a40f5805d242e1ddc57c87c505ee1cdc3988129220a0c4c0228e9f26b20f2400d80fd158501765b3822304e90146038931b00f900be0089209005e003c0d9402f805e001c00887bb00ba014403b833e80a3001c0288e9d23b101760038051044657248ec405180ba08ac028405d805e01747898079802249448e9406b92262e3a02ec227001e4762029c07d00e101463dd8d84809f00441bb402f9e1200462c88079001e004417c91d9005e088c11395c8805f01e4007801123b20be4a5281eb007a164414692c322ee464a008c045002252940f48079007a0174187859124a200bc02793f500a2056c8e3951680a300f42c88ae6809f142c0ef81e5203100be03c800f0022001c3dd8591060e0904a5281e9007a0c3c3668071079213ec230802f238e089c156402f89f60f241eb8507048200f4045801b803610d40b9401b9dda3bac70e8ee91d163b542f8841d148a045476d885b295a1014040801b100a0b9c3188ea50e063a52008c08f000e01e42c88011005e00f41fc91070f7617340f58051011e1b34038807d1292003c92891d900c62694035914f22be0bcc92d847325860444027960e80a301e4047800f00a50046017808f00f21b34007859109ba01c4928913906f64f2c01e801107f20af402981a7007a344c2c0807d08760244224800700c60142048c0c300c6001a047c717047e00bc010859105360904038807d0113011448e8449054900be0118079001e01c403e93750ebe00ba03cc5910f7600f4928836b007a16443bf8af9294a07b468740778eee2e8c45c407198ce4824928803d008a263402ac021019100d6a29898a805b08fc00392e3047e015402d802d047e4b8c1218077046a1a9401080eb006a035c02691d527c201c4144807919e24f1a03cc95f25ae0484a538bcc80e34b8c13c8235048608fc4b6406b8cb21b1cae484930b224b92032c59d03160d3202ad2e3047e015402dc03723b101569718243046a08fc075951123aa196402a83d100b61ef464e89c280b7035c010819b0aa604341f48df701b20fbc98d805b06ad015611f82432a224b8c11a829101d6090c1ee8235005a08fca8892e310564c6c032825d011100b606b802d00aa08fc12180eb008a0ea403c821308490156016823f04861c7c0cc403b83263d62016c23f14ce00a601b80708013019c0048a7b18a2071c10780290ebe48bc98d803b011e2f1c1298229186a015483f835b04fe0aaa014c04500ce002462881c7185200a42a985930b1230d4623802d18822f1c4448227116e01ac9488bee805301140338a7b038e49043cb87950f321ef4629951517de024461a802d178e089c98882950532098c00186d9005254d43e4409186a21eac033800918520344628867914f6081c1078091188e31041f5872f02f6222444681d703de22dc36e8bc70a7250ac61f40918f2a5454886879900ce061492e80bf21c6199c77b907f186e0a5a047c06714f600241038c51038e083c0c8875f26362f1c10f8151007601540c2938b18a61ecc36f82ff070a04b447a81cc80ab01548948499004e1004ae18c528077019c98d8229038e48bc12980e7041e162402a91290932235410d9198805b019c53d815106a631440048045090e081c0e38c290cf203440168589188e0fac448817502f62fbc1a08251016d00b60338a7b02a2002410392410f561ef462986df070a000a014c00300ce071c62983070d761d7c1138c3505be164c014879926420a6483f83b5238e0d6a014c593041e08842e7400b811e019c01493cf03c6002c08540298ede1dcc3b2800b007600a42c58067005a3b7c044402d87fe02742be882904d60a247708aa3005a394a047c0290b16003c3b2877300ce00ec00587590ede0904060808f1dbe0ffc04e882904d60a24983938901e1023e0498ede805b482413990648053514c3b9876f001e023c9728597005a00a4144402d801e023c97285970a02141426e86310076002c3b9876f0e8a03240118aa304163b848328e53005a10cc054408f8076002c3ac876508be1b349f587f108c50156a2981ce8053024c014403b8b0e164400780b50b0e002c3b287730ede514c2e881ed0512514c1dc400b8076002c025403b80ce00ec3b9876f089a023c14483b8807700ec02a408f802a1d943b994530b160222014c02905110056225801529ed002e3b287730b221714a7c8088800b005c002800b028d00562c3804a80171414283829b0336141c00584ff0a0a001414d83f108920a6c1f8803f03ca050c08d885a801714142838005012208e40f2829b1d920fc2002c08f09fe141c0338241047e08cc002938d041e48c41838ebf227e07c40059131016100160478141046608fc09f85050a0e0d6403382410536026400a800505420e5c8df8395259a35e46808e8721fe3afa00ac099256a023c11984ff0a0a141c1ac829b014e1c4c38686cb060a190c2f7801520fe0e741d181570335005600a809d012e0a240db82d7073225dc133819a814f4ad403386d327ee24dc16f840a8133023c11f80918a0e0904058408f80ce1b6438693f3025a0be401f8305276e22f4047832b038a0b5c9c580df0682024404c80e71051026636c830505f202646249593187624cc53b40998132090435982f9014e2e2c61c8a7523b61fd45e0813317d1) (q (ReplayFast.packedGroup 6 0x59200cc0170e2e00641208017004e004c001802d00ae044400ec2330436005c18682df1056250c8ba91488033005c00180130e2e005c013802d00120064ad68eb5007209c200cc02d002e009c004851912fa016cac84013802e1c5c006c00d002e09e4016865b0161003e0058032801b002400b82372b663cb2004c017004e0034120801700121c5c0144009802e1c5c006800f002e038c002803f053608cc010801b002625f402e8127001200aa007c00d0482003c00b8716801f00a4006829b002e00b40858021043608cc00c800f003625f4093801103a1006e00b82790cb5006608580170032144c008c29f02c9003600380170062014c314801d0026000c01e802f002209540068237006e4c6c01587bd003634fc036814700c204dc051402b807a00aa00ec03100a6005c01e8279050608dc10d803724ee48bc06c801d069a006c0154031802e005401a803d005e00b40188c9d24b604441bb80430e3d00c601a8017000600f4009800d005a03a406c8df7009e00c201ac015002e00f40168279050633ac32d822b01b237dc01a811106ee1c7c480867d07a500d624680170063035402c4029805a044200bc017006218b401440318482005e010803100a200d4007803b0a5a4bc48f3802d002e1104085804b0f4a059201dc031002e014401683e7002a48a41f1806f006a1b2c025944f250500d6028871f0063005c220802104660b7c130402ba6360b7c415804b068d006610d802129d201ac13c8013006a018a00bc0510032021c904805100320014a749599007e11042818017006200ac01682330076061c01f812713f62d44084403b8a0618e4018869106ce2784020402b80a200642818017000a53a4acc8691007e11041eb83c904660a44017803b1afe514c015938d027e0392015d5792b3251dc2158a7c803348240288441003200bc015871f002a010e365828a80330144015871f2a224754026801500324f8436b804304f208a4885829700ca05fc0fb934a80330144015871f00aa54448ea804d002a110428089e1005a09e403883e50c26006418a8c6e80e30a8ca8891d512ca1264978892f0c9900ae015920880c7474c0938f20806b547414c402b80a2018c0098441005e08cc0218021005a000c022802b0a020744093807107920eeca7095a280571104001802d0042018c0228051002600bc1198043005601c40e8858d006901c60938f2113f62d44046812f019900ae02894e9088200b40108063005e08cc021802b2a3a07449c6858d28a6079a015c05100260ebc0938f21209239240158f75215e52f2035d4e90529018e904805104f208cca25405180a20be493f801480a3001c1838dfb0436018c002806b2a6a498c02882552a7501ae0318075088200bc002821b1bf600840168307061a09543af82530de2014488b9529023a45d4906933f035a06d4022850900d601da031c44100060c1c6fd821b00c601cc017830d04aa094c5278051268601c4033920924f230c45d7936280e3474c7908b5b154d018e2208075005e018c10d8dfb060e0c3412a82530de2014488b844722ea47ac287850b06aa3afa031c045088201d46fd8021060e0c343af83a500ee002c038806280ef012c4c5406395a2018a03ac21b1bf60c1c039c279056501c61ba8f1f26a607cc96683d70792356a037ca8f12c901ae10793530792128a034c0d5026101060208ce91051018e819904b08423b0202ec97d0a321d2473f40558f06003c4c9404781aa3e74023405380061c5c316824125c200dc884800680a31bc45d440258c0a0c64012404f84d20bec04a403ba7521e82019c0270002011406a8167013d007ea628a468037083c0ac401997960f4a00ac02d048d0046128802e801701c400d85c51686006c3dd800b006600440078759002a1a9a008c03b00f200cc78980190036002c0388581007a00443dd801f0e3a0e6c0278b3d1aad013e00d803d0b0e004492880c902b6393c1bc84d48077006403c801b001601c42c0803d0b0e171400887bb24a21e743d180c1003e4f0c3d48c6d02b601ba00cc01900670904005401980f20044789833f0146003c34c400b8022002c1bb80110016494401d80f30036011401e803301f20064038801b005a044a01dc01b00e200f4005803301f201140278b3d053e562c0134033801601340288f131aae002c0288f13009a00ec0089251134a0cfc019806314f23cac94b8e8a8077002c0288f1300360134008803b16da269419f9383299d0146026801124a2011454b806b01e61884003833f00c60da483b92971dd9002e005804d002b4944008807500e2126400d8587002a01ac7898d57006601a40cf8c44802b4944008807500e2126400d858700f23c4c6ab803300d2067c001830114e5002e022805d007a004492880150016015401e8050802b017402980710932006c2c385c5238e006400a82e90136101c3fc808280bb00449044053808a006c00991c700e200442c387bb0b8a12640ae9251007a474c03d4051a3a62cf2016c02d00fd006601e83608017006c038800b002a0064174401b803600443dd8013007a32b2017c0210511006e01e802f003608e400880510476014c8e38377011201c2029c05300a300c40178dfb0037006c00795e10e661cc450880a080374944017807100a201cc3dd84990022) (ReplayFast.packedGroup 3 0x56b41208163003a009c75a8a8b04e100760048017001e18bc12095b3002600f4017800d007e00947c09110801f004c00b803d005e00b4006803f001200444988005027a4fdc108800f0161004600b8027002e1c5c0088003007a00840168013005225f473f82d90a320b1c00e8fc11f6619ec71940118026005c001802d0e2e004200cc03f04aa003a008c97d0a320b34003400d802e1c5c006400f802e496c1299148801b005c010802d001a0904007802d0032003412080b10216005c01e802100120044610400d802e009c0068003005a002401595ad1d6a2ccc16582708057005c01e8021005a091c08580b118ea))) (q (ReplayFast.packedGroup 2 0xc00a8227000a001a004c62d0159001600f80018002014c007800b0012005c01695ad00d100060068017002224c40008029004d0006007800b0002004c0178017001a00440028211007e583402f86832216047c00c4013802e009c00b800f0016006c0148367008d003e0048017002600b4001800f00a6) (q (ReplayFast.packedGroup 1 0x1240058067014a11f455187b701c249240cc8c2304290016000800501be002c024803d25c2000406f81a513ca08cc24c89b9008a28a474c40058046) (ReplayFast.packedGroup 0 0x141208001000a008c0048001034a091404280230006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36137 : (runProg 6 (evenMask 217) (s36137,get4 s36137 0) p36137).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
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
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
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
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6403 := (m.poolC false [24, 27] [46] 0 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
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
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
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
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h44 h76 h82 h84 h87 h88 h90 h96 h102 h108 h114 h120
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s36137 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3452,Z7672,(R u1 Z3 1)⟩,⟨(R u15 Z759 15),(R Z4872 u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1913,(R (R Z5711 u32 32) u96 96),Z1913,Z1913⟩,⟨(R u49 Z2610 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z194,Z3671,Z7765,Z194⟩,⟨Z1112,(R Z5016 u76 76),Z1112,Z1112⟩,⟨Z2043,Z5785,Z2043,Z2043⟩,⟨(R u127 (R u87 Z2850 87) 127),Z6889,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩⟩,⟨⟨Z394,Z3831,Z394,Z394⟩,⟨Z1410,Z5186,Z1410,Z1410⟩,⟨Z2179,(R Z5860 u120 120),Z2179,Z2179⟩,⟨Z3093,Z7096,Z3093,Z3093⟩⟩,⟨⟨(R u79 Z646 79),(R Z4596 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1765,(R (R (R (R Z5533 u32 32) u90 90) u96 96) u102 102),Z1765,Z1765⟩,⟨Z2373,Z6444,Z2373,Z2373⟩,⟨Z3229,(R (R Z7388 u44 44) u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3517,Z7693,(R (R u65 Z34 65) u81 81)⟩,⟨(R (R Z938 u20 20) u23 23),Z4892,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,⟨Z1934,(R (R Z5727 u32 32) u96 96),Z1934,Z1934⟩,⟨Z2664,Z6735,Z2664,Z2664⟩⟩,⟨⟨Z247,Z3703,Z7799,Z247⟩,⟨(R (R u24 (R (R Z1204 u20 20) u23 23) 24) u32 32),(R Z5074 u90 90),(R (R u24 (R (R Z1204 u20 20) u23 23) 24) u32 32),(R (R u24 (R (R Z1204 u20 20) u23 23) 24) u32 32)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5803 u102 102),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u113 Z2943 113),Z6943,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3878,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1494 u95 95),(R (R Z5365 u32 32) u96 96),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2230,(R (R Z6012 u44 44) u108 108),Z2230,Z2230⟩,⟨(R Z3122 u108 108),(R (R Z7123 u44 44) u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z694,(R (R Z4748 u76 76) u120 120),Z694,Z694⟩,⟨Z1809,(R (R Z5563 u90 90) u120 120),Z1809,Z1809⟩,⟨(R Z2399 u102 102),Z6528,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3255 127),Z7567,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3575,Z7717,(R u65 Z70 65)⟩,⟨(R u84 (R u82 Z1011 82) 84),(R (R Z4918 u76 76) u120 120),(R u84 (R u82 Z1011 82) 84),(R u84 (R u82 Z1011 82) 84)⟩,⟨Z1990,(R (R Z5743 u32 32) u96 96),Z1990,Z1990⟩,⟨(R u113 Z2733 113),Z6828,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z290,Z3742,(R (R Z7833 u44 44) u108 108),Z290⟩,⟨Z1291,(R (R Z5140 u32 32) u96 96),Z1291,Z1291⟩,⟨Z2112,Z5819,Z2112,Z2112⟩,⟨Z2988,(R (R Z6987 u44 44) u108 108),Z2988,Z2988⟩⟩,⟨⟨Z503,(R (R (R Z4080 u32 32) u76 76) u96 96),Z503,Z503⟩,⟨Z1534,(R Z5382 u102 102),Z1534,Z1534⟩,⟨Z2329,Z6091,Z2329,Z2329⟩,⟨(R u127 Z3166 127),Z7148,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z714,Z4797,Z714,Z714⟩,⟨Z1834,(R (R Z5604 u32 32) u96 96),Z1834,Z1834⟩,⟨(R Z2479 u44 44),Z6568,(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3317,(R (R Z7624 u44 44) u108 108),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z139,Z3639,Z7744,Z139⟩,⟨(R Z1074 u81 81),(R (R Z4978 u76 76) u90 90),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z2027,(R Z5759 u102 102),Z2027,Z2027⟩,⟨Z2776,Z6853,Z2776,Z2776⟩⟩,⟨⟨(R u79 Z341 79),Z3774,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1366,(R Z5159 u102 102),Z1366,Z1366⟩,⟨Z2142,Z5838,Z2142,Z2142⟩,⟨(R u63 Z3031 63),(R (R Z7017 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4513 u32 32) u96 96),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5400 u120 120),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2355,Z6271,Z2355,Z2355⟩,⟨Z3213,Z7168,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4851 u32 32) u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1867,(R (R (R Z5654 u32 32) u96 96) u102 102),Z1867,Z1867⟩,⟨(R u49 Z2522 49),Z6624,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3372,(R (R Z7647 u44 44) u108 108),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3458,(R (R Z7679 u44 44) u108 108),(R u1 Z12 1)⟩,⟨(R u15 Z765 15),Z4877,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1920 u102 102),(R (R Z5715 u32 32) u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2624 113),(R (R Z6688 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3682,Z7772,(R u1 Z212 1)⟩,⟨(R Z1126 u88 88),(R (R Z5022 u76 76) u102 102),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2047,(R Z5790 u102 102),Z2047,Z2047⟩,⟨(R u24 Z2875 24),Z6894,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R Z402 u88 88),Z3854,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1447,(R Z5190 u120 120),Z1447,Z1447⟩,⟨(R Z2183 u108 108),Z5864,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z3097 u44 44),Z7107,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4661 u120 120),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1786,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1786,Z1786⟩,⟨Z2378,(R (R Z6475 u44 44) u108 108),Z2378,Z2378⟩,⟨(R u63 Z3238 63),(R (R Z7429 u44 44) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,Z7698,(R u1 Z39 1)⟩,⟨(R u87 (R u84 Z949 84) 87),Z4897,(R u87 (R u84 Z949 84) 87),(R u87 (R u84 Z949 84) 87)⟩,⟨Z1938,(R (R Z5731 u32 32) u96 96),Z1938,Z1938⟩,⟨(R u84 Z2682 84),(R (R Z6743 u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z263,Z3716,(R (R Z7808 u44 44) u108 108),Z263⟩,⟨Z1236,Z5081,Z1236,Z1236⟩,⟨(R Z2081 u120 120),(R Z5807 u102 102),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u113 Z2953 113),Z6972,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3882,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1499 u95 95),(R (R Z5369 u32 32) u96 96),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2238 u108 108),Z6024,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3127 63),Z7127,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z702,Z4761,Z702,Z702⟩,⟨Z1814,(R Z5571 u90 90),Z1814,Z1814⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6540,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7577,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3589,(R (R Z7724 u44 44) u108 108),(R u1 Z92 1)⟩,⟨Z1023,(R Z4942 u76 76),Z1023,Z1023⟩,⟨Z2004,(R (R (R Z5747 u32 32) u96 96) u120 120),Z2004,Z2004⟩,⟨(R u113 Z2744 113),(R (R Z6834 u44 44) u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z297 u102 102),Z3756,Z7839,(R Z297 u102 102)⟩,⟨Z1298,(R (R Z5144 u32 32) u96 96),Z1298,Z1298⟩,⟨Z2119,(R Z5825 u120 120),Z2119,Z2119⟩,⟨Z2992,Z6993,Z2992,Z2992⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4269 u32 32) u96 96),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5386 u102 102),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2342,Z6131,Z2342,Z2342⟩,⟨Z3195,Z7154,Z3195,Z3195⟩⟩,⟨⟨Z718,(R Z4818 u90 90),Z718,Z718⟩,⟨Z1845,(R Z5608 u102 102),Z1845,Z1845⟩,⟨(R Z2501 u108 108),(R (R Z6584 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3321,Z7635,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z159,Z3645,Z7751,Z159⟩,⟨(R u24 Z1080 24),(R (R (R Z5002 u32 32) u76 76) u96 96),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2031,Z5764,Z2031,Z2031⟩,⟨Z2788,Z6861,Z2788,Z2788⟩⟩,⟨⟨Z353,Z3797,Z353,Z353⟩,⟨Z1377,(R Z5163 u102 102),Z1377,Z1377⟩,⟨Z2146,Z5845,Z2146,Z2146⟩,⟨(R u127 Z3049 127),(R (R Z7022 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z586,(R (R (R Z4519 u32 32) u96 96) u102 102),Z586,Z586⟩,⟨Z1723,Z5407,Z1723,Z1723⟩,⟨Z2359,Z6311,Z2359,Z2359⟩,⟨Z3217,Z7172,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4855 u32 32) u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1871,(R (R Z5659 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u113 Z2534 113),(R (R Z6636 u44 44) u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3380,Z7651,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3465,Z7684,(R u65 Z21 65)⟩,⟨(R u79 Z793 79),Z4882,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1926,(R (R (R Z5719 u32 32) u96 96) u102 102),Z1926,Z1926⟩,⟨(R u113 Z2635 113),Z6713,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3688,Z7780,(R u65 Z226 65)⟩,⟨(R u87 Z1174 87),(R (R Z5027 u76 76) u102 102),(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨Z2051,(R Z5794 u102 102),Z2051,Z2051⟩,⟨Z2912,Z6899,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1470,(R (R Z5341 u32 32) u96 96),Z1470,Z1470⟩,⟨Z2187,(R Z5870 u120 120),Z2187,Z2187⟩,⟨Z3108,Z7112,Z3108,Z3108⟩⟩,⟨⟨Z671,(R Z4735 u76 76),Z671,Z671⟩,⟨Z1791,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1791,Z1791⟩,⟨Z2386,Z6492,Z2386,Z2386⟩,⟨(R u63 Z3244 63),(R (R Z7439 u44 44) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3553,Z7705,(R u65 Z62 65)⟩,⟨(R u87 Z960 87),(R Z4902 u120 120),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨Z1942,(R (R (R Z5735 u32 32) u96 96) u120 120),Z1942,Z1942⟩,⟨Z2700,Z6782,Z2700,Z2700⟩⟩,⟨⟨Z272,Z3722,(R (R Z7818 u44 44) u108 108),Z272⟩,⟨Z1274,(R (R Z5106 u90 90) u102 102),Z1274,Z1274⟩,⟨Z2087,(R (R Z5811 u102 102) u120 120),Z2087,Z2087⟩,⟨Z2961,(R (R Z6977 u44 44) u108 108),Z2961,Z2961⟩⟩,⟨⟨Z472,Z3886,Z472,Z472⟩,⟨Z1507,(R Z5373 u102 102),Z1507,Z1507⟩,⟨Z2300,Z6063,Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z7131,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z706,Z4766,Z706,Z706⟩,⟨Z1819,(R Z5583 u90 90),Z1819,Z1819⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6548,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3267 63),Z7587,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3596,Z7728,(R u65 Z116 65)⟩,⟨(R u87 Z1051 87),(R Z4951 u76 76),(R u87 Z1051 87),(R u87 Z1051 87)⟩,⟨Z2010,(R (R (R Z5751 u32 32) u96 96) u120 120),Z2010,Z2010⟩,⟨Z2755,Z6839,Z2755,Z2755⟩⟩,⟨⟨(R u15 Z309 15),Z3761,(R (R Z7846 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1307,(R Z5148 u102 102),Z1307,Z1307⟩,⟨Z2128,(R Z5829 u120 120),Z2128,Z2128⟩,⟨(R Z3012 u114 114),Z6998,(R Z3012 u114 114),(R Z3012 u114 114)⟩⟩,⟨⟨(R u15 Z518 15),Z4284,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5390,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2347,(R (R Z6151 u44 44) u108 108),Z2347,Z2347⟩,⟨Z3200,(R (R Z7158 u44 44) u108 108),Z3200,Z3200⟩⟩,⟨⟨Z722,(R Z4829 u102 102),Z722,Z722⟩,⟨Z1851,(R Z5621 u102 102),Z1851,Z1851⟩,⟨(R Z2505 u108 108),Z6607,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3326,Z7639,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3654,Z7755,(R Z167 u20 20)⟩,⟨(R u24 Z1090 24),(R (R (R Z5006 u32 32) u76 76) u96 96),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2035,Z5774,Z2035,Z2035⟩,⟨(R (R Z2804 u102 102) u114 114),Z6868,(R (R Z2804 u102 102) u114 114),(R (R Z2804 u102 102) u114 114)⟩⟩,⟨⟨Z366,Z3813,Z366,Z366⟩,⟨(R Z1389 u95 95),Z5174,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2156,Z5852,Z2156,Z2156⟩,⟨(R u127 Z3057 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4532 u32 32) u96 96),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1736,Z5414,Z1736,Z1736⟩,⟨Z2363,(R (R Z6332 u44 44) u108 108),Z2363,Z2363⟩,⟨Z3221,Z7342,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z747 79),(R Z4859 u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1891,Z5665,Z1891,Z1891⟩,⟨(R u49 Z2542 49),Z6659,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7660,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3501,Z7688,(R u65 Z27 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4888,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1930,(R (R (R Z5723 u32 32) u96 96) u102 102),Z1930,Z1930⟩,⟨Z2652,Z6721,Z2652,Z2652⟩⟩,⟨⟨(R u65 Z237 65),Z3692,(R (R Z7789 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5040 u76 76),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨Z2061,(R Z5798 u102 102),Z2061,Z2061⟩,⟨(R u49 Z2929 49),Z6934,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3873,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1479,Z5346,Z1479,Z1479⟩,⟨Z2204,Z5992,Z2204,Z2204⟩,⟨(R Z3118 u108 108),Z7116,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z690,(R (R Z4742 u76 76) u102 102),Z690,Z690⟩,⟨Z1799,(R (R Z5554 u90 90) u102 102),Z1799,Z1799⟩,⟨(R Z2395 u102 102),Z6512,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3250 127),Z7464,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3566,(R (R Z7713 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u84 Z1004 84),(R Z4911 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1950,(R (R Z5739 u32 32) u96 96),Z1950,Z1950⟩,⟨(R u49 Z2719 49),Z6820,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z281,Z3737,(R (R Z7825 u44 44) u108 108),Z281⟩,⟨(R (R Z1283 u81 81) u90 90),Z5123,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2107,(R (R Z5815 u102 102) u120 120),Z2107,Z2107⟩,⟨Z2980,Z6982,Z2980,Z2980⟩⟩,⟨⟨Z481,(R (R Z4007 u32 32) u96 96),Z481,Z481⟩,⟨Z1518,Z5378,Z1518,Z1518⟩,⟨Z2321,(R (R Z6083 u44 44) u108 108),Z2321,Z2321⟩,⟨(R u127 Z3162 127),Z7135,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z710,(R Z4790 u102 102),Z710,Z710⟩,⟨Z1825,(R (R Z5600 u32 32) u96 96),Z1825,Z1825⟩,⟨(R Z2475 u44 44),Z6556,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3291 127),(R (R Z7613 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3632,(R (R Z7736 u44 44) u108 108),(R u65 Z127 65)⟩,⟨Z1058,(R (R (R Z4970 u76 76) u90 90) u102 102),Z1058,Z1058⟩,⟨Z2019,(R Z5755 u102 102),Z2019,Z2019⟩,⟨Z2769,Z6845,Z2769,Z2769⟩⟩,⟨⟨(R u79 Z331 79),Z3765,Z7851,(R u79 Z331 79)⟩,⟨(R Z1314 u18 18),Z5152,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2134,Z5833,Z2134,Z2134⟩,⟨(R (R Z3017 u90 90) u114 114),Z7009,(R (R Z3017 u90 90) u114 114),(R (R Z3017 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4379 u32 32) u90 90) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5395,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2351,Z6163,Z2351,Z2351⟩,⟨Z3209,(R (R Z7164 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4838 u32 32) u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1860,Z5639,Z1860,Z1860⟩,⟨(R u49 Z2514 49),Z6615,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3352,Z7643,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3665,(R (R Z7761 u44 44) u108 108),(R u84 Z179 84)⟩,⟨(R u82 Z1107 82),(R (R (R Z5010 u32 32) u76 76) u96 96),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z2039,(R Z5780 u120 120),Z2039,Z2039⟩,⟨(R u63 Z2814 63),(R (R Z6876 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z383,Z3823,Z383,Z383⟩,⟨Z1394,Z5178,Z1394,Z1394⟩,⟨Z2169,Z5856,Z2169,Z2169⟩,⟨Z3068,(R (R Z7063 u44 44) u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4543 u32 32) u96 96) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1760 u102 102),(R (R Z5518 u90 90) u120 120),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2367,Z6412,Z2367,Z2367⟩,⟨Z3225,Z7351,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z753 79),(R Z4868 u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1896,Z5694,Z1896,Z1896⟩,⟨(R u49 Z2547 49),(R (R Z6675 u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3437,(R (R Z7668 u44 44) u108 108),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3454,(R (R Z7673 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u15 Z760 15),(R (R Z4873 u102 102) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1917,(R (R Z5712 u32 32) u96 96),Z1917,Z1917⟩,⟨(R u113 Z2621 113),(R (R Z6684 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,Z7766,(R u1 Z200 1)⟩,⟨(R u82 Z1119 82),(R Z5017 u76 76),(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2044,(R Z5786 u120 120),Z2044,Z2044⟩,⟨(R u127 (R u87 Z2852 87) 127),Z6890,(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩⟩,⟨⟨Z397,Z3842,Z397,Z397⟩,⟨(R (R Z1415 u20 20) u32 32),(R Z5187 u120 120),(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨Z2180,(R Z5861 u120 120),Z2180,Z2180⟩,⟨(R Z3094 u44 44),Z7097,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4601 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1770,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1770,Z1770⟩,⟨Z2374,Z6455,Z2374,Z2374⟩,⟨(R u63 Z3233 63),(R (R Z7390 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨Z35,Z3519,Z7694,Z35⟩,⟨(R (R Z940 u20 20) u23 23),Z4893,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,⟨Z1935,(R (R Z5728 u32 32) u96 96),Z1935,Z1935⟩,⟨(R Z2670 u20 20),Z6736,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z251,Z3704,Z7801,Z251⟩,⟨(R u24 (R (R Z1205 u20 20) u23 23) 24),(R (R Z5077 u32 32) u96 96),(R u24 (R (R Z1205 u20 20) u23 23) 24),(R u24 (R (R Z1205 u20 20) u23 23) 24)⟩,⟨(R Z2078 u102 102),(R (R Z5804 u102 102) u120 120),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u113 Z2946 113),Z6944,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1495 u95 95),(R (R Z5366 u32 32) u96 96),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2235,Z6015,Z2235,Z2235⟩,⟨(R Z3123 u108 108),Z7124,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z695,(R Z4749 u76 76),Z695,Z695⟩,⟨Z1810,(R Z5567 u90 90),Z1810,Z1810⟩,⟨(R Z2400 u102 102),Z6532,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3257 127),Z7571,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3578,Z7719,(R u82 (R u65 Z71 65) 82)⟩,⟨(R u84 (R u82 Z1012 82) 84),(R Z4919 u76 76),(R u84 (R u82 Z1012 82) 84),(R u84 (R u82 Z1012 82) 84)⟩,⟨Z1998,(R (R (R Z5744 u32 32) u96 96) u120 120),Z1998,Z1998⟩,⟨(R u113 Z2738 113),Z6829,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z294,Z3743,(R (R Z7834 u44 44) u108 108),Z294⟩,⟨Z1292,(R (R Z5141 u32 32) u96 96),Z1292,Z1292⟩,⟨Z2113,(R Z5820 u120 120),Z2113,Z2113⟩,⟨Z2989,Z6988,Z2989,Z2989⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4128,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1535,(R Z5383 u102 102),Z1535,Z1535⟩,⟨Z2330,Z6095,Z2330,Z2330⟩,⟨Z3175,Z7150,Z3175,Z3175⟩⟩,⟨⟨Z715,(R Z4813 u90 90),Z715,Z715⟩,⟨Z1837,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1837,Z1837⟩,⟨Z2494,Z6571,Z2494,Z2494⟩,⟨Z3318,(R (R Z7626 u44 44) u108 108),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z141,Z3641,Z7746,Z141⟩,⟨Z1076,(R (R (R Z4980 u32 32) u76 76) u96 96),Z1076,Z1076⟩,⟨Z2028,(R Z5760 u102 102),Z2028,Z2028⟩,⟨Z2777,Z6856,Z2777,Z2777⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z3793,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨Z1369,(R Z5160 u102 102),Z1369,Z1369⟩,⟨Z2143,Z5839,Z2143,Z2143⟩,⟨(R u63 Z3036 63),Z7018,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z568,(R (R Z4515 u32 32) u96 96),Z568,Z568⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5401,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2356,(R (R Z6275 u44 44) u108 108),Z2356,Z2356⟩,⟨Z3214,Z7169,Z3214,Z3214⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4852 u32 32) u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1868 u108 108),(R (R Z5655 u32 32) u96 96),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2524 49),Z6628,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3373,Z7648,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3460,(R (R Z7680 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u15 Z767 15),Z4879,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1922 u102 102),(R (R Z5716 u32 32) u96 96),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2632 113),Z6695,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3683,Z7774,(R u1 Z213 1)⟩,⟨(R u87 Z1167 87),(R (R Z5024 u76 76) u102 102),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z2048,(R Z5791 u102 102),Z2048,Z2048⟩,⟨(R u24 Z2877 24),(R (R Z6896 u44 44) u108 108),(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨(R Z403 u88 88),Z3858,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1452,(R Z5191 u120 120),Z1452,Z1452⟩,⟨(R Z2184 u108 108),Z5865,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3099,Z7108,Z3099,Z3099⟩⟩,⟨⟨(R u79 Z658 79),Z4680,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1787,(R (R (R Z5538 u32 32) u90 90) u96 96),Z1787,Z1787⟩,⟨Z2380,(R (R Z6476 u44 44) u108 108),Z2380,Z2380⟩,⟨(R u63 Z3239 63),Z7433,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R (R Z7700 u44 44) u108 108),(R u1 Z40 1)⟩,⟨(R u87 (R u84 Z950 84) 87),(R Z4898 u120 120),(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,⟨Z1939,(R (R Z5732 u32 32) u96 96),Z1939,Z1939⟩,⟨(R u84 Z2683 84),Z6746,(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨Z267,Z3718,(R (R Z7809 u44 44) u108 108),Z267⟩,⟨Z1259,Z5084,Z1259,Z1259⟩,⟨(R (R Z2082 u102 102) u120 120),(R (R Z5808 u102 102) u120 120),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u113 Z2955 113),Z6973,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨Z1500,(R (R (R Z5370 u32 32) u96 96) u120 120),Z1500,Z1500⟩,⟨(R Z2240 u108 108),Z6028,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3128 63),Z7128,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z703,Z4762,Z703,Z703⟩,⟨Z1815,(R Z5573 u90 90),Z1815,Z1815⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6543,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,Z7578,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3591,(R (R Z7725 u44 44) u108 108),(R u1 Z100 1)⟩,⟨(R Z1045 u23 23),(R (R Z4943 u76 76) u102 102),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2006,(R (R Z5748 u32 32) u96 96),Z2006,Z2006⟩,⟨(R u113 Z2745 113),Z6835,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3758,(R (R Z7843 u44 44) u108 108),(R Z298 u102 102)⟩,⟨Z1300,(R (R (R Z5145 u32 32) u96 96) u120 120),Z1300,Z1300⟩,⟨Z2121,Z5826,Z2121,Z2121⟩,⟨Z2994,Z6994,Z2994,Z2994⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4271 u32 32) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5387 u102 102) u120 120),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2343,Z6139,Z2343,Z2343⟩,⟨Z3196,Z7155,Z3196,Z3196⟩⟩,⟨⟨Z719,(R Z4819 u90 90),Z719,Z719⟩,⟨Z1847,Z5612,Z1847,Z1847⟩,⟨(R Z2502 u108 108),Z6593,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3323,Z7636,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3647,Z7752,(R Z164 u20 20)⟩,⟨Z1084,(R (R (R (R Z5003 u32 32) u76 76) u96 96) u102 102),Z1084,Z1084⟩,⟨Z2032,(R Z5765 u120 120),Z2032,Z2032⟩,⟨(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R Z6864 u44 44) u108 108),(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R (R Z2800 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u24 Z356 24),Z3799,(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1381,(R Z5164 u102 102),Z1381,Z1381⟩,⟨Z2153,Z5848,Z2153,Z2153⟩,⟨(R u127 Z3050 127),(R (R Z7027 u44 44) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R (R Z4520 u32 32) u96 96) u102 102),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1733,Z5408,Z1733,Z1733⟩,⟨Z2360,Z6320,Z2360,Z2360⟩,⟨Z3218,Z7332,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4856 u32 32) u96 96) u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1873,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1873,Z1873⟩,⟨(R u113 Z2535 113),Z6647,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,Z7653,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3467,Z7685,(R u65 Z23 65)⟩,⟨(R (R Z810 u76 76) u96 96),Z4883,(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z1927,(R (R (R Z5720 u32 32) u96 96) u102 102),Z1927,Z1927⟩,⟨(R u113 Z2636 113),Z6716,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3689,Z7781,(R u65 Z227 65)⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),(R Z5032 u76 76),(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨Z2052,(R Z5795 u102 102),Z2052,Z2052⟩,⟨(R u49 Z2917 49),Z6921,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3863,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1471,Z5342,Z1471,Z1471⟩,⟨(R Z2188 u108 108),(R (R Z5934 u44 44) u108 108),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3110,(R (R Z7113 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨Z676,(R (R Z4737 u76 76) u90 90),Z676,Z676⟩,⟨Z1796,(R (R Z5542 u90 90) u102 102),Z1796,Z1796⟩,⟨Z2387,Z6495,Z2387,Z2387⟩,⟨(R u63 Z3247 63),Z7442,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3557,(R (R Z7707 u44 44) u108 108),(R u65 Z63 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z4905 u76 76),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1943,(R (R Z5736 u32 32) u96 96),Z1943,Z1943⟩,⟨(R u49 Z2706 49),(R (R Z6813 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z273,Z3724,Z7822,Z273⟩,⟨Z1277,(R (R Z5112 u90 90) u120 120),Z1277,Z1277⟩,⟨Z2096,(R Z5812 u102 102),Z2096,Z2096⟩,⟨Z2965,Z6978,Z2965,Z2965⟩⟩,⟨⟨Z473,(R (R Z3930 u32 32) u96 96),Z473,Z473⟩,⟨Z1508,Z5374,Z1508,Z1508⟩,⟨Z2301,Z6069,Z2301,Z2301⟩,⟨(R u127 Z3152 127),(R (R Z7132 u44 44) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z707,Z4786,Z707,Z707⟩,⟨Z1821,(R (R Z5587 u32 32) u96 96),Z1821,Z1821⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6551 u44 44) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3269 63),(R (R Z7592 u44 44) u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3601,Z7729,(R u65 Z117 65)⟩,⟨(R u87 Z1052 87),(R (R Z4967 u76 76) u90 90),(R u87 Z1052 87),(R u87 Z1052 87)⟩,⟨Z2013,(R (R Z5752 u32 32) u96 96),Z2013,Z2013⟩,⟨Z2763,Z6840,Z2763,Z2763⟩⟩,⟨⟨(R u15 Z315 15),Z3762,(R (R Z7847 u44 44) u108 108),(R u15 Z315 15)⟩,⟨(R Z1309 u18 18),Z5149,(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2130,Z5830,Z2130,Z2130⟩,⟨(R (R Z3013 u90 90) u114 114),Z6999,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩⟩,⟨⟨(R u15 Z519 15),Z4288,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5391,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2348,(R (R Z6152 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3201,Z7159,Z3201,Z3201⟩⟩,⟨⟨Z723,Z4834,Z723,Z723⟩,⟨Z1854,(R (R Z5622 u102 102) u120 120),Z1854,Z1854⟩,⟨(R u49 Z2509 49),Z6608,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,Z7640,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3656,Z7758,(R u84 Z173 84)⟩,⟨(R u24 Z1091 24),(R (R (R Z5007 u32 32) u76 76) u96 96),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2036,Z5775,Z2036,Z2036⟩,⟨(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R Z6869 u44 44) u108 108),(R (R (R Z2805 u102 102) u114 114) u120 120),(R (R (R Z2805 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u24 Z369 24),Z3814,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R Z1390 u95 95),(R Z5175 u120 120),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R Z2162 u44 44),Z5853,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3061 127),Z7032,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4536 u32 32) u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1737,(R Z5509 u90 90),Z1737,Z1737⟩,⟨Z2364,Z6344,Z2364,Z2364⟩,⟨Z3222,Z7343,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z748 79),Z4863,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1892,(R Z5672 u102 102),Z1892,Z1892⟩,⟨(R u49 Z2543 49),Z6663,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3432,(R (R Z7662 u44 44) u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3503,Z7689,(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z902 82) 84),Z4889,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1931,(R (R (R Z5724 u32 32) u96 96) u102 102),Z1931,Z1931⟩,⟨Z2655,Z6724,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z238 65),Z3697,(R (R Z7790 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R (R u87 Z1181 87) u95 95),(R Z5043 u76 76),(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨Z2063,(R Z5800 u102 102),Z2063,Z2063⟩,⟨(R u49 Z2930 49),Z6935,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3874,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1481,(R (R Z5352 u32 32) u96 96),Z1481,Z1481⟩,⟨(R Z2212 u44 44),Z5995,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3119,Z7117,Z3119,Z3119⟩⟩,⟨⟨Z691,(R Z4743 u76 76),Z691,Z691⟩,⟨Z1800,(R (R Z5555 u90 90) u102 102),Z1800,Z1800⟩,⟨(R Z2396 u102 102),(R (R Z6515 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3251 127),(R (R Z7469 u44 44) u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3569,Z7714,(R u82 (R u65 Z67 65) 82)⟩,⟨(R u84 Z1005 84),(R (R Z4912 u76 76) u102 102),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1977,(R (R (R Z5740 u32 32) u96 96) u120 120),Z1977,Z1977⟩,⟨(R u113 Z2727 113),Z6822,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z284,Z3738,(R (R Z7826 u44 44) u108 108),Z284⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R Z5127 u32 32) u96 96),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2108,(R Z5816 u102 102),Z2108,Z2108⟩,⟨Z2981,Z6983,Z2981,Z2981⟩⟩,⟨⟨Z483,(R (R Z4008 u32 32) u96 96),Z483,Z483⟩,⟨Z1519,(R Z5379 u120 120),Z1519,Z1519⟩,⟨Z2326,(R (R Z6084 u44 44) u108 108),Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z7136,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z711,Z4791,Z711,Z711⟩,⟨Z1828,(R (R Z5601 u32 32) u96 96),Z1828,Z1828⟩,⟨(R Z2476 u44 44),Z6559,(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3293 127),Z7615,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3633,Z7738,(R u65 Z128 65)⟩,⟨Z1059,(R (R Z4972 u76 76) u90 90),Z1059,Z1059⟩,⟨Z2022,(R Z5756 u102 102),Z2022,Z2022⟩,⟨Z2773,Z6846,Z2773,Z2773⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),Z3767,Z7852,(R u87 (R u79 Z334 79) 87)⟩,⟨Z1341,Z5153,Z1341,Z1341⟩,⟨Z2135,Z5834,Z2135,Z2135⟩,⟨Z3018,(R (R Z7011 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4380 u32 32) u90 90) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5396,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2352,Z6164,Z2352,Z2352⟩,⟨Z3210,(R (R Z7165 u44 44) u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z730 15),(R Z4840 u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1863,(R Z5647 u120 120),Z1863,Z1863⟩,⟨(R u49 Z2515 49),Z6616,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3355,Z7644,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3666,(R (R Z7762 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u82 Z1108 82),(R (R (R Z5011 u32 32) u76 76) u96 96),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2040,Z5781,Z2040,Z2040⟩,⟨(R u127 Z2846 127),(R (R Z6877 u44 44) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z386,Z3828,Z386,Z386⟩,⟨Z1397,Z5179,Z1397,Z1397⟩,⟨Z2170,(R Z5857 u120 120),Z2170,Z2170⟩,⟨Z3071,Z7066,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z634 15),(R (R (R Z4544 u32 32) u96 96) u120 120),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R (R Z5521 u32 32) u90 90) u96 96),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2368,Z6428,Z2368,Z2368⟩,⟨Z3226,(R (R Z7357 u44 44) u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z755 79),(R Z4869 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,(R (R (R Z5708 u32 32) u96 96) u102 102),Z1897,Z1897⟩,⟨(R u49 Z2549 49),(R (R Z6676 u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3439,Z7669,Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3455,Z7674,(R u1 Z5 1)⟩,⟨(R u15 Z762 15),(R Z4875 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),(R (R Z5713 u32 32) u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2622 113),(R (R Z6685 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3675,Z7767,(R u1 Z201 1)⟩,⟨(R u82 Z1120 82),(R (R Z5018 u76 76) u120 120),(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨Z2045,(R Z5787 u120 120),Z2045,Z2045⟩,⟨Z2871,Z6891,Z2871,Z2871⟩⟩,⟨⟨(R Z400 u88 88),Z3847,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u84 Z1429 84),Z5188,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2181,Z5862,Z2181,Z2181⟩,⟨(R Z3095 u44 44),(R (R Z7102 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4636,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,(R (R (R Z5535 u32 32) u90 90) u96 96),Z1782,Z1782⟩,⟨Z2375,Z6456,Z2375,Z2375⟩,⟨(R u63 Z3235 63),Z7423,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3524,Z7695,(R u1 Z36 1)⟩,⟨(R Z941 u20 20),Z4894,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1936,(R (R (R Z5729 u32 32) u96 96) u120 120),Z1936,Z1936⟩,⟨(R Z2671 u20 20),Z6737,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z261,Z3706,(R (R Z7803 u44 44) u108 108),Z261⟩,⟨(R (R u24 (R (R Z1207 u20 20) u23 23) 24) u32 32),Z5078,(R (R u24 (R (R Z1207 u20 20) u23 23) 24) u32 32),(R (R u24 (R (R Z1207 u20 20) u23 23) 24) u32 32)⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5805 u102 102),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u113 Z2947 113),(R (R Z6966 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3880,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1496 u95 95),(R (R Z5367 u32 32) u96 96),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2236 u108 108),Z6019,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3124,Z7125,Z3124,Z3124⟩⟩,⟨⟨Z696,(R Z4754 u90 90),Z696,Z696⟩,⟨Z1812,(R Z5568 u90 90),Z1812,Z1812⟩,⟨Z2401,Z6535,Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R (R Z7573 u44 44) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3579,Z7721,Z88⟩,⟨(R u84 Z1016 84),(R (R Z4938 u76 76) u90 90),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2001,(R (R Z5745 u32 32) u96 96),Z2001,Z2001⟩,⟨(R u113 Z2739 113),Z6830,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R Z295 u102 102),Z3745,(R (R Z7835 u44 44) u108 108),(R Z295 u102 102)⟩,⟨Z1294,(R (R Z5142 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2115,Z5823,Z2115,Z2115⟩,⟨Z2990,Z6989,Z2990,Z2990⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4148 u32 32) u96 96),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1536,(R Z5384 u102 102),Z1536,Z1536⟩,⟨Z2338,Z6096,Z2338,Z2338⟩,⟨Z3177,Z7152,Z3177,Z3177⟩⟩,⟨⟨Z716,(R Z4814 u90 90),Z716,Z716⟩,⟨(R Z1843 u44 44),(R (R Z5606 u32 32) u96 96),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2495,Z6572,Z2495,Z2495⟩,⟨Z3319,Z7633,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z146,Z3642,(R (R Z7749 u44 44) u108 108),Z146⟩,⟨(R u24 Z1078 24),(R (R Z4988 u76 76) u120 120),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2029,Z5762,Z2029,Z2029⟩,⟨Z2778,(R (R Z6858 u44 44) u108 108),Z2778,Z2778⟩⟩,⟨⟨(R u79 Z344 79),Z3794,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1371,(R Z5161 u102 102),Z1371,Z1371⟩,⟨Z2144,(R Z5840 u120 120),Z2144,Z2144⟩,⟨(R u63 Z3037 63),Z7019,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z576,(R (R Z4516 u32 32) u96 96),Z576,Z576⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5402,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2357,(R (R Z6276 u44 44) u108 108),Z2357,Z2357⟩,⟨Z3215,Z7170,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4853 u32 32) u96 96),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R Z1869 u108 108),(R (R Z5656 u32 32) u96 96),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u113 Z2530 113),Z6631,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3376,Z7649,Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3462,(R (R Z7681 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u79 Z786 79),(R Z4880 u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1923,(R (R (R Z5717 u32 32) u96 96) u102 102),Z1923,Z1923⟩,⟨(R u113 Z2633 113),Z6696,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3684,(R (R Z7777 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R u87 Z1168 87),(R (R Z5025 u76 76) u102 102),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨Z2049,(R Z5792 u102 102),Z2049,Z2049⟩,⟨(R u24 Z2878 24),Z6897,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R Z404 u88 88),Z3859,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1468,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1468,Z1468⟩,⟨(R Z2185 u108 108),(R Z5866 u120 120),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3101,Z7110,Z3101,Z3101⟩⟩,⟨⟨(R u79 Z659 79),Z4696,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1788,(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),Z1788,Z1788⟩,⟨Z2381,Z6487,Z2381,Z2381⟩,⟨(R u63 Z3241 63),Z7434,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,Z7701,(R u1 Z42 1)⟩,⟨(R u84 Z951 84),Z4900,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z1940,(R (R Z5733 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u84 Z2693 84),Z6768,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨Z270,Z3719,(R (R Z7810 u44 44) u108 108),Z270⟩,⟨Z1260,(R (R (R Z5104 u32 32) u90 90) u96 96),Z1260,Z1260⟩,⟨Z2083,(R Z5809 u102 102),Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6974,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z459,Z3884,Z459,Z459⟩,⟨Z1505,(R (R Z5371 u32 32) u96 96),Z1505,Z1505⟩,⟨Z2241,Z6032,Z2241,Z2241⟩,⟨(R u63 Z3138 63),Z7129,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z704,Z4764,Z704,Z704⟩,⟨Z1817,(R Z5577 u90 90),Z1817,Z1817⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6544,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),Z7581,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3593,(R (R Z7726 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R Z1046 u23 23),(R Z4944 u76 76),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2007,(R (R Z5749 u32 32) u96 96),Z2007,Z2007⟩,⟨Z2750,Z6836,Z2750,Z2750⟩⟩,⟨⟨(R Z299 u102 102),Z3759,(R (R Z7844 u44 44) u108 108),(R Z299 u102 102)⟩,⟨Z1301,(R (R Z5146 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2122,Z5827,Z2122,Z2122⟩,⟨Z2997,(R (R Z6996 u44 44) u108 108),Z2997,Z2997⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4272 u32 32) u96 96),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5388 u102 102),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2344,Z6140,Z2344,Z2344⟩,⟨Z3197,Z7156,Z3197,Z3197⟩⟩,⟨⟨Z720,(R (R Z4823 u90 90) u120 120),Z720,Z720⟩,⟨Z1848,(R Z5614 u120 120),Z1848,Z1848⟩,⟨(R Z2503 u108 108),Z6595,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3324,Z7637,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3649,Z7753,(R Z165 u20 20)⟩,⟨Z1085,(R (R (R Z5004 u32 32) u76 76) u96 96),Z1085,Z1085⟩,⟨Z2033,Z5768,Z2033,Z2033⟩,⟨(R (R Z2801 u114 114) u120 120),Z6866,(R (R Z2801 u114 114) u120 120),(R (R Z2801 u114 114) u120 120)⟩⟩,⟨⟨(R u24 Z359 24),Z3800,(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1382,Z5166,Z1382,Z1382⟩,⟨Z2154,Z5849,Z2154,Z2154⟩,⟨(R u127 Z3051 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4524 u32 32) u96 96),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1734,Z5411,Z1734,Z1734⟩,⟨Z2361,Z6327,Z2361,Z2361⟩,⟨Z3219,Z7336,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4857 u32 32) u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1880,(R (R Z5661 u32 32) u96 96),Z1880,Z1880⟩,⟨(R u113 Z2537 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R (R Z7655 u44 44) u108 108),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7686,(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4884,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1928,(R (R (R Z5721 u32 32) u96 96) u102 102),Z1928,Z1928⟩,⟨Z2645,Z6719,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z232 65),Z3690,(R (R Z7787 u44 44) u108 108),(R u65 Z232 65)⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R Z5033 u76 76) u120 120),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨Z2054,(R Z5796 u102 102),Z2054,Z2054⟩,⟨(R u49 Z2920 49),(R (R Z6927 u44 44) u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3866,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1473,(R Z5343 u102 102),Z1473,Z1473⟩,⟨Z2189,Z5959,Z2189,Z2189⟩,⟨Z3112,Z7114,Z3112,Z3112⟩⟩,⟨⟨Z688,(R (R (R Z4740 u32 32) u76 76) u96 96),Z688,Z688⟩,⟨Z1797,(R Z5544 u90 90),Z1797,Z1797⟩,⟨Z2390,Z6503,Z2390,Z2390⟩,⟨(R u127 Z3248 127),(R (R Z7456 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3559,Z7708,(R u82 (R u65 Z64 65) 82)⟩,⟨(R u84 (R u82 Z999 82) 84),(R (R Z4907 u76 76) u90 90),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1944,(R (R Z5737 u32 32) u96 96),Z1944,Z1944⟩,⟨(R u49 Z2707 49),Z6818,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z275,Z3733,(R (R Z7823 u44 44) u108 108),Z275⟩,⟨Z1280,(R (R Z5116 u32 32) u96 96),Z1280,Z1280⟩,⟨Z2104,(R Z5813 u102 102),Z2104,Z2104⟩,⟨Z2977,Z6980,Z2977,Z2977⟩⟩,⟨⟨Z475,Z3987,Z475,Z475⟩,⟨Z1510,Z5375,Z1510,Z1510⟩,⟨Z2318,Z6071,Z2318,Z2318⟩,⟨(R u127 Z3153 127),Z7133,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z708,(R (R Z4788 u32 32) u96 96),Z708,Z708⟩,⟨Z1822,(R (R Z5598 u32 32) u96 96),Z1822,Z1822⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6552 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3270 63),(R (R Z7600 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3613,Z7730,(R u65 Z118 65)⟩,⟨(R u87 Z1053 87),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),(R u87 Z1053 87),(R u87 Z1053 87)⟩,⟨Z2015,(R Z5753 u102 102),Z2015,Z2015⟩,⟨Z2767,Z6841,Z2767,Z2767⟩⟩,⟨⟨(R u15 Z318 15),Z3763,(R (R Z7848 u44 44) u108 108),(R u15 Z318 15)⟩,⟨Z1311,Z5150,Z1311,Z1311⟩,⟨Z2131,Z5831,Z2131,Z2131⟩,⟨(R (R Z3015 u90 90) u114 114),(R (R Z7004 u44 44) u108 108),(R (R Z3015 u90 90) u114 114),(R (R Z3015 u90 90) u114 114)⟩⟩,⟨⟨(R u15 Z531 15),Z4292,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1659,Z5393,Z1659,Z1659⟩,⟨Z2349,Z6155,Z2349,Z2349⟩,⟨Z3203,Z7162,Z3203,Z3203⟩⟩,⟨⟨(R u15 Z726 15),(R Z4835 u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1856,(R Z5623 u102 102),Z1856,Z1856⟩,⟨(R u49 Z2510 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,Z7641,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z174,Z3661,(R (R Z7759 u44 44) u108 108),Z174⟩,⟨(R u24 Z1092 24),(R (R (R Z5008 u32 32) u76 76) u96 96),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2037,(R Z5776 u120 120),Z2037,Z2037⟩,⟨Z2806,(R (R Z6874 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u24 Z372 24),Z3816,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R Z1392 u95 95),Z5176,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2167,(R Z5854 u120 120),Z2167,Z2167⟩,⟨(R u127 Z3062 127),Z7034,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R (R Z4540 u32 32) u96 96),Z618,Z618⟩,⟨Z1753,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1753,Z1753⟩,⟨Z2365,Z6403,Z2365,Z2365⟩,⟨Z3223,(R (R Z7348 u44 44) u108 108),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z750 79),Z4864,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1893,(R (R Z5677 u102 102) u120 120),Z1893,Z1893⟩,⟨(R u49 Z2544 49),Z6667,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3433,Z7663,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3505,Z7690,(R u65 Z30 65)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),Z4890,(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114),(R (R (R u82 (R Z915 u81 81) 82) u90 90) u114 114)⟩,⟨Z1932,(R (R Z5725 u32 32) u96 96),Z1932,Z1932⟩,⟨Z2658,(R (R Z6726 u44 44) u108 108),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z239 65),Z3699,Z7794,(R u65 Z239 65)⟩,⟨(R u24 Z1198 24),(R (R Z5051 u76 76) u120 120),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2065,(R Z5801 u102 102),Z2065,Z2065⟩,⟨(R u49 Z2932 49),Z6937,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3875,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1482,(R (R Z5363 u32 32) u96 96),Z1482,Z1482⟩,⟨(R Z2214 u44 44),Z6007,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z3120 u108 108),Z7118,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z692,(R Z4744 u76 76),Z692,Z692⟩,⟨Z1801,(R (R Z5558 u90 90) u102 102),Z1801,Z1801⟩,⟨Z2397,(R (R Z6516 u44 44) u108 108),Z2397,Z2397⟩,⟨(R u127 Z3253 127),Z7472,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3572,Z7715,(R u65 Z68 65)⟩,⟨(R u84 Z1006 84),(R Z4914 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1978,(R (R Z5741 u32 32) u96 96),Z1978,Z1978⟩,⟨(R u113 Z2731 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z285,Z3739,Z7828,Z285⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R Z5138 u32 32) u96 96),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2109,Z5817,Z2109,Z2109⟩,⟨Z2984,Z6984,Z2984,Z2984⟩⟩,⟨⟨Z484,Z4024,Z484,Z484⟩,⟨Z1520,Z5380,Z1520,Z1520⟩,⟨Z2327,Z6087,Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R (R Z7140 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z712,Z4795,Z712,Z712⟩,⟨Z1830,(R (R Z5602 u32 32) u96 96),Z1830,Z1830⟩,⟨(R Z2477 u44 44),Z6563,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3296 127),Z7616,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3635,Z7741,(R u65 Z129 65)⟩,⟨(R u87 Z1063 87),(R (R Z4975 u76 76) u90 90),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨Z2024,(R Z5757 u102 102),Z2024,Z2024⟩,⟨Z2774,Z6849,Z2774,Z2774⟩⟩,⟨⟨(R u79 Z335 79),Z3769,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1362,(R Z5157 u102 102),Z1362,Z1362⟩,⟨Z2136,(R Z5835 u120 120),Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z7012,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4428 u32 32) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5397,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2353,Z6168,Z2353,Z2353⟩,⟨Z3211,(R (R Z7166 u44 44) u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4849 u32 32) u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1865 u108 108),(R Z5650 u120 120),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u49 Z2517 49),Z6619,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3357,Z7645,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3668,Z7763,(R u84 Z186 84)⟩,⟨(R u82 Z1109 82),(R (R Z5012 u76 76) u102 102),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨Z2041,Z5782,Z2041,Z2041⟩,⟨(R u127 (R u87 Z2847 87) 127),Z6881,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩⟩,⟨⟨Z390,Z3829,Z390,Z390⟩,⟨Z1398,Z5183,Z1398,Z1398⟩,⟨Z2171,Z5858,Z2171,Z2171⟩,⟨Z3082,Z7075,Z3082,Z3082⟩⟩,⟨⟨Z643,(R (R Z4548 u32 32) u96 96),Z643,Z643⟩,⟨(R Z1762 u114 114),(R Z5528 u90 90),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2369,(R (R Z6431 u44 44) u108 108),Z2369,Z2369⟩,⟨Z3227,(R (R Z7365 u44 44) u108 108),Z3227,Z3227⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4870 u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1911,(R (R Z5709 u32 32) u96 96),Z1911,Z1911⟩,⟨(R u49 Z2597 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3445,Z7670,Z3445,Z3445⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3456,(R (R Z7678 u44 44) u108 108),(R u1 Z8 1)⟩,⟨(R u15 Z763 15),Z4876,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),(R (R (R Z5714 u32 32) u96 96) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2623 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,(R (R Z7771 u44 44) u108 108),(R u1 Z206 1)⟩,⟨(R u82 Z1121 82),(R (R Z5021 u76 76) u102 102),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨Z2046,(R Z5789 u102 102),Z2046,Z2046⟩,⟨(R u24 Z2872 24),Z6893,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨Z401,Z3848,Z401,Z401⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5189,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨Z2182,(R Z5863 u120 120),Z2182,Z2182⟩,⟨(R Z3096 u44 44),Z7104,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4640 u120 120),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R (R (R Z5536 u32 32) u90 90) u96 96),Z1783,Z1783⟩,⟨Z2377,(R (R Z6473 u44 44) u108 108),Z2377,Z2377⟩,⟨(R u63 Z3237 63),Z7427,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3525,Z7696,(R u1 Z37 1)⟩,⟨(R u87 (R u84 Z948 84) 87),(R Z4895 u120 120),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,⟨Z1937,(R (R Z5730 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2681,Z6741,Z2681,Z2681⟩⟩,⟨⟨Z262,Z3708,Z7804,Z262⟩,⟨Z1235,Z5080,Z1235,Z1235⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5806 u102 102),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2952 113),Z6971,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1497 u95 95),(R (R Z5368 u32 32) u96 96),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2237 u108 108),Z6023,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3126 63),Z7126,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z697,(R (R Z4757 u32 32) u96 96),Z697,Z697⟩,⟨Z1813,(R (R Z5569 u90 90) u120 120),Z1813,Z1813⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6539,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3260 127),Z7574,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3585,(R (R Z7723 u44 44) u108 108),(R u1 Z91 1)⟩,⟨(R (R u84 Z1021 84) u88 88),(R (R (R Z4941 u32 32) u76 76) u96 96),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2002,(R (R Z5746 u32 32) u96 96),Z2002,Z2002⟩,⟨(R u113 Z2743 113),Z6832,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R Z296 u102 102),Z3746,(R (R Z7836 u44 44) u108 108),(R Z296 u102 102)⟩,⟨Z1295,(R (R Z5143 u32 32) u96 96),Z1295,Z1295⟩,⟨Z2116,Z5824,Z2116,Z2116⟩,⟨Z2991,Z6990,Z2991,Z2991⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4173,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1546,(R Z5385 u102 102),Z1546,Z1546⟩,⟨Z2339,Z6123,Z2339,Z2339⟩,⟨Z3194,(R (R Z7153 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z717,(R (R (R Z4815 u32 32) u90 90) u96 96),Z717,Z717⟩,⟨(R Z1844 u44 44),(R (R Z5607 u32 32) u96 96),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨Z2496,(R (R Z6583 u44 44) u108 108),Z2496,Z2496⟩,⟨Z3320,Z7634,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z150,Z3644,Z7750,Z150⟩,⟨(R u24 Z1079 24),(R (R (R Z4991 u32 32) u76 76) u96 96),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2030,Z5763,Z2030,Z2030⟩,⟨Z2779,Z6859,Z2779,Z2779⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z3795,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨Z1376,(R (R Z5162 u102 102) u120 120),Z1376,Z1376⟩,⟨Z2145,Z5843,Z2145,Z2145⟩,⟨(R u127 Z3045 127),Z7020,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z579,(R (R (R Z4517 u32 32) u96 96) u102 102),Z579,Z579⟩,⟨Z1712,Z5403,Z1712,Z1712⟩,⟨Z2358,Z6288,Z2358,Z2358⟩,⟨Z3216,Z7171,Z3216,Z3216⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4854 u32 32) u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1870 u108 108),(R (R Z5658 u32 32) u96 96),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2531 113),(R (R Z6635 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,Z7650,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3463,Z7683,(R u65 Z20 65)⟩,⟨(R u79 Z788 79),Z4881,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1925,(R (R (R Z5718 u32 32) u96 96) u102 102),Z1925,Z1925⟩,⟨(R u113 Z2634 113),Z6703,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3686,Z7779,(R u65 Z225 65)⟩,⟨(R u87 Z1171 87),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨Z2050,(R (R Z5793 u102 102) u120 120),Z2050,Z2050⟩,⟨Z2880,Z6898,Z2880,Z2880⟩⟩,⟨⟨Z406,Z3860,Z406,Z406⟩,⟨Z1469,(R Z5333 u90 90),Z1469,Z1469⟩,⟨(R Z2186 u108 108),(R Z5867 u120 120),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3106,Z7111,Z3106,Z3106⟩⟩,⟨⟨(R u79 Z660 79),(R Z4733 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1789,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1789,Z1789⟩,⟨Z2384,Z6488,Z2384,Z2384⟩,⟨(R u63 Z3242 63),Z7437,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3551,Z7703,(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R Z4901 u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1941,(R (R Z5734 u32 32) u96 96),Z1941,Z1941⟩,⟨(R (R Z2694 u114 114) u120 120),(R (R Z6774 u44 44) u108 108),(R (R Z2694 u114 114) u120 120),(R (R Z2694 u114 114) u120 120)⟩⟩,⟨⟨Z271,Z3721,Z7813,Z271⟩,⟨Z1273,(R Z5105 u90 90),Z1273,Z1273⟩,⟨Z2084,(R Z5810 u102 102),Z2084,Z2084⟩,⟨(R u113 Z2958 113),Z6975,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,⟨Z1506,(R (R Z5372 u32 32) u96 96),Z1506,Z1506⟩,⟨Z2295,Z6060,Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7130,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z705,(R Z4765 u120 120),Z705,Z705⟩,⟨Z1818,(R Z5580 u90 90),Z1818,Z1818⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6547,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7583 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3595,Z7727,(R u65 Z115 65)⟩,⟨Z1048,(R Z4945 u76 76),Z1048,Z1048⟩,⟨Z2009,(R (R (R Z5750 u32 32) u96 96) u120 120),Z2009,Z2009⟩,⟨Z2753,Z6837,Z2753,Z2753⟩⟩,⟨⟨Z300,Z3760,(R (R Z7845 u44 44) u108 108),Z300⟩,⟨Z1304,(R (R Z5147 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2125,Z5828,Z2125,Z2125⟩,⟨Z3003,Z6997,Z3003,Z3003⟩⟩,⟨⟨Z512,(R Z4280 u102 102),Z512,Z512⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5389 u102 102),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨Z2345,Z6147,Z2345,Z2345⟩,⟨Z3198,Z7157,Z3198,Z3198⟩⟩,⟨⟨Z721,(R (R Z4827 u32 32) u96 96),Z721,Z721⟩,⟨Z1850,(R Z5620 u102 102),Z1850,Z1850⟩,⟨Z2504,Z6596,Z2504,Z2504⟩,⟨Z3325,(R (R Z7638 u44 44) u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3651,(R (R Z7754 u44 44) u108 108),(R Z166 u20 20)⟩,⟨Z1086,(R (R (R Z5005 u32 32) u76 76) u96 96),Z1086,Z1086⟩,⟨Z2034,(R Z5771 u120 120),Z2034,Z2034⟩,⟨(R (R (R Z2802 u102 102) u114 114) u120 120),Z6867,(R (R (R Z2802 u102 102) u114 114) u120 120),(R (R (R Z2802 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u24 Z365 24),Z3810,(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R Z1388 u95 95),Z5168,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2155,(R Z5850 u120 120),Z2155,Z2155⟩,⟨(R u127 Z3056 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4528 u32 32) u96 96),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1735,(R Z5412 u120 120),Z1735,Z1735⟩,⟨Z2362,(R (R Z6331 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3220,(R (R Z7338 u44 44) u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4858 u32 32) u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1881,(R (R Z5662 u32 32) u96 96),Z1881,Z1881⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R Z6656 u44 44) u108 108),(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3418,Z7657,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7687,(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4885,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1929,(R (R (R (R Z5722 u32 32) u96 96) u102 102) u120 120),Z1929,Z1929⟩,⟨Z2647,Z6720,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z233 65),Z3691,(R (R Z7788 u44 44) u108 108),(R u65 Z233 65)⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R Z5039 u76 76) u120 120),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨Z2055,(R Z5797 u102 102),Z2055,Z2055⟩,⟨(R u49 Z2921 49),Z6930,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3868,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1478,Z5344,Z1478,Z1478⟩,⟨Z2203,Z5991,Z2203,Z2203⟩,⟨Z3115,Z7115,Z3115,Z3115⟩⟩,⟨⟨Z689,(R Z4741 u76 76),Z689,Z689⟩,⟨Z1798,(R (R Z5552 u90 90) u102 102),Z1798,Z1798⟩,⟨Z2393,Z6504,Z2393,Z2393⟩,⟨(R u127 Z3249 127),(R (R Z7463 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3564,Z7710,(R u65 Z65 65)⟩,⟨(R u84 (R u82 Z1000 82) 84),(R (R (R Z4910 u32 32) u76 76) u96 96),(R u84 (R u82 Z1000 82) 84),(R u84 (R u82 Z1000 82) 84)⟩,⟨Z1948,(R (R Z5738 u32 32) u96 96),Z1948,Z1948⟩,⟨(R u49 Z2717 49),Z6819,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z276,Z3735,(R (R Z7824 u44 44) u108 108),Z276⟩,⟨(R (R Z1282 u81 81) u90 90),(R Z5118 u102 102),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2105,(R (R Z5814 u102 102) u120 120),Z2105,Z2105⟩,⟨Z2978,Z6981,Z2978,Z2978⟩⟩,⟨⟨Z478,(R (R Z4005 u32 32) u96 96),Z478,Z478⟩,⟨Z1517,Z5377,Z1517,Z1517⟩,⟨Z2319,Z6076,Z2319,Z2319⟩,⟨(R u127 Z3154 127),Z7134,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z709,Z4789,Z709,Z709⟩,⟨Z1824,(R (R (R Z5599 u32 32) u96 96) u102 102),Z1824,Z1824⟩,⟨Z2454,Z6555,Z2454,Z2454⟩,⟨(R u63 Z3272 63),Z7608,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3620,Z7734,(R u65 Z126 65)⟩,⟨Z1057,(R (R Z4969 u76 76) u90 90),Z1057,Z1057⟩,⟨Z2016,(R Z5754 u102 102),Z2016,Z2016⟩,⟨Z2768,(R (R Z6843 u44 44) u108 108),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z328 79),Z3764,Z7850,(R u79 Z328 79)⟩,⟨(R Z1312 u18 18),Z5151,(R Z1312 u18 18),(R Z1312 u18 18)⟩,⟨Z2133,(R Z5832 u120 120),Z2133,Z2133⟩,⟨(R (R Z3016 u90 90) u114 114),Z7007,(R (R Z3016 u90 90) u114 114),(R (R Z3016 u90 90) u114 114)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4377 u32 32) u90 90) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5394 u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2350,Z6156,Z2350,Z2350⟩,⟨Z3208,(R (R Z7163 u44 44) u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z727 15),Z4836,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1857,Z5628,Z1857,Z1857⟩,⟨(R u49 Z2511 49),(R (R Z6612 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3351,Z7642,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),Z3663,(R (R Z7760 u44 44) u108 108),(R u84 Z177 84)⟩,⟨Z1096,(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),Z1096,Z1096⟩,⟨Z2038,Z5779,Z2038,Z2038⟩,⟨(R u63 Z2808 63),(R (R Z6875 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z375,Z3817,Z375,Z375⟩,⟨(R Z1393 u95 95),Z5177,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2168,Z5855,Z2168,Z2168⟩,⟨(R u127 Z3063 127),Z7057,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4541 u32 32) u96 96) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5512 u90 90) u102 102),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2366,Z6407,Z2366,Z2366⟩,⟨Z3224,Z7349,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z751 79),(R Z4865 u120 120),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1894,Z5683,Z1894,Z1894⟩,⟨(R u49 Z2546 49),Z6668,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3434,Z7665,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3506,(R (R Z7692 u44 44) u108 108),(R u65 Z32 65)⟩,⟨Z917,(R Z4891 u120 120),Z917,Z917⟩,⟨Z1933,(R (R Z5726 u32 32) u96 96),Z1933,Z1933⟩,⟨Z2661,Z6729,Z2661,Z2661⟩⟩,⟨⟨Z244,Z3701,(R (R Z7798 u44 44) u108 108),Z244⟩,⟨(R (R u24 (R (R Z1203 u20 20) u23 23) 24) u32 32),(R (R Z5054 u76 76) u120 120),(R (R u24 (R (R Z1203 u20 20) u23 23) 24) u32 32),(R (R u24 (R (R Z1203 u20 20) u23 23) 24) u32 32)⟩,⟨Z2074,(R Z5802 u102 102),Z2074,Z2074⟩,⟨(R u113 Z2940 113),Z6939,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3876,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1491,(R (R (R Z5364 u32 32) u96 96) u102 102),Z1491,Z1491⟩,⟨Z2229,(R (R Z6011 u44 44) u108 108),Z2229,Z2229⟩,⟨(R Z3121 u108 108),Z7121,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z693,(R Z4747 u76 76),Z693,Z693⟩,⟨Z1808,(R Z5562 u90 90),Z1808,Z1808⟩,⟨(R Z2398 u102 102),Z6519,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3254 127),(R (R Z7480 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3574,Z7716,(R u82 (R u65 Z69 65) 82)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R Z4917 u76 76),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1989,(R (R Z5742 u32 32) u96 96),Z1989,Z1989⟩,⟨(R u113 Z2732 113),Z6826,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z287,Z3741,Z7830,Z287⟩,⟨Z1289,(R (R (R Z5139 u32 32) u96 96) u102 102),Z1289,Z1289⟩,⟨Z2110,Z5818,Z2110,Z2110⟩,⟨Z2986,Z6985,Z2986,Z2986⟩⟩,⟨⟨Z492,(R Z4060 u76 76),Z492,Z492⟩,⟨(R Z1526 u32 32),Z5381,(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨Z2328,Z6088,Z2328,Z2328⟩,⟨(R u127 Z3165 127),(R (R Z7147 u44 44) u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z713,(R Z4796 u120 120),Z713,Z713⟩,⟨Z1831,(R (R Z5603 u32 32) u96 96),Z1831,Z1831⟩,⟨Z2478,Z6564,Z2478,Z2478⟩,⟨(R (R Z3316 u96 96) u120 120),Z7617,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3637,(R (R Z7743 u44 44) u108 108),(R u65 Z130 65)⟩,⟨(R u87 Z1064 87),(R (R (R Z4976 u76 76) u90 90) u120 120),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨Z2025,(R (R Z5758 u102 102) u120 120),Z2025,Z2025⟩,⟨Z2775,(R (R Z6851 u44 44) u108 108),Z2775,Z2775⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z3773,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1364,(R Z5158 u102 102),Z1364,Z1364⟩,⟨Z2141,(R Z5836 u120 120),Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z7014,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4472 u32 32) u96 96),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5399,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2354,Z6264,Z2354,Z2354⟩,⟨Z3212,Z7167,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z732 15),(R (R (R Z4850 u32 32) u96 96) u102 102),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1866 u108 108),(R (R Z5653 u32 32) u96 96),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u49 Z2518 49),Z6623,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3359,Z7646,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3670,Z7764,(R Z189 u76 76)⟩,⟨Z1110,(R Z5014 u76 76),Z1110,Z1110⟩,⟨Z2042,(R Z5783 u120 120),Z2042,Z2042⟩,⟨(R u127 Z2849 127),Z6885,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨Z1404,(R Z5184 u120 120),Z1404,Z1404⟩,⟨Z2172,Z5859,Z2172,Z2172⟩,⟨Z3086,Z7095,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4552 u32 32) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R (R Z5532 u32 32) u90 90) u96 96),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2371,(R (R Z6432 u44 44) u108 108),Z2371,Z2371⟩,⟨Z3228,(R (R Z7378 u44 44) u108 108),Z3228,Z3228⟩⟩,⟨⟨Z758,(R Z4871 u102 102),Z758,Z758⟩,⟨Z1912,(R (R Z5710 u32 32) u96 96),Z1912,Z1912⟩,⟨(R u49 Z2598 49),(R (R Z6680 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,Z7671,Z3451,Z3451⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36137 ok36137)
