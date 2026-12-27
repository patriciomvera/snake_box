import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def s22553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13087506460) (lf 57349) (lf 57349)) (node (lf 6509830161) (lf 116562057658446) (lf 6509830161) (lf 6509830161)) (node (lf 8781650092566125297862) (lf 9002857859474782650376) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16577781943)) (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (node (lf 15772115115) (lf 105012756086796) (lf 15772115115) (lf 15772115115)) (node (lf 134704470319253) (lf 115454224236580) (lf 134704470319253) (lf 134704470319253)) (lf 2105473)) (node (node (lf 114908697059469) (lf 12214255640) (lf 114908697059469) (lf 114908697059469)) (node (lf 101717107859607) (lf 93464864096298) (lf 101717107859607) (lf 101717107859607)) (node (lf 794719) (lf 8117504248913009967172) (lf 794719) (lf 794719)) (lf 3195187)) (node (node (lf 3959660571) (lf 7822257252446690033710) (lf 3959660571) (lf 3959660571)) (node (lf 1153027620231151776) (lf 945864786217418822) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 16040943787) (lf 3375473))) (node (node (node (lf 1335435) (lf 1080971124227833896) (lf 1335435) (lf 1335435)) (node (lf 1315106069458231330) (lf 123159932829786) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 12396716473473078771784) (lf 828739301008506892) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 16846315739)) (node (node (lf 13624254603) (lf 119859854639194) (lf 13624254603) (lf 13624254603)) (node (lf 1071961176664260774) (lf 105013292859412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430134423) (lf 936839987327270950) (lf 14430134423) (lf 14430134423)) (lf 3293443)) (node (node (lf 10134659219) (lf 15033171992) (lf 10134659219) (lf 10134659219)) (node (lf 105565532897448) (lf 111057050353712) (lf 105565532897448) (lf 105565532897448)) (lf 9445746397716005126304) (lf 3350935)) (node (node (lf 33537051025429) (lf 12886392886) (lf 33537051025429) (lf 33537051025429)) (node (lf 13222035588) (lf 5460866824533992112136) (lf 13222035588) (lf 13222035588)) (lf 16175194287) (lf 3539321))) (node (node (node (lf 9463472261) (lf 927848737836482614) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 107764958093380) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222074355730) (lf 945837291111481364) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (lf 17249050869)) (node (node (lf 10537279629) (lf 756683907067609104) (lf 10537279629) (lf 10537279629)) (node (lf 11289920813158002606098) (lf 990873288258060308) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 138003542139083) (lf 936852081955274800) (lf 138003542139083) (lf 138003542139083)) (lf 3326229)) (node (node (lf 10182981044251920580612) (lf 954868684588482588) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 173726931304476) (lf 1098983324385181746) (lf 173726931304476) (lf 173726931304476)) (lf 1990851) (lf 3440975)) (node (node (lf 121508719730829) (lf 12886425658) (lf 121508719730829) (lf 121508719730829)) (node (lf 1035945575865442498) (lf 9002677715489687502856) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 1974481) (lf 878294295977984016))) (node (node (node (lf 11208351879) (lf 1572931) (lf 11208351879) (lf 11208351879)) (node (lf 10920724719606218145800) (lf 882780300131205128) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 64327672045651) (lf 8117450179329202356244) (lf 64327672045651) (lf 64327672045651)) (lf 974943)) (node (node (lf 13892706443) (lf 954842291477479440) (lf 13892706443) (lf 13892706443)) (node (lf 12685090965) (lf 115461539381284) (lf 12685090965) (lf 12685090965)) (node (lf 53332555767837) (lf 9002902918560800620594) (lf 53332555767837) (lf 53332555767837)) (lf 3195173)) (node (node (lf 14429642899) (lf 12886278184) (lf 14429642899) (lf 14429642899)) (node (lf 1548445) (lf 909832140706365500) (lf 1548445) (lf 1548445)) (lf 16577781927) (lf 3473751)) (node (node (lf 1319055) (lf 16107700336) (lf 1319055) (lf 1319055)) (node (lf 981897982089117834) (lf 8117315064743311228936) (lf 981897982089117834) (lf 981897982089117834)) (lf 16309182643) (lf 107214866432024)))) (node (node (node (node (lf 155659) (lf 1008913529384468508) (lf 155659) (lf 155659)) (node (lf 12953329809) (lf 131955220676686) (lf 12953329809) (lf 12953329809)) (node (lf 8781650092016033906830) (lf 8117459179931387346952) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1693423836756623476)) (node (node (lf 92368171745412) (lf 1597560) (lf 92368171745412) (lf 92368171745412)) (node (lf 12684976269) (lf 860290892316508172) (lf 12684976269) (lf 12684976269)) (node (lf 16443416773) (lf 891813885987192868) (lf 16443416773) (lf 16443416773)) (lf 8658034801)) (node (node (lf 114909770817677) (lf 1572888) (lf 114909770817677) (lf 114909770817677)) (node (lf 9076653869361651925142) (lf 945860936517435434) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 9003002007648207601732) (lf 1843423) (lf 1843423)) (lf 3326259)) (node (node (lf 10537361555) (lf 105564794191918) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 1098987168514957382) (lf 614467) (lf 614467)) (lf 16980517099) (lf 3506545))) (node (node (node (lf 7158066364012550996100) (lf 878304193596047406) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 15033368672) (lf 30239724216359) (lf 30239724216359)) (node (lf 123709085573265) (lf 7231925394598193938444) (lf 123709085573265) (lf 123709085573265)) (lf 16846119099)) (node (node (lf 13624369291) (lf 1135030264486920288) (lf 13624369291) (lf 13624369291)) (node (lf 26941189333009) (lf 81370236190740) (lf 26941189333009) (lf 26941189333009)) (node (lf 9076798001593970114710) (lf 7674674288259443916838) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3326217)) (node (node (lf 12013723795) (lf 1080983764853276696) (lf 12013723795) (lf 12013723795)) (node (lf 94902964506261946789871642) (lf 115455096930352) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 827459) (lf 3227973)) (node (node (lf 51131384569877) (lf 105565331062838) (lf 51131384569877) (lf 51131384569877)) (node (lf 47834058006599) (lf 7748263089678137262088) (lf 47834058006599) (lf 47834058006599)) (lf 16040911023) (lf 3391869))) (node (node (node (lf 13221601413) (lf 1080971125167358006) (lf 13221601413) (lf 13221601413)) (node (lf 8486322024707295297670) (lf 860264503768612872) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361361107) (lf 945837291111579668) (lf 133605361361107) (lf 133605361361107)) (lf 17249050813)) (node (node (lf 1140973579) (lf 864786795630805008) (lf 1140973579) (lf 1140973579)) (node (lf 12550824083) (lf 105014769303588) (lf 12550824083) (lf 12550824083)) (node (lf 120410684874907) (lf 1098986069003108400) (lf 120410684874907) (lf 120410684874907)) (lf 3522841)) (node (node (lf 117108525670547) (lf 123155772080156) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953559227) (lf 882806688410271800) (lf 12953559227) (lf 12953559227)) (lf 7852564549) (lf 3244369)) (node (node (lf 8117414157133615939724) (lf 123157785346106) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 44535120453701) (lf 828737101985251336) (lf 44535120453701) (lf 44535120453701)) (lf 7852679251) (lf 13087408144))) (node (node (node (lf 13356032135) (lf 138551351017539) (lf 13356032135) (lf 13356032135)) (node (lf 12416524425) (lf 945860934235734024) (lf 12416524425) (lf 12416524425)) (node (lf 64327135158293) (lf 9002956945263654748180) (lf 64327135158293) (lf 64327135158293)) (lf 2105591)) (node (node (lf 1187857) (lf 123154966773776) (lf 1187857) (lf 1187857)) (node (lf 103366442500244) (lf 860280998456541222) (lf 103366442500244) (lf 103366442500244)) (node (lf 139103322218715) (lf 9002956961756329164850) (lf 139103322218715) (lf 139103322218715)) (lf 3326245)) (node (node (lf 963870385950048390) (lf 954855485617012776) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1564735) (lf 1098983325056270396) (lf 1564735) (lf 1564735)) (lf 16108011688) (lf 3375457)) (node (node (lf 1564827) (lf 1080987068757049440) (lf 1564827) (lf 1564827)) (node (lf 61028331806791) (lf 846751500763267080) (lf 61028331806791) (lf 61028331806791)) (lf 13724918087124272316500) (lf 113262784528408)))) (node (node (node (node (lf 1204357) (lf 878297596123529256) (lf 1204357) (lf 1204357)) (node (lf 303139) (lf 119860995244116) (lf 303139) (lf 303139)) (node (lf 44535523123217) (lf 9002956938666584981512) (lf 44535523123217) (lf 44535523123217)) (lf 1693423836756607032)) (node (node (lf 1812045835) (lf 1008919579315667022) (lf 1812045835) (lf 1812045835)) (node (lf 12617859212) (lf 891789698409218060) (lf 12617859212) (lf 12617859212)) (node (lf 9003002017000365523092) (lf 936856480001851428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17249050849)) (node (node (lf 936836693155233932) (lf 131954281152536) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772715033) (lf 105015306240048) (lf 31339772715033) (lf 31339772715033)) (node (lf 1843297) (lf 9003002014245277368400) (lf 1843297) (lf 1843297)) (lf 3522871)) (node (node (lf 12550627475) (lf 123156980039726) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 990906273606893648) (lf 1663171) (lf 1663171)) (lf 16913400042) (lf 3309941))) (node (node (node (lf 2483101701) (lf 1008913530592428078) (lf 2483101701) (lf 2483101701)) (node (lf 88859811120685952419553314) (lf 16912449656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 123159329751184) (lf 7748515293456293724172) (lf 123159329751184) (lf 123159329751184)) (lf 114852675792889672658288700)) (node (node (lf 9887580933094851559428) (lf 702640708586242064) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1369121227842846736) (lf 860290892853379092) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1835222) (lf 7674674290458467172394) (lf 1835222) (lf 1835222)) (lf 3260685)) (node (node (lf 14161436819) (lf 6862972507520915324956) (lf 14161436819) (lf 14161436819)) (node (lf 138001260109995) (lf 134148203995184) (lf 138001260109995) (lf 138001260109995)) (lf 106994141370981130044981282) (lf 3162439)) (node (node (lf 85837127663781805736280076) (lf 116560447045686) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 98531217821735768226848834) (lf 666607514862911496) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1657395039200723024) (lf 3539325))) (node (node (node (lf 2617319431) (lf 927848738104918074) (lf 2617319431) (lf 2617319431)) (node (lf 22542605918217) (lf 860278797419986952) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410953375891) (lf 9002812830075578630164) (lf 120410953375891) (lf 120410953375891)) (lf 16980353213)) (node (node (lf 3154239499) (lf 8043600150440423374864) (lf 3154239499) (lf 3154239499)) (node (lf 133603213598867) (lf 105015306240036) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956933029609626) (lf 1098992666072973360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3522845)) (node (node (lf 14295474325) (lf 6862972514117985091624) (lf 14295474325) (lf 14295474325)) (node (lf 12685107357) (lf 936853738202202168) (lf 12685107357) (lf 12685107357)) (lf 6912794663) (lf 3195219)) (node (node (lf 221207) (lf 116561118134344) (lf 221207) (lf 221207)) (node (lf 1477224663142154248) (lf 936823494652755976) (lf 1477224663142154248) (lf 1477224663142154248)) (lf 16577896691) (lf 1008913528579162128))) (node (node (node (lf 40133852274697) (lf 123156241842248) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994520702000933650442) (lf 990866691188293640) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327135043605) (lf 882796790993436708) (lf 64327135043605) (lf 64327135043605)) (lf 2056439)) (node (node (lf 44531361882121) (lf 10469212184) (lf 44531361882121) (lf 44531361882121)) (node (lf 134153036562580) (lf 860290894061338662) (lf 134153036562580) (lf 134153036562580)) (node (lf 139103053766813) (lf 7674737348549831868472) (lf 139103053766813) (lf 139103053766813)) (lf 3424553)) (node (node (lf 31338296188949) (lf 131952670539816) (lf 31338296188949) (lf 31338296188949)) (node (lf 1581247) (lf 936856487451033668) (lf 1581247) (lf 1581247)) (lf 1925227) (lf 3490145)) (node (node (lf 1564815) (lf 14227767368) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929432590) (lf 990866690986606600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 16980549845) (lf 123158389325848)))) (node (node (node (node (lf 1204359) (lf 927848736896958504) (lf 1204359) (lf 1204359)) (node (lf 1368227) (lf 119861129461846) (lf 1368227) (lf 1368227)) (node (lf 62128917192777) (lf 7674512144379207122956) (lf 62128917192777) (lf 62128917192777)) (lf 16980599027)) (node (node (lf 5033517067) (lf 1008923977362178134) (lf 5033517067) (lf 5033517067)) (node (lf 61026184060967) (lf 990896930777956364) (lf 61026184060967) (lf 61026184060967)) (node (lf 12618104422856248672278) (lf 990906273405468708) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 17248821441)) (node (node (lf 3422724115) (lf 116553870278680) (lf 3422724115) (lf 3422724115)) (node (lf 12953526455) (lf 107758515421232) (lf 12953526455) (lf 12953526455)) (lf 15101305041) (lf 3506491)) (node (node (lf 14698373275) (lf 9298113871936450363438) (lf 14698373275) (lf 14698373275)) (node (lf 97926681115941660810297348) (lf 1098993770618060882) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449731119) (lf 3408249))) (node (node (node (lf 4630618117) (lf 107215270101046) (lf 4630618117) (lf 4630618117)) (node (lf 96218610196615) (lf 105014501302310) (lf 96218610196615) (lf 96218610196615)) (node (lf 102158438020456222141603906) (lf 9002956940865608237068) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (lf 139105067245789)) (node (node (lf 1206980094371930116) (lf 85771570872336) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1466419) (lf 936853735786283028) (lf 1466419) (lf 1466419)) (node (lf 50033349713947) (lf 1098976173398310960) (lf 50033349713947) (lf 50033349713947)) (lf 3522833)) (node (node (lf 15944596496389) (lf 864791194482688028) (lf 15944596496389) (lf 15944596496389)) (node (lf 9224227824150619963546) (lf 891817741525762098) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 1892515) (lf 3424585)) (node (node (lf 121508719763613) (lf 12214796342) (lf 121508719763613) (lf 121508719763613)) (node (lf 127008023109831) (lf 7453151213295266594824) (lf 127008023109831) (lf 127008023109831)) (lf 1657395039200477232) (lf 3506559))) (node (node (node (lf 9597689991) (lf 1080971125435793466) (lf 9597689991) (lf 9597689991)) (node (lf 31339370061861) (lf 860288693024784392) (lf 31339370061861) (lf 31339370061861)) (node (lf 8929206032956583854226) (lf 7748479269057321205780) (lf 8929206032956583854226) (lf 8929206032956583854226)) (lf 1056863)) (node (node (lf 9731956871) (lf 954868683783176208) (lf 9731956871) (lf 9731956871)) (node (lf 16443187379) (lf 107758515421220) (lf 16443187379) (lf 16443187379)) (node (lf 53332555816989) (lf 9002857882564526833714) (lf 53332555816989) (lf 53332555816989)) (lf 3473695)) (node (node (lf 3691192343) (lf 864791195287994408) (lf 3691192343) (lf 3691192343)) (node (lf 16980123837) (lf 1098979471933562936) (lf 16980123837) (lf 16980123837)) (lf 1892519) (lf 3342675)) (node (node (lf 778263) (lf 14228652116) (lf 778263) (lf 778263)) (node (lf 99740291233317385788735498) (lf 6789149491433807593480) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 16577880275) (lf 107212852920344))) (node (node (node (lf 79791760605864921497911300) (lf 14362894422) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 12550791339) (lf 666609717040283660) (lf 12550791339) (lf 12550791339)) (node (lf 16443416787) (lf 101158828245028) (lf 16443416787) (lf 16443416787)) (lf 2023615)) (node (node (lf 82209907356971112272592904) (lf 981877083783626776) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 93696104730989123407757334) (lf 990896932522786854) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1135030266232520860) (lf 7674728343549600366652) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3260715)) (node (node (lf 10330428900450345598996) (lf 864791195690647598) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106115557171361) (lf 990899676537126980) (lf 106115557171361) (lf 106115557171361)) (lf 2056427) (lf 3260771)) (node (node (lf 2214830097) (lf 16107044936) (lf 2214830097) (lf 2214830097)) (node (lf 131405532717255) (lf 7231970428395444469768) (lf 131405532717255) (lf 131405532717255)) (lf 7986667575) (lf 878294296783290396))))) (node (node (node (node (node (lf 90117) (lf 927848736091652124) (lf 90117) (lf 90117)) (node (lf 10805813393) (lf 117661569302606) (lf 10805813393) (lf 10805813393)) (node (lf 8191291231262545068174) (lf 7748515291257270468616) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16577650871)) (node (node (lf 92918464454789) (lf 16107462768) (lf 92918464454789) (lf 92918464454789)) (node (lf 102816082649227) (lf 76972189679628) (lf 102816082649227) (lf 102816082649227)) (node (lf 14832804037) (lf 134148203610148) (lf 14832804037) (lf 14832804037)) (lf 8658067577)) (node (node (lf 114908697059465) (lf 981884780365135896) (lf 114908697059465) (lf 114908697059465)) (node (lf 135801968418983) (lf 860290894329774122) (lf 135801968418983) (lf 135801968418983)) (node (lf 778331) (lf 9002947964452679057476) (lf 778331) (lf 778331)) (lf 3227955)) (node (node (lf 6107144219) (lf 12886327342) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 945864779774967878) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 16846250187) (lf 3441009))) (node (node (node (lf 1597579) (lf 107213658980392) (lf 1597579) (lf 1597579)) (node (lf 10773348921001831055364) (lf 14630715482) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12396644407632502259728) (lf 882782497342259212) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 16846315707)) (node (node (lf 11476787339) (lf 1135026965952036954) (lf 11476787339) (lf 11476787339)) (node (lf 1071961176664260750) (lf 860278798225293332) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650887) (lf 9002812839971183280166) (lf 16577650887) (lf 16577650887)) (lf 3211529)) (node (node (lf 10403094675) (lf 16107044888) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 114362027737136) (lf 1531963) (lf 1531963)) (lf 843877) (lf 3547567)) (node (node (lf 18143888187405) (lf 954868686333313078) (lf 18143888187405) (lf 18143888187405)) (node (lf 116561454579844) (lf 630578717038575624) (lf 116561454579844) (lf 116561454579844)) (lf 16040943823) (lf 3187075))) (node (node (node (lf 10000343173) (lf 963877534855512118) (lf 10000343173) (lf 10000343173)) (node (lf 8486322024707362447522) (lf 115461539487826) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 120410953392339) (lf 990873288056274964) (lf 120410953392339) (lf 120410953392339)) (lf 141304224719069)) (node (node (lf 10537246853) (lf 92368640737296) (lf 10537246853) (lf 10537246853)) (node (lf 11289920815357025861650) (lf 1098983322371915796) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 121510733373595) (lf 891820483057057840) (lf 121510733373595) (lf 121510733373595)) (lf 3375385)) (node (node (lf 10182981046450943836164) (lf 10469572636) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 173731159187514) (lf 1098976173398679602) (lf 173731159187514) (lf 173731159187514)) (lf 1990819) (lf 3457359)) (node (node (lf 6936696433977169445004) (lf 954868686601748538) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 963883583311200390) (lf 747672307484622856) (lf 963883583311200390) (lf 963883583311200390)) (lf 17248952529) (lf 878297594512916496))) (node (node (node (lf 13355835527) (lf 1597632) (lf 13355835527) (lf 13355835527)) (node (lf 101716168335497) (lf 891817738707189768) (lf 101716168335497) (lf 101716168335497)) (node (lf 51132995624981) (lf 9002893894868871446548) (lf 51132995624981) (lf 51132995624981)) (lf 909375)) (node (node (lf 11745222791) (lf 981863889644355600) (lf 11745222791) (lf 11745222791)) (node (lf 16443220153) (lf 120959097602084) (lf 16443220153) (lf 16443220153)) (node (lf 68725987057693) (lf 9002920932959310135346) (lf 68725987057693) (lf 68725987057693)) (lf 3227941)) (node (node (lf 12282159239) (lf 105564391538728) (lf 12282159239) (lf 12282159239)) (node (lf 2072765) (lf 936853738470637628) (lf 2072765) (lf 2072765)) (lf 15503777959) (lf 3440987)) (node (node (lf 1564833) (lf 1572984) (lf 1564833) (lf 1564833)) (node (lf 1053955576127045770) (lf 9002758780282980319240) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 9224480056519836713138) (lf 13087801368)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1080971123422527516) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 13825409102) (lf 15100813457) (lf 15100813457)) (node (lf 1712209) (lf 9002902895471056437256) (lf 1712209) (lf 1712209)) (lf 13872528070710259515448)) (node (node (lf 92368641532038) (lf 16913031292) (lf 92368641532038) (lf 92368641532038)) (node (lf 1548459) (lf 882810539720867852) (lf 1548459) (lf 1548459)) (node (lf 14295802005) (lf 936849882931986468) (lf 14295802005) (lf 14295802005)) (lf 8658034785)) (node (node (lf 720655664502898824) (lf 116561118134296) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 9076653869361651826838) (lf 990896932791222314) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 8117504250012521594950) (lf 1827035) (lf 1827035)) (lf 3359031)) (node (node (lf 10537361547) (lf 1135012670891589678) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 945870283775557712) (lf 680003) (lf 680003)) (lf 1974507) (lf 3539313))) (node (node (node (lf 1089541) (lf 13087653934) (lf 1089541) (lf 1089541)) (node (lf 30239724199943) (lf 138553498501216) (lf 30239724199943) (lf 30239724199943)) (node (lf 132505178595473) (lf 9002812825677532119052) (lf 132505178595473) (lf 132505178595473)) (lf 9298289549712696230074)) (node (node (lf 13624500363) (lf 131954482544752) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688745) (lf 860285395295158292) (lf 62125695688745) (lf 62125695688745)) (node (lf 15101255893) (lf 8117504232420335550502) (lf 15101255893) (lf 15101255893)) (lf 3178765)) (node (node (lf 14161207443) (lf 1135030259721961496) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 120959097602096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 876647) (lf 3260741)) (node (node (lf 51131384569869) (lf 1135012671428460598) (lf 51131384569869) (lf 51131384569869)) (node (lf 56630687899719) (lf 8117197971152999383048) (lf 56630687899719) (lf 56630687899719)) (lf 16040714415) (lf 3416479))) (node (node (node (lf 13221666949) (lf 107214598504502) (lf 13221666949) (lf 13221666949)) (node (lf 1384489) (lf 630578720997998600) (lf 1384489) (lf 1384489)) (node (lf 120410819158163) (lf 1098959680723877908) (lf 120410819158163) (lf 120410819158163)) (lf 16980549853)) (node (node (lf 1140973575) (lf 95667175669776) (lf 1140973575) (lf 1140973575)) (node (lf 16308986035) (lf 4228251684) (lf 16308986035) (lf 16308986035)) (node (lf 9224371956933029675210) (lf 936857579513495600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3375389)) (node (node (lf 14295408787) (lf 131951865233436) (lf 14295408787) (lf 14295408787)) (node (lf 12953559227) (lf 891817741928415288) (lf 12953559227) (lf 12953559227)) (lf 7852564517) (lf 3293521)) (node (node (lf 8117414155484147122316) (lf 131953878499386) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 40136939708425) (lf 882780298319003656) (lf 40136939708425) (lf 40136939708425)) (lf 7852679219) (lf 963877532305375248))) (node (node (node (lf 7305658333200028598407) (lf 1335368) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 101166412513416) (lf 945830694914506760) (lf 101166412513416) (lf 101166412513416)) (node (lf 64327672045637) (lf 9003001981259928535060) (lf 64327672045637) (lf 64327672045637)) (lf 2105583)) (node (node (lf 9346855575561) (lf 131951059927056) (lf 9346855575561) (lf 9346855575561)) (node (lf 134153036562610) (lf 105014500917286) (lf 134153036562610) (lf 134153036562610)) (node (lf 123709890977949) (lf 9003001997752602951730) (lf 123709890977949) (lf 123709890977949)) (lf 3162407)) (node (node (lf 13745439023113) (lf 981877083783888936) (lf 13745439023113) (lf 13745439023113)) (node (lf 516155) (lf 891820491177246788) (lf 516155) (lf 516155)) (lf 16108011688) (lf 3408225)) (node (node (lf 1826971) (lf 131954281218160) (lf 1826971) (lf 1826971)) (node (lf 61028197556295) (lf 882780298319101960) (lf 61028197556295) (lf 61028197556295)) (lf 13724936101522781798484) (lf 117658683621400)))) (node (node (node (node (lf 1335429) (lf 878301994170105896) (lf 1335429) (lf 1335429)) (node (lf 319523) (lf 123159530176596) (lf 319523) (lf 319523)) (node (lf 62128917192783) (lf 9003001974662858768392) (lf 62128917192783) (lf 62128917192783)) (lf 2056315)) (node (node (lf 2885787659) (lf 1080977173353726030) (lf 2885787659) (lf 2885787659)) (node (lf 26941189349415) (lf 909832137485139980) (lf 26941189349415) (lf 26941189349415)) (node (lf 1761367) (lf 945863679390810148) (lf 1761367) (lf 1761367)) (lf 17249050817)) (node (node (lf 936836693155233928) (lf 12885884952) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 66524279136297) (lf 105015708942384) (lf 66524279136297) (lf 66524279136297)) (node (lf 12987084341976450695200) (lf 9003002015344788996178) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 3359035)) (node (node (lf 14698111123) (lf 131953073193006) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 1098992671106433104) (lf 1728707) (lf 1728707)) (lf 1957999) (lf 3342709))) (node (node (node (lf 4630585349) (lf 1080971124630487086) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 105012488036360) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 131955422773392) (lf 9002893890470824935436) (lf 131955422773392) (lf 131955422773392)) (lf 14020102025499227422780)) (node (node (lf 1206973497100812292) (lf 105562780139536) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1369155862660497448) (lf 882810540257738772) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1835220) (lf 8117504234619358806058) (lf 1835220) (lf 1835220)) (lf 3293453)) (node (node (lf 7748434236364146507923) (lf 864786796436111388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001260109979) (lf 860288695843356722) (lf 138001260109979) (lf 138001260109979)) (lf 1925351) (lf 3227975)) (node (node (lf 121506572230805) (lf 119858981978166) (lf 121506572230805) (lf 121506572230805)) (node (lf 98530627489893313900199942) (lf 6936642379230459625480) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1657386792661942320) (lf 3359103))) (node (node (node (lf 4764803079) (lf 963877535123947578) (lf 4764803079) (lf 4764803079)) (node (lf 31339370061863) (lf 105012487651336) (lf 31339370061863) (lf 31339370061863)) (node (lf 133605092909203) (lf 7305757411287486660628) (lf 133605092909203) (lf 133605092909203)) (lf 9445872513900345000124)) (node (node (lf 3154239495) (lf 864793392700669968) (lf 3154239495) (lf 3154239495)) (node (lf 8929061901273685835922) (lf 105015708942372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9224371956382669815962) (lf 1098993765584617520) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3359007)) (node (node (lf 14295408773) (lf 864786797241417768) (lf 14295408773) (lf 14295408773)) (node (lf 16980091067) (lf 945860937456959544) (lf 16980091067) (lf 16980091067)) (lf 1958119) (lf 3227987)) (node (node (lf 221199) (lf 119859653066824) (lf 221199) (lf 221199)) (node (lf 12175256455500754599946) (lf 990866690986508296) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16846332147) (lf 1080971122617221136))) (node (node (node (lf 40134926016521) (lf 123158389325896) (lf 40134926016521) (lf 40134926016521)) (node (lf 10994736881380318601250) (lf 1098983321566609416) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 12544308438262509879364) (lf 936839987327189028) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 2056431)) (node (node (lf 44533509398541) (lf 105564390883352) (lf 44533509398541) (lf 44533509398541)) (node (lf 1499191) (lf 882810541465698342) (lf 1499191) (lf 1499191)) (node (lf 139103322218709) (lf 7674755362948341383224) (lf 139103322218709) (lf 139103322218709)) (lf 3162411)) (node (node (lf 31337759285257) (lf 11275272232) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564859) (lf 945863686705791044) (lf 1564859) (lf 1564859)) (lf 7181262891) (lf 3514795)) (node (node (lf 8191210140627507527822) (lf 14362001480) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 114912858300615) (lf 9002812823478508863496) (lf 114912858300615) (lf 114912858300615)) (lf 138554908754132) (lf 131954482479128)))) (node (node (node (node (lf 1335431) (lf 963877533915988008) (lf 1335431) (lf 1335431)) (node (lf 1400995) (lf 123159664394326) (lf 1400995) (lf 1400995)) (node (lf 53331750363153) (lf 7748299120674179547148) (lf 53331750363153) (lf 53331750363153)) (lf 16980599019)) (node (node (lf 9597722763) (lf 1080981571400237142) (lf 9597722763) (lf 9597722763)) (node (lf 96218744414351) (lf 990868890211549196) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 990907372917112868) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3162371)) (node (node (lf 5570207763) (lf 119852807815192) (lf 5570207763) (lf 5570207763)) (node (lf 12416639145) (lf 108864469516336) (lf 12416639145) (lf 12416639145)) (lf 17248821469) (lf 3522875)) (node (node (lf 8043618171440365453450) (lf 864793395250806838) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 11953940565910645915652) (lf 1098993765584724050) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175194347) (lf 3424633))) (node (node (node (lf 2483200005) (lf 107214598111286) (lf 2483200005) (lf 2483200005)) (node (lf 127005338443943) (lf 12818571312) (lf 127005338443943) (lf 127005338443943)) (node (lf 102157552558725185994768402) (lf 81367081975828) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 139105067245757)) (node (node (lf 9731940491) (lf 8043483056850111528976) (lf 9731940491) (lf 9731940491)) (node (lf 32439284424723) (lf 945860935041040404) (lf 32439284424723) (lf 32439284424723)) (node (lf 104576584825608357357895706) (lf 882806686598234160) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3178773)) (node (node (lf 46731190542357) (lf 100066027552796) (lf 46731190542357) (lf 46731190542357)) (node (lf 9224227823600260169882) (lf 936853737799548978) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 1990891) (lf 3162443)) (node (node (lf 103914386137229) (lf 138550679928886) (lf 103914386137229) (lf 103914386137229)) (node (lf 118211393151111) (lf 7674512142180183867400) (lf 118211393151111) (lf 118211393151111)) (lf 1974511) (lf 3539327))) (node (node (node (lf 10134560903) (lf 107214866939962) (lf 10134560903) (lf 10134560903)) (node (lf 26940786647049) (lf 828737104602660872) (lf 26940786647049) (lf 26940786647049)) (node (lf 8929206034056095482002) (lf 8117414150532183326740) (lf 8929206034056095482002) (lf 8929206034056095482002)) (lf 1007735)) (node (node (lf 11745239183) (lf 1008911879311720464) (lf 11745239183) (lf 11745239183)) (node (lf 12685041813) (lf 108864469516324) (lf 12685041813) (lf 12685041813)) (node (lf 51133398294557) (lf 7674728338052042227762) (lf 51133398294557) (lf 51133398294557)) (lf 3490079)) (node (node (lf 5838675991) (lf 100066832859176) (lf 5838675991) (lf 5838675991)) (node (lf 12953559197) (lf 882810542942093372) (lf 12953559197) (lf 12953559197)) (lf 16040911047) (lf 3490133)) (node (node (lf 86441664369572614215221262) (lf 14362869846) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129207314800843) (lf 7231871349203642138632) (lf 129207314800843) (lf 129207314800843)) (lf 16577880243) (lf 107213658325016))) (node (node (node (lf 79791760605869319544422404) (lf 14631067738) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11745452171) (lf 105012755988492) (lf 11745452171) (lf 11745452171)) (node (lf 14295916693) (lf 107756703318052) (lf 14295916693) (lf 14295916693)) (lf 1958111)) (node (node (lf 82209907429036952849072140) (lf 105564793585688) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 101717107957927) (lf 1098983323579875366) (lf 101717107957927) (lf 101717107957927)) (node (lf 1135028616763703452) (lf 7674737350748855124028) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 3244337)) (node (node (lf 10330428900450345598984) (lf 100067235512366) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 869299194305118368) (lf 1098986074036666436) (lf 869299194305118368) (lf 869299194305118368)) (lf 1925323) (lf 3342691)) (node (node (lf 6509830173) (lf 983112) (lf 6509830173) (lf 6509830173)) (node (lf 113813078204559) (lf 7305757404690416893960) (lf 113813078204559) (lf 113813078204559)) (lf 16577880279) (lf 878297595318222876))))) (node (node (node (node (node (lf 155653) (lf 963877533110681628) (lf 155653) (lf 155653)) (node (lf 12953329821) (lf 119860592590926) (lf 12953329821) (lf 12953329821)) (node (lf 8781650092566125297806) (lf 9002893888271801679880) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1112522164304265398)) (node (node (lf 756683911430455428) (lf 16107724912) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 129205167055019) (lf 860285394758287372) (lf 129205167055019) (lf 129205167055019)) (node (lf 16443482325) (lf 1098976173398310948) (lf 16443482325) (lf 16443482325)) (lf 8658067569)) (node (node (lf 88520417976457) (lf 105565598990360) (lf 88520417976457) (lf 88520417976457)) (node (lf 7010591510958326464662) (lf 882810541734133802) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 8117513256112264724548) (lf 778327) (lf 778327)) (lf 3277107)) (node (node (lf 6107127819) (lf 954868685796442158) (lf 6107127819) (lf 6107127819)) (node (lf 565315) (lf 990900782491205702) (lf 565315) (lf 565315)) (lf 16846250155) (lf 3457393))) (node (node (node (lf 1335443) (lf 819750800632234030) (lf 1335443) (lf 1335443)) (node (lf 1315106069256880132) (lf 138553095848026) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 12396716473473078771728) (lf 936825693676011532) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16846250203)) (node (node (lf 13624270987) (lf 1080987068958376032) (lf 13624270987) (lf 13624270987)) (node (lf 1071961176664227982) (lf 860280997248581652) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14430036119) (lf 7231952430489609371686) (lf 14430036119) (lf 14430036119)) (lf 3260681)) (node (node (lf 12013707411) (lf 983064) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 114355585286192) (lf 33539064487979) (lf 33539064487979)) (lf 876645) (lf 3178821)) (node (node (lf 33537050976269) (lf 981890284097585206) (lf 33537050976269) (lf 33537050976269)) (node (lf 116561454579844) (lf 6936606350433440595976) (lf 116561454579844) (lf 116561454579844)) (lf 16040943791) (lf 3219847))) (node (node (node (lf 13221568645) (lf 981891933365026870) (lf 13221568645) (lf 13221568645)) (node (lf 8486285992611741450374) (lf 120959097626716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 133605092925651) (lf 882786895388868628) (lf 133605092925651) (lf 133605092925651)) (lf 141304224719037)) (node (node (lf 702640716170477700) (lf 7822176171160722800656) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12550856883) (lf 1098959680724262932) (lf 12550856883) (lf 12550856883)) (node (lf 138003542139035) (lf 936856480001851440) (lf 138003542139035) (lf 138003542139035)) (lf 3424537)) (node (node (lf 10182981046451145187332) (lf 981870486714122268) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1423205656064114716) (lf 860290895269298232) (lf 1423205656064114716) (lf 1423205656064114716)) (lf 1597603) (lf 3490127)) (node (node (lf 8117288054694580748428) (lf 1135012671696896058) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1035941177349128326) (lf 765686706262540296) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 1990771) (lf 878301992559493136))) (node (node (node (lf 11208417415) (lf 116561118134339) (lf 11208417415) (lf 11208417415)) (node (lf 12416524455) (lf 891787499385962504) (lf 12416524455) (lf 12416524455)) (node (lf 64327135158341) (lf 8117504222524730900500) (lf 64327135158341) (lf 64327135158341)) (lf 115457138689183988937637950)) (node (node (lf 13892706439) (lf 113259361976336) (lf 13892706439) (lf 13892706439)) (node (lf 16443187349) (lf 134153237332004) (lf 16443187349) (lf 16443187349)) (node (lf 68725718556701) (lf 8117504239017405317170) (lf 68725718556701) (lf 68725718556701)) (lf 3260709)) (node (node (lf 14429642887) (lf 1135012670488936488) (lf 14429642887) (lf 14429642887)) (node (lf 16980091037) (lf 945860937725395004) (lf 16980091037) (lf 16980091037)) (lf 16175128745) (lf 3490139)) (node (node (lf 1269911) (lf 16913006716) (lf 1269911) (lf 1269911)) (node (lf 1053962173196812426) (lf 9002776794681489833992) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 2007157) (lf 1335320)))) (node (node (node (node (lf 1106053) (lf 107212853674012) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 138552290541646) (lf 15101075617) (lf 15101075617)) (node (lf 53331750412361) (lf 9002920909869565952008) (lf 53331750412361) (lf 53331750412361)) (lf 1693419988264583224)) (node (node (lf 92368641532036) (lf 963883583041880142) (lf 92368641532036) (lf 92368641532036)) (node (lf 1400973) (lf 882782499154460684) (lf 1400973) (lf 1400973)) (node (lf 16443416725) (lf 990893079265738788) (lf 16443416725) (lf 16443416725)) (lf 8657969249)) (node (node (lf 7674566190327676371080) (lf 119859653066776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 9076653868811560468630) (lf 1098983323848310826) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 8117504252211544850506) (lf 1827031) (lf 1827031)) (lf 3424567)) (node (node (lf 12550643867) (lf 11677532206) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 990906273405468735) (lf 1614019) (lf 1614019)) (lf 2072811) (lf 3178869))) (node (node (node (lf 872488965) (lf 963877534318641198) (lf 872488965) (lf 872488965)) (node (lf 56628540203047) (lf 16107110512) (lf 56628540203047) (lf 56628540203047)) (node (lf 132506252353681) (lf 7674674273965792755724) (lf 132506252353681) (lf 132506252353681)) (lf 2072701)) (node (node (lf 1155085) (lf 1135039060579942512) (lf 1155085) (lf 1155085)) (node (lf 62125695688721) (lf 860288693830090772) (lf 62125695688721) (lf 62125695688721)) (node (lf 15034138836) (lf 7231925411090868355114) (lf 15034138836) (lf 15034138836)) (lf 3195149)) (node (node (lf 12013756563) (lf 864783497901178908) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 120952655151152) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 942183) (lf 3293509)) (node (node (lf 85837127537679366701088780) (lf 12214403126) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 56630687948871) (lf 9002641686692668473352) (lf 56630687948871) (lf 56630687948871)) (lf 8855513644349823500462) (lf 3441021))) (node (node (node (lf 882786900221427845) (lf 1135014320695902262) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 26940786663461) (lf 860268901815189512) (lf 26940786663461) (lf 26940786663461)) (node (lf 133604958691475) (lf 7748434233061047418900) (lf 133604958691475) (lf 133604958691475)) (lf 16980549821)) (node (node (lf 3154255887) (lf 864791193677381648) (lf 3154255887) (lf 3154255887)) (node (lf 16308920467) (lf 12818186276) (lf 16308920467) (lf 16308920467)) (node (lf 8191345281055680184474) (lf 945870276460675120) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 3391773)) (node (node (lf 10537312389) (lf 10469965852) (lf 10537312389) (lf 10537312389)) (node (lf 1548475) (lf 891813887665029176) (lf 1548475) (lf 1548475)) (lf 6778560549) (lf 3342673)) (node (node (lf 8117414157133615890572) (lf 12483231802) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 44535120453641) (lf 891787497707962376) (lf 44535120453641) (lf 44535120453641)) (lf 8255332403) (lf 981891930814890000))) (node (node (node (lf 1122313) (lf 1597512) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 990866690986729480) (lf 1400875) (lf 1400875)) (node (lf 51132995510293) (lf 91262686642212) (lf 51132995510293) (lf 51132995510293)) (lf 2105567)) (node (node (lf 26939175854093) (lf 9664659472) (lf 26939175854093) (lf 26939175854093)) (node (lf 134152768077972) (lf 860285396503117862) (lf 134152768077972) (lf 134152768077972)) (node (lf 139103053766869) (lf 7674728341350577111096) (lf 139103053766869) (lf 139103053766869)) (lf 3211559)) (node (node (lf 31337759301653) (lf 116559507521576) (lf 31337759301653) (lf 31337759301653)) (node (lf 516151) (lf 891820484734795844) (lf 516151) (lf 516151)) (lf 1884328) (lf 3440993)) (node (node (lf 1237135) (lf 138551351017592) (lf 1237135) (lf 1237135)) (node (lf 43435743043599) (lf 891787497708060680) (lf 43435743043599) (lf 43435743043599)) (lf 16980549875) (lf 117660831105048)))) (node (node (node (node (lf 1597573) (lf 878304193193394216) (lf 1597573) (lf 1597573)) (node (lf 352291) (lf 131955623329876) (lf 352291) (lf 352291)) (node (lf 53331750412305) (lf 666609713080860684) (lf 53331750412305) (lf 53331750412305)) (lf 8389615707)) (node (node (lf 5033271307) (lf 113262784872526) (lf 5033271307) (lf 5033271307)) (node (lf 26941189349391) (lf 945860934504169484) (lf 26941189349391) (lf 26941189349391)) (node (lf 65426781003847) (lf 990899676335603748) (lf 65426781003847) (lf 65426781003847)) (lf 17248952545)) (node (node (lf 936836693155217544) (lf 138551351017496) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 66524279136281) (lf 105015977410608) (lf 66524279136281) (lf 66524279136281)) (lf 106390194929471084095471648) (lf 3391803)) (node (node (lf 12550627467) (lf 11677925422) (lf 12550627467) (lf 12550627467)) (node (lf 11953868501719538221060) (lf 990907379560972370) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 7584211023) (lf 3252619))) (node (node (node (lf 1409392645) (lf 107214061633582) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 105012756471820) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 131956429430928) (lf 9002902897670079692812) (lf 131956429430928) (lf 131956429430928)) (lf 14020102025498824769596)) (node (node (lf 1206980094371930122) (lf 9663873040) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11216124826914795094032) (lf 882786897200971796) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 882803388063301680) (lf 1794139) (lf 1794139)) (lf 3375377)) (node (node (lf 1220629) (lf 95667980976156) (lf 1220629) (lf 1220629)) (node (lf 7010609527555859234970) (lf 860290894866645042) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 1990887) (lf 3293511)) (node (node (lf 121508719730843) (lf 123157516910646) (lf 121508719730843) (lf 121508719730843)) (node (lf 98531217821732469624815622) (lf 7231790284410349322248) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 13577380161132323012656) (lf 3383707))) (node (node (node (lf 4764852231) (lf 981891933633462330) (lf 4764852231) (lf 4764852231)) (node (lf 26940786663433) (lf 74773166424072) (lf 26940786663433) (lf 26940786663433)) (node (lf 8929206034056162730178) (lf 7453331363877431509012) (lf 8929206034056162730178) (lf 8929206034056162730178)) (lf 1056887)) (node (node (lf 5301985295) (lf 102264245534736) (lf 5301985295) (lf 5301985295)) (node (lf 12685090995) (lf 105015977410596) (lf 12685090995) (lf 12685090995)) (node (lf 1810525) (lf 9002839868166017318962) (lf 1810525) (lf 1810525)) (lf 3408159)) (node (node (lf 954848892909928580) (lf 783718698971414568) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581245) (lf 990896933730746424) (lf 1581245) (lf 1581245)) (lf 2023655) (lf 3277139)) (node (node (lf 778267) (lf 12885885000) (lf 778267) (lf 778267)) (node (lf 12175328513094792527882) (lf 1098953083654012936) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16443662547) (lf 107212048367632))) (node (node (node (lf 40134926082057) (lf 13826023502) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783047434250) (lf 1098953083654496264) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14832804051) (lf 990883183660941348) (lf 14832804051) (lf 14832804051)) (lf 2056383)) (node (node (lf 44533509398537) (lf 11274616856) (lf 44533509398537) (lf 44533509398537)) (node (lf 31339772796967) (lf 909832139229970470) (lf 31339772796967) (lf 31339772796967)) (node (lf 139103322218653) (lf 8117504242315940200504) (lf 139103322218653) (lf 139103322218653)) (lf 3195179)) (node (node (lf 84626873552489231146975240) (lf 138549740404776) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564855) (lf 945863680263340100) (lf 1564855) (lf 1564855)) (lf 13355992209000575352874) (lf 3539297)) (node (node (lf 1318945) (lf 14630469704) (lf 1318945) (lf 1318945)) (node (lf 131405666967755) (lf 6936804508817045258248) (lf 131405666967755) (lf 131405666967755)) (lf 8121147479) (lf 13087211544)))) (node (node (node (node (lf 1597575) (lf 981891932425502760) (lf 1597575) (lf 1597575)) (node (lf 1466531) (lf 14362280022) (lf 1466531) (lf 1466531)) (node (lf 62127843385361) (lf 9002677717688710758412) (lf 62127843385361) (lf 62127843385361)) (lf 16980599003)) (node (node (lf 10403029131) (lf 1135024766928781398) (lf 10403029131) (lf 10403029131)) (node (lf 131403384971431) (lf 1098983321835044876) (lf 131403384971431) (lf 131403384971431)) (node (lf 14430134471) (lf 828753594659766310) (lf 14430134471) (lf 14430134471)) (lf 3187075)) (node (node (lf 5570256915) (lf 14227767320) (lf 5570256915) (lf 5570256915)) (node (lf 106115288719529) (lf 108858027065392) (lf 106115288719529) (lf 106115288719529)) (lf 15101304993) (lf 3277117)) (node (node (lf 1286173) (lf 102266795671606) (lf 1286173) (lf 1286173)) (node (lf 14228693186) (lf 1098999268176199772) (lf 14228693186) (lf 14228693186)) (lf 16175194343) (lf 3449251))) (node (node (node (lf 4630683653) (lf 12215148598) (lf 4630683653) (lf 4630683653)) (node (lf 100616656707719) (lf 105015306608690) (lf 100616656707719) (lf 100616656707719)) (node (lf 102158438002440724053245970) (lf 882786895388770324) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (lf 16980599005)) (node (node (lf 10537246859) (lf 6420223621556246741008) (lf 10537246859) (lf 10537246859)) (node (lf 63225878470707) (lf 945837291984273428) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 891813885987192880) (lf 121510733439179) (lf 121510733439179)) (lf 3277077)) (node (node (lf 10182728842672787832836) (lf 8043600157037493141532) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548349) (lf 945860937054306354) (lf 1548349) (lf 1548349)) (lf 1925315) (lf 3244363)) (node (node (lf 121506572181645) (lf 8855419040162426601526) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486173319) (lf 7748299118475156291592) (lf 127007486173319) (lf 127007486173319)) (lf 16175194321) (lf 107212047581200))) (node (node (node (lf 11208302727) (lf 1135014320964337722) (lf 11208302727) (lf 11208302727)) (node (lf 31338833158153) (lf 860290892048072712) (lf 31338833158153) (lf 31338833158153)) (node (lf 1744981) (lf 7674728321559367811092) (lf 1744981) (lf 1744981)) (lf 1007711)) (node (node (lf 13892722831) (lf 105562780925968) (lf 13892722831) (lf 13892722831)) (node (lf 16443220147) (lf 111063492804644) (lf 16443220147) (lf 16443220147)) (node (lf 68725718605853) (lf 7748515314347014651954) (lf 68725718605853) (lf 68725718605853)) (lf 3522847)) (node (node (lf 5838921751) (lf 8043600163634562908200) (lf 5838921751) (lf 5838921751)) (node (lf 16980123837) (lf 882808887433527356) (lf 16980123837) (lf 16980123837)) (lf 16040911015) (lf 3359063)) (node (node (lf 1319067) (lf 14631305306) (lf 1319067) (lf 1319067)) (node (lf 120410416439435) (lf 7305658325498614562824) (lf 120410416439435) (lf 120410416439435)) (lf 16846315731) (lf 107214061027352))) (node (node (node (lf 79791760605869320014209030) (lf 14631329882) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 15772016811) (lf 860278797688422412) (lf 15772016811) (lf 15772016811)) (node (lf 134705007206611) (lf 108856349163556) (lf 134705007206611) (lf 134705007206611)) (lf 1958079)) (node (node (lf 82209907429036952849072136) (lf 11677319192) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 101717107957911) (lf 1098969576328912934) (lf 101717107957911) (lf 101717107957911)) (node (lf 1135030266232471708) (lf 8117504244514963456060) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 3326257)) (node (node (lf 10330428900450345582600) (lf 864793394713935918) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1153027620231151800) (lf 1098986069003329604) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 1925291) (lf 3457387)) (node (node (lf 2214797329) (lf 16912449608) (lf 2214797329) (lf 2214797329)) (node (lf 131405532717199) (lf 7674692286165279014920) (lf 131405532717199) (lf 131405532717199)) (lf 16577880247) (lf 878301993364799516))))) (node (node (node (node (node (lf 155655) (lf 981891931620196380) (lf 155655) (lf 155655)) (node (lf 15100813469) (lf 123159127523406) (lf 15100813469) (lf 15100813469)) (node (lf 8781650092566125265038) (lf 7453376393276635529224) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 70926621122617)) (node (node (lf 79174032212100) (lf 1335416) (lf 79174032212100) (lf 79174032212100)) (node (lf 8633913991695749628042) (lf 860288693293219852) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832803989) (lf 882806686598234148) (lf 14832803989) (lf 14832803989)) (lf 8658067553)) (node (node (lf 114908697043081) (lf 12482723864) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653869361651925158) (lf 882798991828877354) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 9002956971651933814852) (lf 778319) (lf 778319)) (lf 3309875)) (node (node (lf 6107389979) (lf 1008911881324986414) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 1098987173548294214) (lf 581699) (lf 581699)) (lf 15772246187) (lf 3482023))) (node (node (node (lf 1597587) (lf 878301994572759086) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 132506252353743) (lf 990868890009862156) (lf 132506252353743) (lf 132506252353743)) (lf 16846250171)) (node (node (lf 11476885643) (lf 123158389522528) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 105013292957716) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 7305739406784581795878) (lf 135804116164807) (lf 135804116164807)) (lf 3293449)) (node (node (lf 14161191059) (lf 16912449560) (lf 14161191059) (lf 14161191059)) (node (lf 67624059232307) (lf 115461539381296) (lf 67624059232307) (lf 67624059232307)) (lf 942181) (lf 3195205)) (node (node (lf 51129237020685) (lf 1080969475899916342) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630279) (lf 7231754255613330292744) (lf 1630279) (lf 1630279)) (lf 16040911055) (lf 3375485))) (node (node (node (lf 10000375941) (lf 1008913531129298998) (lf 10000375941) (lf 10000375941)) (node (lf 8486322021408760414342) (lf 134153237332063) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 118211795902611) (lf 936830091722620948) (lf 118211795902611) (lf 118211795902611)) (lf 17249050845)) (node (node (lf 1171471) (lf 6862972500923845558288) (lf 1171471) (lf 1171471)) (node (lf 16308953267) (lf 105014500835364) (lf 16308953267) (lf 16308953267)) (node (lf 138003407855819) (lf 945863679390810160) (lf 138003407855819) (lf 138003407855819)) (lf 3490073)) (node (node (lf 10537312403) (lf 119857237147676) (lf 10537312403) (lf 10537312403)) (node (lf 173731159187484) (lf 882810542673657912) (lf 173731159187484) (lf 173731159187484)) (lf 1089999768120737954) (lf 3211601)) (node (node (lf 8117414157133615939732) (lf 12482838586) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1035945575395639430) (lf 74770012209160) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 8255348851) (lf 10939924496))) (node (node (node (lf 13355901063) (lf 13087801464) (lf 13355901063) (lf 13355901063)) (node (lf 11342766217) (lf 936853734980976648) (lf 11342766217) (lf 11342766217)) (node (lf 46734814781461) (lf 8117513229723985657876) (lf 46734814781461) (lf 46734814781461)) (lf 2105595)) (node (node (lf 13892968591) (lf 116557896908816) (lf 13892968591) (lf 13892968591)) (node (lf 16443220117) (lf 134148203995172) (lf 16443220117) (lf 16443220117)) (node (lf 123709890978005) (lf 9002947954557074407474) (lf 123709890978005) (lf 123709890978005)) (lf 3309861)) (node (node (lf 14429905047) (lf 11274879016) (lf 14429905047) (lf 14429905047)) (node (lf 16980091037) (lf 990896933999181884) (lf 16980091037) (lf 16980091037)) (lf 1966310) (lf 3318163)) (node (node (lf 1269903) (lf 116561118429268) (lf 1269903) (lf 1269903)) (node (lf 1695823) (lf 828737101985349640) (lf 1695823) (lf 1695823)) (lf 68727597867093) (lf 1597464)))) (node (node (node (node (lf 1138821) (lf 1135014318951071772) (lf 1138821) (lf 1138821)) (node (lf 1008911880453062800) (lf 117661971955796) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62127843434569) (lf 8117504215927661133832) (lf 62127843434569) (lf 62127843434569)) (lf 1693423836756623416)) (node (node (lf 1138699) (lf 981897981551394894) (lf 1138699) (lf 1138699)) (node (lf 1548429) (lf 891817738975625228) (lf 1548429) (lf 1548429)) (node (lf 134705007206597) (lf 891820483057057828) (lf 134705007206597) (lf 134705007206597)) (lf 17249050865)) (node (node (lf 936828446616682632) (lf 123158187999256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1515577) (lf 1098971775352168490) (lf 1515577) (lf 1515577)) (node (lf 1827023) (lf 8117513262709334491216) (lf 1827023) (lf 1827023)) (lf 3506487)) (node (node (lf 14698127515) (lf 116559910174766) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 990906280049344592) (lf 1630403) (lf 1630403)) (lf 2072817) (lf 3277173))) (node (node (node (lf 1409359877) (lf 981891932828155950) (lf 1409359877) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 138554572243056) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131956429430990) (lf 7674692288364302270476) (lf 131956429430990) (lf 131956429430990)) (lf 68727329235005)) (node (node (lf 15944059559947) (lf 138551552344184) (lf 15944059559947) (lf 15944059559947)) (node (lf 62125695639569) (lf 846758098034458644) (lf 62125695639569) (lf 62125695639569)) (node (lf 1753300) (lf 9002812842170206535722) (lf 1753300) (lf 1753300)) (lf 3244301)) (node (node (lf 14161240211) (lf 92369446043676) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 134153237332016) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 942187) (lf 3342661)) (node (node (lf 85837127663781805736280084) (lf 981884780365283382) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 56630687883271) (lf 666607514057605128) (lf 56630687883271) (lf 56630687883271)) (lf 1974385) (lf 3506557))) (node (node (node (lf 1105927) (lf 13087752250) (lf 1105927) (lf 1105927)) (node (lf 31338833174565) (lf 105012487553032) (lf 31338833174565) (lf 31338833174565)) (node (lf 133605361377491) (lf 8117369114535909539860) (lf 133605361377491) (lf 133605361377491)) (lf 139104664395965)) (node (node (lf 5301739535) (lf 100065222246416) (lf 5301739535) (lf 5301739535)) (node (lf 133602945163411) (lf 6375735332) (lf 133602945163411) (lf 133602945163411)) (node (lf 9224371956933029675162) (lf 990906273405468720) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3490077)) (node (node (lf 117108525670533) (lf 138548935098396) (lf 117108525670533) (lf 117108525670533)) (node (lf 16980091067) (lf 909832140437930040) (lf 16980091067) (lf 16980091067)) (lf 1892455) (lf 3162451)) (node (node (lf 778273) (lf 1572936) (lf 778273) (lf 778273)) (node (lf 44535120437257) (lf 909801896485879816) (lf 44535120437257) (lf 44535120437257)) (lf 7718199347) (lf 1008895936393117712))) (node (node (node (lf 22541666230281) (lf 119859854393416) (lf 22541666230281) (lf 22541666230281)) (node (lf 32438747488267) (lf 990896930509520904) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327672045589) (lf 828753594659684388) (lf 64327672045589) (lf 64327672045589)) (lf 2105535)) (node (node (lf 26939175837705) (lf 138548129792016) (lf 26939175837705) (lf 26939175837705)) (node (lf 134153036513428) (lf 860288695038050342) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733455517) (lf 8117450199120411656248) (lf 121510733455517) (lf 121510733455517)) (lf 3227943)) (node (node (lf 18143619751945) (lf 123156577386536) (lf 18143619751945) (lf 18143619751945)) (node (lf 516143) (lf 909834889686761540) (lf 516143) (lf 516143)) (lf 1966248) (lf 3473761)) (node (node (lf 1564823) (lf 13825065032) (lf 1564823) (lf 1564823)) (node (lf 100949364644900102929465358) (lf 936823494652854280) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16443662549) (lf 119859854393368)))) (node (node (node (node (lf 1138823) (lf 13087604776) (lf 1138823) (lf 1138823)) (node (lf 417827) (lf 14228062292) (lf 417827) (lf 417827)) (node (lf 62127843434513) (lf 7231790286609372577804) (lf 62127843434513) (lf 62127843434513)) (lf 8389615675)) (node (node (lf 5033287691) (lf 1135020368882270286) (lf 5033287691) (lf 5033287691)) (node (lf 26941189316623) (lf 945832893937762316) (lf 26941189316623) (lf 26941189316623)) (node (lf 47834326425623) (lf 936857579513495588) (lf 47834326425623) (lf 47834326425623)) (lf 17248952513)) (node (node (lf 1204243) (lf 589848) (lf 1204243) (lf 1204243)) (node (lf 66524279021593) (lf 107764957872176) (lf 66524279021593) (lf 66524279021593)) (lf 12987084341976450596896) (lf 3440955)) (node (node (lf 14698111115) (lf 138550143057966) (lf 14698111115) (lf 14698111115)) (node (lf 11953940559313576148996) (lf 990907373118521426) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 7584210991) (lf 3375481))) (node (node (node (lf 2483134469) (lf 878304194132918326) (lf 2483134469) (lf 2483134469)) (node (lf 100617059377319) (lf 105013293342740) (lf 100617059377319) (lf 100617059377319)) (node (lf 1728595) (lf 8117504218126684389388) (lf 1728595) (lf 1728595)) (lf 16980599029)) (node (node (lf 1206980094170578948) (lf 981863889643962384) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369155862660448272) (lf 891817739512496148) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 51133398278219) (lf 936846584397054000) (lf 51133398278219) (lf 51133398278219)) (lf 3457297)) (node (node (lf 15944596496403) (lf 7822203199355556839452) (lf 15944596496403) (lf 15944596496403)) (node (lf 9224227824150620029082) (lf 882810542271004722) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 1892547) (lf 3375433)) (node (node (lf 121506840682645) (lf 131953610063926) (lf 121506840682645) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 7305577260705321746440) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 13577380161132323012656) (lf 3408255))) (node (node (node (lf 4765048839) (lf 1008913531397734458) (lf 4765048839) (lf 4765048839)) (node (lf 31338833174537) (lf 860285394489851912) (lf 31338833174537) (lf 31338833174537)) (node (lf 8929188018558074372242) (lf 7674692292762348781588) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 1056879)) (node (node (lf 9731956875) (lf 12886081552) (lf 9731956875) (lf 9731956875)) (node (lf 12416606357) (lf 107764957872164) (lf 12416606357) (lf 12416606357)) (node (lf 68725987057755) (lf 7231970451485188653106) (lf 68725987057755) (lf 68725987057755)) (lf 3440927)) (node (node (lf 1237015) (lf 95668786282536) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 1098983324787834936) (lf 12953559197) (lf 12953559197)) (lf 1892551) (lf 3293523)) (node (node (lf 188431) (lf 13825998926) (lf 188431) (lf 188431)) (node (lf 12175328519691862294538) (lf 747672308155727880) (lf 12175328519691862294538) (lf 12175328519691862294538)) (lf 16443662515) (lf 1135014318145765392))) (node (node (node (lf 79790579942186610048679940) (lf 14228414548) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380117200906) (lf 860268902083624972) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 14295916741) (lf 97859890708516) (lf 14295916741) (lf 14295916741)) (lf 2023663)) (node (node (lf 82208726765350394861289480) (lf 954855485616750616) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 93696104730989123407855638) (lf 945860936248999974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 139103053717661) (lf 7305793462074738245692) (lf 139103053717661) (lf 139103053717661)) (lf 3244331)) (node (node (lf 10330320810210796666888) (lf 6863008546213539004462) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1564847) (lf 990899682979577924) (lf 1564847) (lf 1564847)) (lf 1958123) (lf 3162467)) (node (node (lf 2214830105) (lf 15033172040) (lf 2214830105) (lf 2214830105)) (node (lf 131405666967751) (lf 7674674271766769500168) (lf 131405666967751) (lf 131405666967751)) (lf 8121147447) (lf 138551552344088)))) (node (node (node (node (lf 1204363) (lf 1008913530189774888) (lf 1204363) (lf 1204363)) (node (lf 1315073083908046852) (lf 138552827412566) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 62128917192721) (lf 76969035464716) (lf 62128917192721) (lf 62128917192721)) (lf 16980598971)) (node (node (lf 11476770955) (lf 1008926176385433690) (lf 11476770955) (lf 11476770955)) (node (lf 855780147877691534) (lf 1098955282677751820) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650899) (lf 882796790993518630) (lf 16577650899) (lf 16577650899)) (lf 3285391)) (node (node (lf 5570453523) (lf 14630469656) (lf 5570453523) (lf 5570453523)) (node (lf 12953526441) (lf 111063492804656) (lf 12953526441) (lf 12953526441)) (lf 15101206689) (lf 3326269)) (node (node (lf 15944730714125) (lf 105565330669622) (lf 15944730714125) (lf 15944730714125)) (node (lf 116561454579844) (lf 1098999263142862940) (lf 116561454579844) (lf 116561454579844)) (lf 16175194319) (lf 3506553))) (node (node (node (lf 4630814725) (lf 13087719478) (lf 4630814725) (lf 4630814725)) (node (lf 127005875314855) (lf 105015709261880) (lf 127005875314855) (lf 127005875314855)) (node (lf 102158438020455122562727954) (lf 936830091722522644) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (lf 16980598973)) (node (node (lf 9731940485) (lf 864783497095872528) (lf 9731940485) (lf 9731940485)) (node (lf 11289668611578869858322) (lf 990896931314827284) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 138003542139091) (lf 936849882931986480) (lf 138003542139091) (lf 138003542139091)) (lf 3293461)) (node (node (lf 10182981046451145187346) (lf 12886179868) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 68723570860061) (lf 990896933328093234) (lf 68723570860061) (lf 68723570860061)) (lf 1925283) (lf 3359055)) (node (node (lf 121508719730837) (lf 9298167919530025418806) (lf 121508719730837) (lf 121508719730837)) (node (lf 127008023044231) (lf 8117233999950018412552) (lf 127008023044231) (lf 127008023044231)) (lf 2105585) (lf 878287698908119056))) (node (node (node (lf 13355786375) (lf 1573027) (lf 13355786375) (lf 13355786375)) (node (lf 31339370061833) (lf 882810539452432392) (lf 31339370061833) (lf 31339370061833)) (node (lf 51132995625029) (lf 7748515297854340235284) (lf 51132995625029) (lf 51132995625029)) (lf 974959)) (node (node (lf 11745222795) (lf 9664266256) (lf 11745222795) (lf 11745222795)) (node (lf 16443138197) (lf 114362027737124) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057749) (lf 9002893911361545863218) (lf 68725987057749) (lf 68725987057749)) (lf 3178789)) (node (node (lf 12282159251) (lf 864793394311282728) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472861) (lf 891817742196850748) (lf 139101174472861) (lf 139101174472861)) (lf 16577781959) (lf 3424599)) (node (node (lf 1319063) (lf 15033958496) (lf 1319063) (lf 1319063)) (node (lf 1053962173398212802) (lf 7674593206973476683784) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 16846315699) (lf 107214597963800))) (node (node (node (lf 79791760605869320014209028) (lf 15033720928) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 12550758539) (lf 860280996711710732) (lf 12550758539) (lf 12550758539)) (node (lf 121510330785941) (lf 114354578391076) (lf 121510330785941) (lf 121510330785941)) (lf 9445859000902036996286)) (node (node (lf 79724190736521) (lf 105565330522136) (lf 79724190736521) (lf 79724190736521)) (node (lf 135802102669491) (lf 105014769352746) (lf 135802102669491) (lf 135802102669491)) (node (lf 1826911) (lf 7748569367438147846212) (lf 1826911) (lf 1826911)) (lf 3162419)) (node (node (lf 1269787) (lf 102266258800686) (lf 1269787) (lf 1269787)) (node (lf 9445602264933595545760) (lf 936857586962661446) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16040943819) (lf 3285391)) (node (node (lf 6509830169) (lf 116556286296136) (lf 6509830169) (lf 6509830169)) (node (lf 131405532684431) (lf 8117414143935113560072) (lf 131405532684431) (lf 131405532684431)) (lf 16577781975) (lf 878304192388087836))))))
set_option maxRecDepth 524288 in
private def p22553 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1eac38a47778f6a1dda350c7b50d411d763da875c8e7f1ed439f47138f6a1c4a385c7b50e151df63bf878e8e3b1dfc38e47498f2a1d2239ec7950e791bee3ca86fa8d5f1e5435747478f4a1d1a36ec7a30db91a6e3d1869a8e9f1e8c3a746658f7619923bdc7b70cc91de63dc86648eef1ecc33245758efa15d2298c7790a611b763bb85308db71dec29841db8db6076a36cc6d903b51b5e36e81da8da71b5c0ed46a18da6076a005c6a100151a6e34d800a865f0dac197432986d60ca2195c36b06550cb61b5832c8933141424c449b8a0a126a1f8c50707e10f4e1c483d287af0e241eb443f871610fa6e0c5010a250e8e1c683a2811b142c0464db186e236c21c1c20d070536ce10c8db2874b0e341d24c9b86e6326a6dac3931b69360e1008d829b3715cc6cd4d75872235d26b4c3911ad1353e1c28d4e9adf0e446b743b5870e0ed26b3c50b1acd34de1bb8d369a4f13c46934d1d80960e7a150c37705410a9e1bb82a68813143c20444cb8a16132a1cec38d07390f861c883e087bf0e441ef44038a1e100a200c50f0801101e2878406860f0dd4183430b86ea0c2a186c375061911561c9845486770dcc19d433586e60cd2123c219048d090e10c824284930864124445b8726116a1e3c38f078d12a628684a8860b0dd4182430986ea0c22169c21d05a50a1e10d8286878b0e3c1e243c1871e0f021e1c38f07850f8e1c883e287cb0e441f24459872611621bec37106f90dfe1b8837e86f70dc41bd44d38a16134a267c50b099d133628584cc89a3142c26849a987223472290c5090a4115162a289a89b0f08146c34d5186ea35426dfc0490741019610c80649afb04641608d7d028536f603082449b7705e4689c76d0d8b1e7436246d58daa076a378c79d0de11c363ce870c8f2317a41cc872d0f21258e08c89629a0b08141c04c958b12151a649c21d0c3e186416940e381c6037c0144399870a0e62620c61d09e2194a61ec37701b634da5ffc4691a091b4639186d092b331046498c3d08c6325228bc5010a2d0e8e02283a28b3b15642b6459b8b3a166c2a348ff8eda1e6e3ce879a91e723fc479831512b123fe18b831311fd2e9606081ca97432e945ff81a903562e825ffcbbf034a2eaa5d9c5590ad12e965d98ba5034e2ffa684cc6b1a12119c6894963870a00f40a08d950731244e4b1891299a7062c05e81c298973324625846719a536e641187f500de1f526dbc94d09c228a24d4c537003a091a19bc373066d258e4b18311135136d60938458810b005400e80849b67017412345618ac2157433f42c1842e0b024c4c2ad1311115e1c9812708ad326e30f83369883326c620845f1885326e2368467193536c6349837e9b5f0e4c22b46a78ece1a9a6d6c043011136ae1c78557078936a610c855904850ce61b983389b4f0dcc30f83389b4b080c0608110854b0ddc1524da386e208141bd4da18542367e2d485a50a8d0e561c2839487071a641c14d9d8d0a18c26cdc215013209da396c7670e59366608d803b08d235246a181408d7f1d9c35f4d97870a069c6a78d571b2b1cbc360c7210d81364e29985350c5534962b18d24880b142421480dd080936461b88699041a0dfa6c7c41f0d1a165c6c6c76f0f0e1e142db4d8b8d3208341c04d8981b604426c3c35f1b0b1a4c1c04d838a021a3420f85149b0308241c04d7f81e223a26bec1150d751bfe04c8274822b1e8c37f410f822a07840874d7b81ba0432638c25b04aa31c264fcc7b04a2327a17bc36d05ed35e635187269aef00cc1cb42cf8052057c16783089aeb02841f046cd8f561b3230dc61b0c32151a6b9c20901b6044a6b8cc7f194209445f74245843209126b7c0a107c5349610c8d249adb0dc41c14d6b8b2e0aac2db4d318a1e039c6984d6981420f926b3c6210892133a6b2c0db021d1dc63b987709ac708240894d61808e04840144d5f86e6189c2cd867e9abb142c1b986290cfd356e10683829ab3036c0e6c2090215072e0e581dd0399355e238811902850ed62a880570769355612882231aa701e437086a38f4a1a8a112c2110449354630181670611353e2a4803d08e20e6a6a6c5bf0b7619fa6a5c4690236050a6a4c54b0449351e0fd81db0a261b4c3da87689a8b050c6a1c6e50d7b1dfc35e4d4182b617d469fc17b1a7b183c69dc6c70ee61e7a69cc1e103be0a9433b830a9a6f16841524d3586da05642fb82f90c1e34ce38587b50f2d023630e84ce81170234006808a86030e4469940658ab209941808065048d34ce2c380ab07c5048e2a385ad0ba619fa090c123024207ca698c5ab08091d561bb85ab05490a8e1bb82a28e77143c2d584088e6b143c20247318ece1cd2382c7a30e751a7634e87308de71e8c379469f8d3e1d52380c69f0e090e7e1c6848b073d1bb637687a50e010a7e1bb829e8deb1bb43d286f49a5f0e341d146eb8f461baa1d0c38d074134b638186f78f2a1bda695c76f0d6f1e1c35b4d2982c20594014415f82c6057c014438186e20e02693c61d031e133a692c069048d348e38987b50f4d348604080830051347e0ef81e5039134760c5818f07c919b6336866b071e0e442044d1b83c2079c0e442238422088a68cc9f7083e237a68bc419081e281a1d2c0490749345668a8d17005a00c460a4d179a2a2ebc01b8ba09a2b00bc01a803b1745) (ReplayFast.packedGroup 6 0x10b42904e678bea056c24d4da18d0e36820bec1ff00e2106c0be4e4181ae03640144dfd8302185c1954d59841a39024e4c601061926fe1ad83809257080420d8516853b082406d829d1cf60a8a24cc15b0bea126214ec2091ab2397c06d826d1cfa089c14e80c105120d2c6c5838106f61a0418c8a29125625244e489b512420cfc6fe8e730e1a1c5a495c9bf12551b3e38a877a853b399c0fd819d053a356413680ad1cbe0d2c73586cf124d39be15c85e505dd1b3e36789069ccf0a746ac80c111e139361048e6e9ae715341cc429d853a399c6ac826d015a03041a5894d1c9a07fc4e686cf83020cfc36747b1867e1ec2367c6cf1bf90a761048e6f1cee399c34381ff0412036c73e822704da0c3c18c8d731d06082406d8e7d053a377a742c3551c3935ce0ff81591ce61c3c3b886c70a2e05ec205806d1ae53a0e741899d067e24ea740c76d0ede1e6c3c28e810c1d3a0e49d868709c637043b487131bfa2672740c65f0b6139de0608d589ccf399c73b4e7f9ce61c4638887749ccf08243408e669cef082406d8e7d044e39dc18c8e6e9cfb0a9473dc66b1ccd39e616483369cef39d406d820906aa0e0433582a51cf2349472d8e111cbe28c473b8a0d082628ba73cce5f081628c473bc1ff0a2e1db43868e731375358604f821b1ac126fe3d289be9ceb082418f8e6e9cc30c547304e73862a0564738c5f705f139be1aa837a9cd3059c2544e6182b2398a6accd591cd21a5c06d82091cc2397c097c27d0b2104ae097812b03e539b622184b09cd7249c27188f09cd30824733c3550701399600780170111398e3458df583fe37d2730c2a3053e19ac2d48d6d063e0c646d94e5f86b2361272ec4eb0a41189e31186270a8d38660388e18854f08dc1534e5b8b56039c20346cf8d9e06c272cc0cf03f210547028e579a5603ea6f8c2011be203f26cbc50102b6365c28b4e478b56391a72ac29f03da0c32729c07102f516d615685b49ca31b3c0d74e4f94523936271894c9c97010c0434da19b82368431846658e2219926eec6871bb939261c983910999391e07382a49c8b075c07e4df99bf21d02721c19303e5390634c85209c7f199c33584d11c7b079c39a4e3b863a35b4334866b1c051b3e36787188f63060430b87b1036138e636286d29c6f1b443184e35855e01bc6cc4e3384f60a8a718c36b0e261a84195815705720c22717c1e709a1380e11b82a503da0c2a1a5c34b1c0538b613c8dcb81ce372a715c2071bf538561b98e149c53010c6ad80289c4f36846e04e2583ce044a711c0c70d413886240808c9be737cc1cc4dd98d223762701ce0304f20e040ee81e11bfd387e3ae87690a2d387634b8d809c3704d40bc432d83020cb20c5c189031600a2196c33f065938660ac817a9b0b08246c24d13831e07220bec5171a2605f270bc5fb0cfd385631183370bb7176c33f4e13840a384634b83809c1f19ac1524e01831a3802706c05f010d382e2c282869c131a6c6aac6df04491ce606685971aa90f4639c83d09c0f07e47028dc3867e370a702c4e30d0e1452701c2790cce19ac19c81e71bbd363e1568d8e9c0309e46ffcddf0ce60ce26fec181065b185c1964dfb8d2a14826fcc75f093516e603880fc83a7031c0e985b89bef08040388df58a2e344c0bd4df38dd21cba6f8cd2b0a2d37be04180bf021d37b60af830a9bd703541f84de98c52134a6f3c22705f1379605f80bb0051370e30b84e30d0e370a6f1c0470189378606c81129bbf09e415147b18c661b4636887b09bbb370c28a4ddb8ab209126ecc20709ea14826ebc59f01ba37242034dd5831e13421f7c59507dd374e2b183c6821b079c0864dcf9b9e16d232bc13b035d16e6196826d054516ce2dc86570b65373606d8dcc9b9f373c28b4dd187520f426e7c7710f11351e6a380fc9b9b16841514dcb8b560a8a6e4c5570ad935266a480fc9b8f1a7c3954dc59b82370e3198da18efe1daa6cccd2b01f90e0e1b883829b2f1a843b44d77840a35b26adc05900b607ca6abc1db0ef1355607d8d498b6a351e35c878a9a73167c20347918a921e4269ac0cf01f9327e63d8549190531c6343891389c63702479c46518891eee2d082a08f731c6c3ba47b784da0cb2167c375059d1ed62808d468f670ddc6d047ab806235523d4cc71193d144e34585128f4b0c5469a47a391e6244a3cec2111b311e561c28d768f1f00f46cb46ff8ae61bfa3c3c1e31a711dce34a8d5a8ecf00ec6a447658a960892391c03d1aad0afe10b82be843f084410f4273842a09ca13bc21504ed09d610a827487b30e241ec45158a0214521d8c38707610be61b682f8846b084c11a4231842608c2119c213046508be109822e87ab0e241ea422184220882138c21504e10b0e10b82c2872f0e141cb439b870a0e6a21ec38b08790ece1c383b2876f0e1c1db4439871610e2220c38b088110ee1c5843a8977140c25d43ef8a0e0fba36bc7230dad1c6e391871a8e231c8c38846c98e461b2235cc7230d71076e3b981da8eb71dcc3ad46cf8ee61b3a3a2c7730e891c863b987648d8f1dcc363471f8e421c7a37ec7210df91ba639086e88d531c8435447098e421c22005c76700151d2e3b3874a8d671d9c35947578ece1d5a2bac7870ae91e163c387848e871e1c3a1475f8f3a1d7a39cc79d0e711dfe3d587a88e2b)) (q (ReplayFast.packedGroup 6 0x152446c871f08ba11ac2328ae314de2cac5c28b95007e0f2c46982230dce1a9c0aa807905d603bc0dd8a988e3f152476b80331db20e64767872f01d21ba438f8edd04462b340778a7a9dbb03140ce81bb04462b545718edb8c5e0d1a76cc0330a920f2c7658ada9daf15245278ed3807e3b2e111839f873e1b9a46cc37506ee15641248019009e00346d4824b04ca099c5758ecb11b23b460de848702a93b3e0198ece91b3152446c8adb159a293c53d8033079603bc767c3991af201e246cc1f103c6042c2a48371007e088c37386a70e5a0e647678ecd00e2121c46c4ecf94c60f2453385190b8210d2765c5490bca11742328ecb02aa06fc768803f04461b9c3538ed31d9e29a276ac2910afa0a1a769c2eb11a62a545938b8101de0f2c03c4ecd9d9a01ea768cae11d9f234c1754ecd80ee0f2c58d80ef151d3b2e22e89149d430dd41bb8da904ca2d1c1ba83771b5209941338a5915a600fc1258aeb16960f2c2a68ea09d9317042b34ea994ee3aa45474ec78e1a1b4a762c0e91c953b0e25484b09d8314cc2c847438e861d8275fc8d305d606fc0aa4ebd86c6164275dc11f0d353ae601f8ea09d6f0dcc1ba8eb5824a0b4a759cd3b02f13ac62bd8d6e9d5f192c2f9496388e2258a756c05300f53aae6f982229d53014c0b9807a9d4f027c1434ea5812602ca750c2230dce1cb41cb4e9386e60ddc57dc58701560a1a57cc0d306ea0ddc2ac8249001a0e82579c2ad130526e657989b895ef14cc1f14af585d2193c2f94af3862a278a578c50701aa076a577c00b0dcd2bb6241852095d70dd41bb8ae98ac601a41244ac78af635a2551c0871473005c06249ed807e15344f3c39b0e5e1ba411249c5890e12ca4e1c095068524560de8154921712f46b44869893a219602f83c6891f1714161439f8e5a0e6a1a1c6e70d6602da14ac37506ee0dc44bc831511f5034e1a18ac7026a034c2a6854b15e62bec14a839f091e21940f181e91b7e0712432c37109122502247c1e303d20dc457a848f12820d840e1439f958e034c2a58afb0a9a2bcc1a1839f15f2123c1ce439f834e06a4485429588ba2b1c069854d1d25034e56383430076089437386e50e3a0e7c57d829501a62454432834706c62bc2432c64d15e206a43258af881a71afc5518ac70076084451c837306d20dd41bb83710282050c0fb8869138626144d18865030205644f380d31ce521a635f8ac700762a8c0a1814103ee084451c837306d20dd41bb83710be227b443489c51356262c739818102b2034e38781db01a603440054295873e2bec56383430076089437386bf154618b448a8143052a2ba45758af10352121457c4aeb85ba2bb42e7847915ed2ba61b9837506e2270c4d1833f057a2bc416e8aec922b0d0c1cf891515f529f62ea85f2922b11742f985d515ee119c7494295873e2bec563834300760894373872d0d7e1b7c08a8aa306e205040a18915052a29f40d28af105c60b745778aed05820c5424289e6852b135424280ad03ee28e41b9836906ea0ddc1b889c3130a268c19f818102b22bc40d882890d962ba457582950d412bd624783a4922b0d0c563803b15f2069c53e839b1d41242e578828f14f90e7e1cf8ac7068600ec11286e50efa1b9c35f8915121617aa1cfc5cb073e2bb2485c34315460dd41b8890b13412a8e08d811915ee234c576491588ba11c4749490b958e00ec2f481410d061e92469c37306ea22fe09885e105a519962bd8590873f0dcc1ba85c50b920b4c0988af686872a8c752834305b62bb41738afb0b962b1c2a582e1044a1b943be86650bd211741478361117e010c0aa812715ee11941cf48bf95d62bbc13588be8ccb3a941a182e715f6234c2f382e115de0dd41b883630cca26aa469c2e715f60b845778ac70a960894373872d11a6122c1cd8af291a70dd41b8890a86872b1c1b9837515e20d0c57682d705be04945778afb05a6152c2e288d31d4a0894372877d122a2bd42f44ea5958e00ac01f83a115e5234e1b98375024a0b4c2f08af705be234c57d4af58c5e2be41ba83710bce121c485c9a3062a242a48ac37306ea049416985e115ee171456382df15f6152c2f588d388ca34745794665862a24521a1caf106860ae4563837306ee0dc4469828d0afa29f45758287006e023c00b866515ea1b9c3598ea505d602dc0d5833f15f2192c4f24ea5808609a40444af5958e089410f854b04b22bec1728aee94a3087c35780b291a72bc457483250ccb0dcc1b889c086872bac5638a5100622bc451c837303e20da40f1837506ee0dc412d821f0dc61bec1a18a7d021603bc46988cd11920adc1938597116623742fb8e730d1219921a1cac714a200c412d821f0dca1c7436f86f315e207c40f18047051a2ba419283411b360d0c0ce8af50c5a02842bd8d6f0b220314751c42b02253a866df8af2917f29f40f881e306e2294408580ef04be22fa74fc093016d3a7628c84fc8d5f1abc3714d43807605046a182229d37127422b4e99893a3a5e2ab83c69d2b173c08f843c873f0e7c5794e93873a2bca748c2250bd23a3e3be86e49d1b01141d04e8b8baa36d2744cd2b125516d62cb85b49a7310ac69c4e8786d6185c3bb4e8384360864150445388a612a22edc5df0bb539f630b86329cf714642184e338052038c7194e778076087a735c6950416) (q (ReplayFast.packedGroup 6 0x2cbc16c8b1285b701ec126803f11a608945938a3b012d05c60e088d300f629045458b73156600ec16d876302e2025c1118369849a2c5a04bc5c908d2046c1c5807b04260da436f86e70dca1d3c35f877d087a10fc6a581410bd217ac2fa815b0c2a13740c181f70d06183c6a0879f00a21c840ed869b012e12ea0b8c5c908d200ec08d807b06e60dd41b8824f04461b7c37386e50e9e1afc3be843f1a9605042f485eb09ba05c418a86070f62266a3b1c0e9007601ec5bd82d9168e093c11186e30df62c5c575876285b70b6c3b1c8fb16090b6e03d8b17049a00ec4698b7304461b943be86e70d7e1b7c3a786f30236084c33e81f105261bfc5b782db08d217243ce8d4b0bd217ac21e843f033a060c31685f502b612d430a84dd09762ddc3b184f90ebe35d428c849b14af0e9c20342db8142234c33a837303d20dd45bd85d705a62b1c00884cf018a192c27785f2838301ec16f8eb70a760b5c16d81c115162d1c023824f04421b7c37186f30df62ccc582807b14ae03a458b8aeb85260ac252bcb1716662c1403d82130cde0a4c37f82b316de16bc56380a10b22310406241c185ae01ec01f81c10f261ba41118915849a093c58941c185b60b5c75b853b0b8a14d409282df11a607bc0f8867903822a5454e8a8908ca17ac317862d1532121c57580430b22055425785c11b4a383425441c185b60b5c75b853b0b8a14d409282df11a60ae410e804715ea245452b8b33038217ac5868b030c5e3b445854b0d807e14d403d8b0d168a093c11186e30df6159c2d782b316292c362e285eb008e00fc2a0853500f6084c3b2862f0dbe1bcc5868293052a1bfc5aa8b4f0ada06f40508d2101890a5603d829305292c360238ed11655070601f807b03822c3412782230dc61bec2b385af165e0ace14982b296670dcc1bb8ea694af234c16f8125122a00fc03d8a5715f3093c7654915808e117457c845d008e245257ac04705ae049416f88d315ea1174599891588ca11ac48a8b9496672bd422e804715f32e6422f891517392bd601f8af51d95295e16b8eb70b8a0ae40e08a570bd12bd603d824f04a22962575c07b044e29be135856c94af0b5c46982b9038227562328b5293672c144cfc293162d23ee1b983770afa3a9a3cac4b707ad1aae29a824880671aac019802d15151aae52f803914910f56355870507a91c7e15688fa8dc3122469743418236352c2f584dd087d07065ab82df166504f61b983771da9034e1e583cf16fd01ee069837506ee2be46d482671d4204f403d803f0066293a03dc37506ee36a41338aeb06e201ec56d8a4f0796273a03dc54d06ea0ddc6d4824b04ce2bac11186e70e5a01ec58d8a5307961e5203dc54d06ea0ddc6d4824b04461b8c37d86e70e5a1a9c1ba83770ab209240278da904962bac0e0834100f60f2c1e78ec916fd0d06373872d068107060e0834186ea0ddc6d4826715d6298c2ac839707923b2453341c186ea0ddc2ac8da90496070403885670b5e0ada0e0c37506e2267c18a89d4827b070409e837506ee15641248019002e00346d4824b04ce0dcc56b8a5f16f600c416f8b37043e1b9438e848d02aa06741738b5b06820d1c192862d160a17cc29d8286838304f4750837506ee1564124804f1b52092c1338aeb03822dac56b8a5f156600c40b9871f00f61a8e35186e1043d1c7e1e68ec916e11a9608d871e83830dd41bb8da904ce078c13285590492006400b804f001a092c57581e90d4a153401f81c1149a2adc55383cb04461b9c353872d00f20e6407480f501de117455c8ea9018a12cc1b08519038d070601f854d04461b9c396839b08ba11b4233871f038205cc52b8a6e8e3f0dcc1ba88d305a6175c5cc41c1807e153411186e70d4e11b438f846708ba295c76689b303820ba252bca6905d20bb4327c64f14f926ce766807701d2031238fcb8514de0f2c75646a586ea0ddc6d4826704ca092c5758adb149e2a8457283cb006605cc75686a50d7a12b40a0845d08da119c5718ae111a6175457a44ad8232046c56888d315c104f6750837506ee15641248017009e00346d4824b04ca099c57584ad027a152438f8adb149e2a841e5803302e611c47568d7907311c7e2a485e5007e088c373872d0e3e26cc0b98ab707960e642328abb11a60bb238fc549007e088c37386a70d7e1c7c0748077149a11c40a081190236295c4698a688e3f152401f82230dce1a9c35f871f136729342388ed68e3f01ec76683cb018a2adc0ce8471028904f656b8a5f162e2acc2a5803102e6088c37386bf0d4e01dc07480ef151603140ce879d027a2dcc08c88d3166d12b62f28ea106ea0ddc2ac82490032005c027800d1b52092c132826715d607bc33c871f16d62b5c52f8b170a9600c411186e70d4e26cc76c8079079a2dc42438519095a3afc2544ed981d203bc54581bd018926ce2a58a5f0062088c372871d0efa1b9c3538019002e013c0068b771db226cc03b80e9018a067476d49b396ee152c4d98edd1db706ec76d8b5a9dbb055422e837506e2055423d8b730b9217a418a893893672ddc33a81e906ea06740aa845d08f62dcc26785c90bd217ac18a84dd13653b662a58a5f0062088c37386b3162e2a2c07780b311b3024c04a8b051d262dba38fc5e506ea0ddc2ac82490032005c027800d1b52092c132826715d6) (ReplayFast.packedGroup 6 0x123e233846d16ca242c5b3434580f6088c1268b14857b0d1c04b81e303d2123c5458a8514ee070c01f854d0232089436f86e50dd2045438e82ef057a0b0c2e28eaf0be62a6431681a906890af608c838506ea0ddc1b8832514fe14a449982bd127114a61928a7f02320e141ba837706e206a419f8a990c9626ac4c582bd857a08b603d821306e60ddc116822b0db61a6c2b8808f050d123e1a380970a522acc59b82ef0b8e23ec5828325162e046403d824d1cee1b7c08a848f0be5171e559807b06e6078c0f4837711f6192c5828b77038e0c940d4899f126114c62d785668a5300fc2a682ef044a1b9c35f8529155614c4352846708da2cf42e38b3e8d4b2aac03d837306ee1a9432585f30baa2cf4588811b0526050c4c0833f13311a96555807b03c607a41bb8b3f038e06a449b8293162114c601f854d044a1b9c39686a5073514a601f854d044a1b7c08a86f313da14a429888fb154914c6192853104e609c429786fd80120b0a298c53100f514a601f854d044a1b9438e86df022a04643528325058617142f9862d0a520d12352c8fb08da119c5848b0b0b8f1754757453185262a9a256c03f13cd0d1e04b8a7b068e12b4568452982760dcc1b88904895b2b5403d837306ee0dc447d8ac9159a0c942564347851e29ea16dc12702a90a562ab886882e308c429682c0812f234c04b8ad714f62b840b88ae505be0b745508ad508ce23ec5648295159a01ec1b9837706e20a4c4be898512660cfc2f8898a852b23ec56481e303d2071c03d837706e22b341498485130905c604b8a7b02e223ec5644171812e234c57085c902e229ec56b8465052a3adc550837306ea0b4c0088117003e006416d85eb0bd21a0c01e807b0cea07a41bb8371068e2b1c25a84cf087e13543ac86c1028605040fb87b1159a12b6149897c868f2b8423285c905b617ac33a81e909a60cac316803d00f619f41bb86bd0d3e050c21e843f033a137424980c515c613e428c8405159a2b7c1e1829315b60f244c6432b8e56353a16dc4650b920e1403d82130f1a1df4379874f087a10fc24984b5065635a456e82db0dfd0cae03d82130ae214cc29883c70aa22b6a14ac8d315c211942e4853b16662b2414a83470bd61e343a7843f096a35a456e80990ae60caa1a3c8d315c2119429d8b3315920b342a0807b159a0a3c1498ad50c5e2b8c1a3809915ba2b1c1b9837706e225f44c2833f09de24ca1a3c07b05260e1410e821306e60ddc1b8897d067e24cc0de80bd01862a84014803d0286013c34d86ba852b234c00484ad15420b5c569853b16662b2457084650b920d1c2f4829515990d1e3c986fd0f1a011c5998ac900f619d40f4832b0ae62b740508ac7099e06f406280e9159a094c575432b8de62ccc564807b04ea0b6e1498acc83831bac1194171812e05c42a48ad682e3025c469837306ea2b5c57285d705a60b7c08b8ae11542119c01e85270a5201ec109837306ea175c169801905ba2b5453d88fb159205c435d874f087a10fc24984b5158e2b7404c869b00ae3a5c56d4171828606a45268ae2812f234c03d80970a4e15342a58b7316f60b6416e82df0bae2d1c5ad8ab3049e00ec2e38e770dbe1b9c3a786bf02e211742318eaf16ed05c621e8143092606a45bb8485095d025e469807b06e60dd40e08171007e0b6c1a38a9514ee046c2338097153a175c16c82d3150e004400c824f04461b9c35f814102e6021c524409782e2070416d834714ee234c54a8467023628d401f837306ea0dc42e486a50446025c37386e50d7e1df40a081430bd217ac0fb832a8d4b01ec303c24d15010d1e1a388d30c0e1174233846d08e21d8a303c6070d4a17944cd836105e1266e03d822706e60dd44cd46a58d4a00fc03d822706e60dd42e382230dce1afc0a1819d13372454169853514de010455149158022007c06246a5922a01ea303c37506e2181c19082d9049609a453985c705b200fc469867503d20b541118b690dce1afc3968143073206740d483cf07962e745c98b870a3239ec21a83f30b1e134c27c460786ea0dc4190830f007e234c125826904462d3c3738a690e5a0e641e783cb1716181c5c04347807e234c55d8347155a0b645618465156e092c7654347861e1a94178807b049e00fc11186e50e3a0dcc1ba85d705a6004400f8ab1018a078c0f4819d038e0d1c242862d0be51a9646982dd00f6093c55d803f14b10b6e0b8803f0382234c03d82db049e1a9455d899b14b32b0c2328eca9337234c55d807b049e00fc2eb82230dce1cb41cd845d08be3abc55f46a580f60b6c1278171007e234c11186e70e5a353c352845d08ce11b43b1cb99172a175c75746a580f600fc57c45c7822e1a92195c31506560cfc4cd432b8bca234c15c837306ea0dc418a899b1346060424884d503621b2c389832b1bfa171c2f542db82e2070416d80e9007e234c3b18b4514b22c3411186e70e5a353a5a7c2230dbe1d3c08d80970b92141421e4b0d85b200fc4698b0d1731296603d822716a6296423380511d9e0f2c5a5855714dd2d163b1803f11a62bd45a98b0d88ce3b2a526c64b090a17ca04bc09704451d8e5568763149a2bd61348ab786ea0dc4190476391a62aec16c8ac308ca03a403d81f103c601b40288ecf02260f2c55b86078aae3b2216dc07b049a2a9c03d824d05b6)))) (q (q (ReplayFast.packedGroup 6 0x2a562e58119058500260a18009016d2a4e101810a8ec704643b14a8f9d0638ca544c1ff1b2d1ce61568738859f15041674a8783fa3862542c41b1bed26162a989848fdb07ec3f647ad84021eb253fc037044529ee01d82228b8f00d42e34a7780720e6a1a8c3511c01144e280851294df1a2c3d246ef8a9a1bba536c2670b3929a634b8d6c9217058c48548fb8c0623ea229c5fb08a5297619f8dfc94b311ec74d4a4d840e3972524c1fb1c091bfe10a86fe8ee70dc43b9476784221d9a240c4811d15279e06e8d388a17142c69349bf83ba079c08849b381ea2e8a256c54d08da12b24d5c4bd07c9268e02f8dac933f154c2aa867e933708144df42f78bee0bda4ccc18f099d262e29b8566930b15dc2a3498184d2022a4bec55b078924de03181f291cb23944748411140d239620d840d11c924c6498841b083223aa498c8e9083a289a485c23d0615241603d8251049a294a287c50f01ba07ca47dc4791cd11fb626c8dc08fd71fac3f6854690d3168c2a347af8a4207740f084d10ce61cd23d6c2ad019a107c72b8d828f5702a426183e48f3b142c7214795841610b4088479383f606ba3b1c5cb05811d5e34581ff1c3e12623a9c2af01f91cf601d8d4504451cc63ae87968e431cc4373471d88d217a2383ce8f04451c0e01d81408def00fc75546ef807e0e5a376c29305691b6e02887aa8d83047c16146bb8b9e0bd416046a5882a033c6f84635809634ba2e6c367039115c60ff868b1b8214be47f860e8a53056c0ff86871b76370224bc3171a811256284850d09610fb6241839c87d7125c24a83ed07d6355a293c30906160b1c25dc23f0a8d12de6df810a87af1a3420f8d8d1b050ebe3438634875b1e6c30743698c52066419c42258b9a185c16141a380d2374a086c34f193501160ee810c80170e742938369001601140258baf0236172422e802b001e08945e783e5096a10fc3ac86c103450896022804b175e117401586ec8347352c0d3852e801700ac1d685270a960e7422e82250a5208442e4804507161d9c3ce86df0dce1b943a786bf0efa10fc21e8d4b0bd617a4281815b0346067c0d386830c2a17d431987ad0f5e1d7c390849b09760254005805503b6120c53643ab80ae08ca112c3ad0a4e152c1b485c9073a1174022804b0056003c11286df0e9e10fc25a83e5177212dc1d543ad86d2149c1ce845d0b92152c015804b008a046c11286e50efa17ac31686e70d6600242c885c117622eec07980b286d3149c1ce8045009600ac2b8857b06d2046c5d78bb90eca1b7c38287030757120c5df4369873a149c2bd85c908ba0114025802b001a0da45d78bb90422152c04a8d550a6615c41c5874f0dba1a6c21e8493075e1a921b4c527073a011437786f706d21bdc2a580450dde15ec29985710b921174006838b0eb21b6c21e8493078e0f5c1d683ab0a6627bc2d18ec908010f5e006853309260f1c2bd845d008a00ac60383d70d751bde022857b0ae217245e786f70ea61cf42978703812a1e5237bc45d008a10fc25b852e8ddf084410a857d17891bb61eb852e8d77120c604452f89062f4a293c0450a5e30345ea821100962f0408d839d08ba00ac009800f071a0e2c2bd83e5096a1aec3a7843f0a4e1714294854718020a2c5f280930dda1a6a35dc39d008a012c5e0811b00561aec22e86f7028514be022804b17820e7422e802b0dde0f5e04a811b034e12dc0a186bb0e0a1d3c1eb852f087d1c062e086f98b2214cc76446f7834e1bbe2418c128ddb15642ab8be300ae302a358c1430d7a1ac2352c3c7176d181e1a287570e0d171e0d28d4a8a5b18742654529834a3514112447d8af60f8a22ac58707c90f0e28c842e823b0254059409187160474048869a873f063c26943698dd21d9a15fc6031cd10af613f8195066909de01d8325023209dc37c86f30e021b7c161852704490ad611982b50df61bba139c24d044509be1a3827304de153401f845d13cd09ce1378347012e2a2c1478b3700f62acc15e811900762d6c15f82250a4a149c47d8b05064a39dc16182290e061bdc13942bf96b62cdc55981190076117437386bf028606a45bb848505dd0af603d8369023200ec1188b7b057a2d6c10f811908ba1b7c37381150d7e0b040a185cf03522dcc23e8b76857b00ec08c807b057e05c2137c2bd04de0e7a118c54b0b96088c16081150dbd05c60b886df0446149c29182c10dda08c20b8c6eb022a05c21cfc28f15150afe14489b284df0af41a3809700f600fc2a6828f150a29dc08c826f14fe0afc54382f5049e088c36f86eb022a0b0429685c50b9e08d454a804f00ae2a3c1b98377093a0f1c6d78533003e0a1a15fc2bf08e20b8c54e42bf8a9a00fc03d839f0c0e088a137c26f057e2a1c171852915390afe03d837506e20bd44d1426f8232153401f846708da11c454a8a99153a175413782e3150d09be03d82f5049e088c36f86eb022a1c1416082bf0a5e14b4118823504de013c02b8a8f093a0f0c22a83e7096a12f41ec8a928a53153401f807b04260e7c3b34345823e0d12247c54d007e08921a2c5cf087d0af61a38097057a2d6c1a28a88870b2bc43bc4345956200fc2a68b3502320d1436f86e70e5a0e1452e8af505d10e1647d8b03070a01ec10980510d36023c04c8b610af60f8c247839907960f3c5af83f316c5) (q (ReplayFast.packedGroup 6 0x3bae29a8b869dd30bc417485d705a53b761e380630e69373e2c183de8d471a2420c8dce828b1534233811b1a8504fe07786a300ed00160a28005027d39e62ab856a9caf0844128805115df2bbc10f4cdd8236046466e496586aa362a4afc0ab15f639e4014492d925a259419f895e998f06f46634deb8d223b72693c6891cad2e7630e8b9c97631a4c6934b61862a2ec2578c5991bd513c630e84f088a7180c5b042458ac609120b0c16108a50fae28383ea92fb017c578455d8aba25f2773c2e90c9a0bb2771c5bb1dc5345e328864b05e1330e4b089e3062e2422504c20b0a4102260088019011110366618d17081a28222d6c5530b593b9663f8c111989330e68b8a26989711a461848f3998623cc62545bd8b7a043a6bdc20b085235ea76bc0db02153aa613c8ea89be70b641864d559aaa27e264fc46b13d93046247854d007e37ca5ebc25d17ad30161788ed705d5300e17882fb05dd2f0623d82da977b327c2a5854d19912ed66018bb5177a11945e04c03980611c42338c10980730142348c02998f011c23f82da9987312c2348471198d30362e485ea97db2fb46628cc317d52fb66068cc307922fb2606cc0d17dd330e1e683cf19853b8e2a9856a9dc335d471281130a1e2e1a76fc87f0832220a76ec4f30a412d3e2f08b4e94a3024c5284c0d8796332a433c4b3181a12c23f1c7e310cd3b6e633846518c11e4e0c184d90f253b662a68eb89893163c69d48f391e6312276bc12502a9355620989ee99371a346e745278636355429344bb863635540b38b61193612ea768c4b3088e12c2767c0ad05211b4636886328f7329243dc832c979f2f3c1784e43889213f233dc57f07ea0f7a2c0c67d0cf616041438e43014607ca766c21b05213b2e02b82349d7f05ac3504e31863638c275bc4151c0d3ace71887688caf139432b49138d06244a39bc071083a17d40ad87369bfb37f419649a789e6194a466c9a71199010602080c49ba7374c4f24ead895212ba736c6730cd613cc7364eab8aee1642754c34d067130261008c089d4f0ba417585ef02a92d3e0988458934f2d3c4d34ea191ca237a74dc3551bed2f3e1a68bce9c3f0b1470f833695e72bcc4f04e978082021a46ec8dd11660c544664b4f855a25e21d6c2010d16106c1d649eb83ba14824f4c3bb00d52626345807108362a140eb8b4e930f236c4c389e8922323744c489ea8e3f244438f88b2930f0ab44c34e8f802600840624a39801a28e2360c5cb0d8121b6440886d10e92efe2718bbe857b0d3416282bc9d17082c06e84290221098e18482630619390e0538e429cf708740968d209c9f393c5184e6d8be2194a734c67d0ce619ec33b8d4d1a75398606e84029cbb0c544d04e578d1627a272ac0d900d5354e0188d53043d394620c89de9c8716041434abb84060304085490b83be2aea167c90b059d35d60ef8d7490db10344364e3b8afe0f8a71cc0dd085d38ce27c84909c4f027404d81f2970f018c1e2449b8bea0ea45c3849a9c4b07747124e1f83ca0c2270cc9d7081a273a702c01f02a9380622284b09aaf077c6ab48ff8ce619dc22788fe9bfb348c73e4df986b2362a6fbc31f06f937c6759860e9ba713744ee4dd186320e0a47fc2cb0bc520e618a88fe8fc71f8c18a88389a67086c10c821d1ca92f7e5ef825b18e502e669980b89b7708641354d97889e178a6bcc5350a7616b26bac1ed0225355e0f6811091ff07fc60488ff0d1602e26aac219043a0c1a6a2c8ff0c1934f652e833f0302394269dc5530acd0c7618e852e90d3169c4344d39831a0432695c04702a91e1e18e8e3b046e1e1a693c31f06b20df264dc2c70611195602080888c23086c10c8ab08c1b184432a860c992f17d430745f981aa05742fc46d18da206ba5dfce271cf91bd62fb86f5017117e61d485f9177d304e23a84d2981b11dc25444f189e23752605ceb30c1530263458516980f0c3c1be4c01858a35425f2c16706192f8e1ab8e12875f07dc34184e31c4e0eba5eac06f1cc12f3e16982ec8b6310642d84bbb88322eea5e2c68709be37025e1c2c505dd2efe6fc83f0977707fc2d84bb982b62eba5dbc2c502192ec60ac82f6975f0ea42fa849a8f331dfc3cc4ba382b205e25cec4e909a12e5628c8652970f075c1f84b85863e14ba5c0c03f073505a6090816896ff17dc18a860e8b631a342d8851696d338e40bc4b6781ba0274050850f15ba100a5b2ce6d09652d8e0bd8d3b0c152d860b3830a96bf1a243d24b55807e088a0e0c1c10dbd2d4e00c8086969f080428b8d2b01f10eae2a883aa95b7042c56d810e968b00dc3578ea4967f00dc00186af8d5e088a367c32d0c2e1b3a59ac47113d925f612280690b5625f2586c49309612c0e25984b108ea12a257cc25f04a62f0a578c05b09510916034824495d717dc69e8a8695932f445648c9095cb0c7c2b74add80ce12941e34adb841610ba56ac05d00b60c32568c68b03fe145a3cbc1591be91bd6743879684671bd41194aab841e07ca3a0c00f15550f461e8874095930f2c64b47378752374424d875d0e6d2b0e34583ac957f0ea424d4abb83da042a297c2091ad90eb62978516817317dc30740b58bee0eb2001c0b9000602d255bc05f1b552ac606d829e8b631dbc3c285b09557005c0434aa583ba079c0854aa38406070a54ec05f0789) (ReplayFast.packedGroup 6 0x287c2f38a1c80f3155c1e0402b8a0613fc280840b0af600ac03c872707be0f9400780a507422904399840709420caa399c4ff0cd619cc394c59f0f051c9e01584c38af61a7a03cc02b0af6130c03c869f81520f92298c661039e076432c8d3e89df19dc1fc84a8898700ac2818501094314745104079805615ec1ef8079093a102c25081f10cfa101a250c079094215ec27f81f3014a26aa03cc02b0af600042818079090e0f7c26184651421130e28184ff14860cac5c183c913e90cae25283fb03e501e6000802b0af6140c2808d6907ca029403c8abd08e228842558a1080f3152423280490d3e1cac53b854909fe29e451a803d03e601e425283c9152100ae2bd84bd09821ccc39383dd065612ac28d84eb0722000427f84c314021f3c277802b008614c43c1859f0cfd14c62a48a4314660f3c03c44ef94021f3c6948155095204942ab89a289870e4400084ff098611c46a789f110ee1c941e487cf0e9e01245218b8307f219fa261c4ff157a28dc232878310ee167c3e7867e86571c9c000857b098613041c8850709fe1404205853108ba121c277872900921d443a3874b0b5e0cac51b887f084a1f3c3a4432b8e660004298845d0e52012434f832a8e97140420589ef0ace34ec3e7874c8e5314c4277848708ba1c9c00087330a92130c26084bd0af60e442058abd007a1d2c39485671a761d362ab874c8e530e443a58a4309fe102c394874981d21d223a5c50109461f3c5c183c910e11d262cf874d104a19fa394c5af0a0e14041cd8729084914c639383dd000215ec39984c1097a0e44280874908e2119455e8a4310fe291c0de804709fa031407485310d1e1d2a523c3910a0221fc3e78a4309fe102c54b8a470b3e2ca433f80f30d1e23a427e8a4b81ba3692523c50110fe14c44fb8043079e29aa393c7270001268e2f185468e67130425e857b0722000427f873308ba0fb45208b7508d22ad44d1851b09d61e0c4f983e30b3e19fc3e78a01802600940aa49f3801e38124f7cedf10e114c61c887cf1a5214c425449a38e66239622e84b2904b1a5c25283fb15551cce26087330e92120c52084ed0af60e4427f850110fe16446a687cf8aaa17ec2a3474d9df22c0a3a5c59f09fe14044cf867f0bf6128c2a389e70f9d1d262808a128e6713042bd8391000213fc255851b073a29043c1899f0e4e21dc2cf8e170a8d1c9e2838501140e12ac2748a010da328342f38a0a8d53140c2808a208b9f23944f7456b90d2100420380a101ca00a221dc13b0da110e62bd854687b3141c28180990ae60f62005c3a11b7e3a341ce8a4b001611dc535442380320552210c28f16b90f4e0238ab4872b141c28183d280f311941cc8dc70093140c28285c9087100061ca8b7d00023a3453a40018092141c280843b00f22d642e78ac502e601243a686a9166203d412f80008763026c050873480f3173c56283b114ea00bc02485070a021084125826516622bf407a8051084601e4354874c88430ec453a80490a0e140421087330e9210ee78a8422884301242828efd0ada2bf42ab83b517110ec61ca8e8d16f90e562e78ac5009200f4283850108762e7c23683950e4a1c9c34e8747084216bc1d88b890a63155c2b343b18a0e14141d883b3076a153c0298afd0ad6099c53a43d3812a0f4a21dc5cf158a012421d8b9b148e140c27f85050a0227d44fb89f3097e146c24f8d4d0f0510ee01e8467072a371c21d40498b9e2b140248b7d007a0f3c1e48a751712155c432849d1736119c21d869f0e560e6c2a68ae68093173c5628e8d14ea0f345c485570742003402483c7153e12740788b9b0a6210ec31ac45d073914c628385010ea21d1c29884248877140c282811b0875173e2e78b7d0e9618d23aac12700511d2e2e7848b16f9173e573874b14ea173c78a85070a0220923a5cae70a0e14045988755153e03cc3a588258dde1ca4211474b96621d5454f80f315ce010c01f854d0a0e140420583c91712268c02f8ab70496021c74580dd0446044410486e70e96394421247559662010c52384ff08163ae41e48b8913460e3c02f8ab70aae2b74432826704d2021c06e845315fa1d545ac810516ce358409081f3161e348473d8293104a0bd45a14eb995ce153428385010dde3c1c393874708460abc75c4f078a0e14047834f1581ea2cc22e7c3cf1a3a2df2160c5cf05813c4e349837c84e71534139402d805a01e2750c68d0a2927be75089f7082a27ba788c58b0a8d125e0fe806f092d115605584548ac701a42b14f0f8d2a167c29081e1080d158e2b183c49d23152c7484d4183fa01bc6a04f0d848e34da2ecc5dd0bb219fa785c5fb0cfe17742544f0988fa0c0406f82a29e0f1bbc39484209e0b119c4734f039b56155c5c380691a6d3c062ac82469a4707dc0fc88b48c631a0c30b832d1a4618c24b3c91711be01bc4b347298e921ca277fc5d30ba219fa77ec2650b391e266e6828d0f11183e2db865f0c1d3bee2c685469df307b42034e5383fa394a77bc68d0402107c28b4ef380420f9203fc1c500fb02b4137400180fe000403e478981b61e522afc55f0cfd1e0e4cf85668e8b3bcc2b740e39d0600a4071805d054916de34485b68937165434485b70f061e243af874509353bd66628ccf08da311a779c26b1de315642b34eef8a6a159a776c5970eed))) (q (ReplayFast.packedGroup 6 0x76432c840b00ea238448c89ff01ba129c18b89d1170a25a2253cb6300da358c4e8407583aa239c48e8a1713b22e1403a896c88e7102c23984ab1ab207544ec447388161d4221cc5d30baa26621ffc59f0d5906660cc8629066d07563a58503094e288c25386a908ba0e741ff840b03aa078429084d5094e039406e81ed0002179433086590c121e7c3ad856b0b4610e41e48a6514da3a5c4c0845315222d3458e8d6d01e6237221cc5e508e6298421b80870952109400985d10bfe10e22d1c3cf079a2db22b5c0010bca198428181cf03b2196448d88e30ad62d8c605806f027625ac4a2862f13a50ffe0ea81e1081614840f8845d000213fc1ff84a31dfe19fc31c85f2894f07540f881e108ba000427f840b0b463bfc253852109d217ca253c5a30816075431084a708020f6c1c885ff03e213fc0008eff0a0221fc2a344a78ce2129c1fd462183e207b427f840b0cfe18841c783b90a0221fc1e946218952131c20044bb861e0dfa0eac1d511c90fe62a185f283ab000435d86210976102c52685e50cc219740ea81cf03b219641fc87350806167c24e83df0656135436887090cae18944a5841d117201d45c2892e8caf249c48388f112460cfc6ce87990c110fe635d86210976102c52684ff0b46101c25183f90cae1c2648480010cc219740ea81cf03b21964312893e8caf0dc46ac84c10cfd18962f2813b18160c3c18a8657137627943128d508caf195c19e833f1b22270232bc4e50cad1b464fe8943122e271c272833f0caf38dc32b46bb8976102c35d46218976102c31086bb89d214840ee808d093a168c20343f989460fe46ae46218b461174310800109fe1ab677f85f28c430dc44f144bb881612ec310456b861e15ac4e98625841a0b741bf45a78b4e0ee420344bb8816168c20383b90816101c25188e508ba189400084ff0d5a19fc2c1839109751ab60f18eaf0a41189631286ad0a06288a356c65903b2073c2818661000227d42ea85d708ba179427f86ad09661aec77f859f07f20afc3688c0b123d1b463688317062a26944ae89bd170a107446846bb8baa175c2e285030a0a01ec5218a3d146e047c22082e50eb228fc38486ba8d5b140c00089f50bae14ec22e84b30d5a247a368c30f1aa2240c189890d11f22e143b988b7083a24a2356c13508ba140c09d86ad061e0c546a889a51aee24f2356c0010bca198428181cf03b21964305879f0d8e05ec729806d079e1ab445d8d691af51ab6103839d1ad226a45a482e3038518be18f8d768c4b102c310c7350b47167c69d456b861e0c546a889ae88730e4421c451b832600a21fdc1e707f6134a264c31515d512ee779854688a33a34087400b86b20e02000c50100160004227c5031441109620084030cee01260f684a88017002c02444218802100c3398e2e87bf132c26686731c790cae0cc8de88093141c2808001140d00ae2ab84a88017102c0058001005614040248401071e21fc212404989fe19ac339867d0e5100ae28285011436000601580010a0a01241ef84e909ce0caa1efc5030a0a2862024c02b0a06141450c800b0816012471f87ae80931d24015c00b081600ac3488e69009213a44f58b9c8093141c28184ff10fa281443d84010e6a128c1dc81f10c3619fa015c02b00160004283840b009219ac34a85670aae10043684049809200ac00580010a0e140c0e7840b084229341ef8a0b124a221c444894d146204ec27284250cee19cc43488ff089e178c4e682b91a7910962008735093a0ee40f383d309a50f7e28384ff0bce222c4938a0d129e01d409d897507be0c544dd837502ce180c29386250b4619fa210ca230bce2892024c02b000227ec2f389fc805712ac4f880490056146c28e84ab142e247403a896d063e2e1453488e7083a28521e9c6210c4a151a024c4ab13b100ae2558048801700ac412800b09560e7400080490e660f4c281891f124a179c49386910c3a0d8c32943d3881635644f183910a0e140c1ef83151986275c4ee89a107b61c9a024c40b1ab22762005c501081601247468dbf001627dc4908071021e23a2024c391104a140443f8507140e140c51083db0f9e0f740158001081601241e984250842284c2488921145227dc09a83df00ea0c544b784bb136910962838501140e140c51083dd10fe20940158391000213fc205849d08a21324221844f142621a4399846b080e2b045228a9b03c203746bf8e2914e10f4e2838501140e140c510887f07a612742288443089e284c2b5873308d6011c56043d38a020f4c509842188ca11ac5cb43d38a0221fc2488921145227dc09a804707be01d4694831512de149c4da4049904a00ac1c8800108162de42108a8d0092141c2808a070a06288443f849d08a2110c2278a130ad61ccc1e94421800200ac21085070a02281c000828b15b22c646e58b070a9600dc07989911d4a2d1435682ab0e8e1092210cb790a02140c5108b5d0c5e28ac30e86530d26277a024cb7508c201243a7878d15b210842a584610c5e3032412c5010a0a286c205802b0ea335643a6c50513b51d2e22e84ae8e93141c2828a028e6711c42378b788e4f180c25d43df8cc2073c0ec86591be101d603a83de8a63037420343df862e14c2015c02b0a06141425083df14311286282850114350f7e015800109ce13a4282832b941e) (q (ReplayFast.packedGroup 6 0x1a2434588a4923b207c45387f11a822262119c233121b0c7c384423397c608ca1afc20506be36c2116c22d10c5205e40b88a89207105420f889291471ff415f8804902f136445148018d12125a296c391072614b2116c8d910ea2004116888b069625944278eb7110108b640081f9045a205c46c88750b1e25944428881055e105c2ca8c9a845b240c486822d12371a5c74d490d8b1e2212481c5af176208b247fc8ff09ba138c44f48ff9012135c40348f982a21242471c2790521237619f8e7c91b316ac1c7839101ce1022468c1e503be071a464c59f0801063e0c78e48918f043430f82df0ca51cee073873a831306240a381c6917b08141ab81c68e2307fc489871116c122ee1aa83190a5522de6928e4690ff191c31e867e90f7260c15488d690ef176422c4871858a0c321e8c3d115e110ae06e842b0221209627181fb1bb91f9e25f862a8aef15dc2bc867e8fcb1c9c1c047af83be07b470783808f3f0d840e5478d85c20a423acce471c761d62394c8d70e5225823adc1e10cd60a8a3acc30105411d5657d834d12bd1d462ea84588e9b082c08847499c8e0c021cbc039072d1d1e01c873381e63a92354c53b0d511ca615789e08e4f0784152470986ae368a383c0bd13e51bde2a686f68dfb192c2c846d181b60a9235dc0dd0b3e10ac39a46ad8c062f92354c27d0f6513062c184c107c91a6e1f985628cb3091c6d480610545195e1f983a1001a003c57b83c48c5f08dc152462982b23b1c5b041b183020cfc0d846258b3e0eec20346218b8216422fcc46b14ed14362868e168ba714d42b6444b8bb60b4a0c9c193089613322d4c45f0b5117461338e690549171e15c8ee68b53153453b45a780861d522d1c36d02b21b5a2b5c3631d5514fe03d8a4f04aa2b32297c1e5066d14ae34b837c8a471054524451b86ba3c4a27fc6970a5d13be18c837a894f093c1288be689432f5c64e447f855a165c3468ef7083e3632239c86310be00a2227c7e70fca00a203ac36100e90b0608f82c0857715ec1f2416982d207ca158c96113060aac4f042758a72159a138cb4f09020baa119c5370ad108be29f8590845b14f42c8422b8a66159a0b8c3770d2a168433f40b387e62ada058c035034a02da019c93f067e2702003c033162e0dcc1bb8007089e15f41468287151602cc56b8037089e01ec126821f0dbe1b9c37486bf0d6605c459b822b016206740d58b77022a0ddc1b98afb16de0e244f982e508fe2dec5b9854b0b96047c11682c081632b5c01b837706e6113c57d8b6f012a02c407480ef0e82297a115c37706e6113c57d8b6f012a0e2419e807b0426078c1ba83711566334c0d281190d3608ac49c417186e60dd445f82d905ae2dcc5bd85c7156502ce1b98377162e001c227857d050e007c1468a8b00660cf41ba8ee9162e01ec56b824d006e087c37386b306e60ddc2278afb16de02540598b1706e60ddc227857d050e005c07480ef1c96297a003cb1700f62b5c1268033044e0dcc1bb837104662c1457d857d051a2dbc1438a8b0712025400b803702e2001c4a9821f04ea3b141354171867a078c1bb83711566334c0d28932800f2a2c01b8b1700f6093416b8b3704e2087c0b886df000e1bac117427195162c5c03d824d04e201ec1268037043e0aec72b8a5f04ea03a43a042758dc61bec158427195162c5c1b981f103c60ddc4a8826914be042c07788c684672c5c03d8ad7049a0cf41b9837506ee09b414880ad012e09bc59b832512ee0bd45a382e516f6152c2e582210dbe1bcc08a86fd04e100ce58b807b16b60a2c582844f0466297c0288255051e2a2c019827515ad08ce58b8b5b0516113c582807b051e2a2c56b8233006e09345b786ff0de61b7c10f42339d2602b456b803711b201ec0f881e306ee2c5c227824d0466015c5b58ab708e60fcc5a38b71022209a407988bc84672c1403d844f049a08ca239ce93089e2adc1f98b7108e601ec1ba837706e225e446482f501e6025c59b44738aae2adc33e81f108e63b2439a447380f607c40f1837506ee0dc41f98e930222113c0568979012e0bd459b444f80f60a4c58242158b3217e2049c21501261a6a221c54b0e0e30321ffc3ff18a2119462643ff88e2119c6744275812608ce1ff85250a4608cc13a43ff8446070436f852b0de609d20e0c1c104450ff612280e70ac50f7e27181fb1b4107561bb85a90cfd01d610180c103910006000896500e90006000850713ad073e274808c832f065c28d40758a0e140450380018a020ff4205800100ea19a4333866b03aa0f7c2828a1b096621fc4408479039e01241ed83b90a8d0ff603a869907fa12ac3a643fd80ea1a440ea85f300010fee104837a87bf1aa42818505143201d434881d5000212ac2f941d587be075425943df80ea1a5477741d58bde00020e7c40107f61cd2024c049080d01d6280807503aa00040e784851425073e28081cf00ea113a0e7c1cf08160ff41ef849d08410ff60e7807507fe079c1fe86210ce2127c26743ff87b6073c03a80010a02102c2d383ff0ba621fc1c8854687ff01d40ea85011426073c27f840b0886133c0f281e909de19fc2518406839f128403ac075039e10740008473090a075428184ff1422276450a84e906e20ffa0e7c00108e612140ea89f080eb11cc000848503aa00042f28661039e) (ReplayFast.packedGroup 6 0x36043ed87bd01f70aa472c87ad019a03ec3f482330fe503de2f2861307be0cf433386710d0e07fc6e0876d0ede1e6c35b83eb034a06c425d88351d3636044118db90faa0aa406680f689771a1c2f281ff1b821db43cd84bb180e182a25dc5e50bea18341c78393061e0c5c1bf81df09523a6c40d43eb901a18241d7c38f072617d42fb88a2870b19cc30986710d0e14041c78391072605fc0f281e7095210241c284e30fb220343fd8805100607fc1b7815b0bea0d721c2c1dd0cce184c2f283df03620cf429b837f063e38442b4435d8b320e120c7c39107260f7c30986150996228440383af0fdd06361128485031e0fac013801d0046005422781350a220e3c1c8818d081612ec0f3835c8977102c1b08511071e0e440e381e106bb100c436418d826a0d840c688bd0361063634381ff1b821dbc35b8769026a072c0568ba50a0205fc0c6884f0f920dac1ae8ebf01f1089622e8485044a05440c7859507d7135c43e42258bca144422e8393091a0fac19e82dd05c612ec0fc8c67189e047c1ef86150c0e08921efc3df1b4207fc3ec44bb8d0e0e3c1c883931c92132c0f286710c2612a418483df100a1ff43ec880d02b617d418a81ff18150fae3438511071e0e441c984bb18aa314c5578c5918b6138c47f87d91c92132c0ff817f03ca079c33886130ce612a4204880507d6200a25dc5e50a220e3425d81f90a8916561c6854598c227b462144bb8d0e0e3c1c883930656392426581dd03ca19c433384a90a8a0cfc3ec880d097620122a2c68710b61f8442984bb8bea056c0ff8c0b097606c2005c6930015150606e84088a7b09345ee452f86de0574418452387522bc228dc89111b220c21aec0cf019a0d7228ac965036108ce205823289a7009c00e8023002a113a0f5c1eb0cfd12e62a68b54864b047c19282c31a5a366a20ac3550a55104e1088037012a38221f7c54d1da50e7e1628307060a19c4297435d9056236443a43578aa23b2a123c36d06de209a119c38f07222322116c38f0722167c213840083f323fc40b880e8363009c00e8023002a11ca0aec15d053a218a0aec863045a05740d882f30f9223640fc823312ca2f8c401880f10121054343891b0ff21f6403783110f2d08ce17981f90f9223641ae82471006203c405868506ae08cc3fc435791b2200c20b831f0706202441c880c848f1f2426a835702b207f41b682f311b2007429b838f07220e4c6c58da31a0a229c187831f0cd2199c3358247073e1ebc15284a9018e247428089030a2a1da43b7873f0d421adc1f7882117aa22aa1f7c4131032206c40e882307de12e43ab441383fa01bc3a9435d8f92135446c87d906ae1fa43f985951b16368c3f8831f0fb60abc1eb41f986ba361c0fc87d886bb0d64349801d0a6e0e045d881e11e1907e63e484d511b20d6434983811762104a0d8c15d10c608b43e484d503f20d74349835903621e1c46c83191176104c1bf435d91b20e3c1c9835d057e1e1c18c88bb09a6202c410889b06ae35dc037815b115636443408317114a240c6fa44d391b2134c28d888d1032125c44a451b89a608cc38487f8846707f4037823289a71a043428d77101d104e0fe8205041a200c3fc88091016033c03789030d1a104c28a435d83fa23643fe8841109a08141ab884b0d06368c18f881300de08cc70888488467033c20b8595055e35220fcc7df02ba1f6411988628363361c3fe415d90c608b43e4835d02ba06c41a588d9071e0e4c4b281f9112e217442688a9019e0dac0c082bf1176105444e88ad0d1a2a220fcc35511b2134c19f81f910821e1c45d80851032224c03782af17d107e6269818106d625940fc8507019e3adc42387cb0f0e22ec350881f114a1ad403784170ea5134e4b2834b03f22364428883710ae033c3c388bb082a205442c8e351491104e1578d98836305741a587c903f2236400e853707220e4c179836d02b20d544b284130362214442b8507019e105452487690d4205fc0c1885509a6199c3398e9b0702091c39341b183f2135446c81b111221a1c6e18dc0836306040ac836d03f2141c06786a103b61b2c38c81b1065a02b41368290882707e444b885d1152141c0678181082a168c3ba8ad1115d05763e488d902ba033c3f4415d91b2104c1a587c903f213540ae87f70fbe1f8430b833f03020d544b288bb06320df43f887f30cd23acc6c1415d91b2104c1a5815d03021f82209c5070fd1057646c815d0eea1fa43fb89650a461fc20aec36d05e60d2c0fc8541003a14f429b838f07261c6c36b815702ba104c12387f70fc21fac19684a904da19dc15044138a8214f429b838f07261fac25486691d350d76431869306ba146c1c081e1082634dc13283190a89104e431841304591f2e1c7839302b2056c42382bf1131104e1a58df90f92135446c81f9004e00740118015071e0e4c44288751102213c227868d0826141c0678d8306d60604544877510f2168c15f883e8ef31de42fb85f50f8a0afc3e544ef83ba0dfa119c20506ae13ba116c863045a08cc1c78393057e259425842338f8a08cc3ea898b1b0e14b43df87cd06b225943e8868b1c2207843de8d37044e39fc3f642338f8a1f544c589650fa21f5c1aa8e131c221efc0fa81e10f7a244c69b876d044e1c34739422d90c608cc11648a7923e229c34688aa923f))))) (q (q (q (ReplayFast.packedGroup 6 0xa600a802887d300542a343d18076172c74843a987520f420f5c1e903d50f7e29c856c870b07ec1c240858bee02121ebc24d094d09ce01f8272859f150c16743af920a14fa1d6c0e50c490e662d0862e872715242fc439189120e720b8c50902e10e3e2138f0e871b0004592431180022e4205ac31101690e163438bbe86ff00dc52842cf8bfa0b3a1aec1f71225095e07d8c6d18f2095c5e3432b81ba1cd2189c4271bb105760ae858f04e90bde5688263862a05e43b6415d82ba217a0b3c0391d3d05760b3815d043a0bac174848d07f1057618f815c848f077c1bf415d82ba14e42b44205840a344a119ce8901f9057634b899b02b908b63088e830432086c3dd86771a66009400d802100261f1c441883d110e113c011886a8453187432941679cbe3874117409d802a03741ba81670c06098c2878e7b013a0442112c1fb1225080e3388669069213bc19b41f987521cfc3ae83f10cbe2afa0bcc5f702b21b14386879b02f22d8430581351cdd06c62a683cf0db506b62ac82671b65063e06e8ea2831b325c3988e66830f06f40508de282db014c2a882550dd905a66178cfd034e315a0aece8f1d9904362a4839881f7129c25040f78ce6194a00ac515002903ae3388652804f141c1ae40238d12132200ac0150965007662486d0802b222400e8015071e0e4c01182bf004e102c2698839107d03163a78e94810b0c4c1d64027871e008c1c88393084a0afc00e80150d1621b42698ad10eda1e6c07b40238962007600e80ea802b007400a889903f21fc41c78393057e211c18a8159031e227c3e881fd00461b0c543887280471f4406285030a5e1c2c350822505ee061c15c8d3910ad0076269818d002a063c1c6839302b617c400e880703ee008c3618769010a124409a802702f102160c784d509e6144c44f4023802a063c0c6801d100e07dc0ad85050e161d740118085111e2364417836f0d4205fc0c08855176e043442282b9062a0bda042c15b031e2ebc4374027862e06b440e4023802a007424980c70962063c1c7839110de2ee4447822d081215ac736401d802a063407d8169040605b40ad81b106b20074361817b061e3c4a00ec1b106b21a4c1b8815d02da17c40ad85050926063c013801d00460e341c9870b010a0896404852f0fa2060c06286a082d303ec0c6801504521b0c101816d0e1617c40ad85050926063c013801d00460e341c9815d03620dc43498359044a021628484f3041a364424886530632187c123819b010a05a40c38e22845303ec00a85f102b606341c68393040605b40d88359044a13cc6c88491061e386a112c6930fa201bc74d881e840700540fcce5f036106b65d881b0831f13b4296418d802a13dc1c683930be223e20bbc20301823b5a0b6c1f703fa1efa0abc0db0c5d03ae2558878802b005428a8880818b033c066851a810b05744148319063e20dc40a82291ce50056269888b002a138c34381fb1b821dac3bf808507220e4c062887d0656237442740c5833a14441c68393096a031409a8e32818b060c271868703f637043b586cd0eea14043c9815d03620cf40758835018a1f540668d8f0b4622ac45d884a81d7138c34381fb1b821dac3668793067a06c40ae86150eda1b140ab80eb02da056418a817882db07ec6e088271b1e2124295830f02fa20ea075c68709c6060c0fd8dc10ed61b340ae87930c2a06c419e8157035a1db4362838f07260bcc15f88bb02da056c0bb80ef01d61ed41b7866307ae20ca0b6c89b1b1e05b20abc6871b821db43628157018a1f4c29588bb061e2e8c3e241578d0e37043b88501071e0e4c06287c306de165c3bc40c584121a1c6e0876d0d8a0e3c1c98d810cd20dec187831902f214a40ab81590952210a00ac027003a008c00a844f018a222207dc511161903160ff888b0d0e02142888501071a0e3c1c88393018a1b0c362875d0eda2b446e0840b09aa12440a883af11fe0cac72484cb08421ffc0f2867110063a1c25483e91cce2012062c88b010a0e3c1c980fb057e031207dc0fb061e0c543f187090ff903ee0ff8687071a0e4c0c6849109aa37043b6879b01f5063609a815102f205643fe40fb8d0e03de5bf883e818b1444258408591160574112818d090a14441c8839301ee132c0fc81b107260e4426586870bca14040c7833d010a19a434b80c50fea1fbc3ec87dd0fe618543f6833f06de165c3b487770bea17dc11987de818b1a5c19e83930722132c343850103fe37043b480c5067e068444481ff1b821db43cd80fb0c1908ce1c78393057e0c6470f885282db0e3c1c98827057e20b207dc669061e0c540b680fb1052387c41340fb8cd20dbc3da80c701aa19b44288e1f1081031640687fb100e202c1d7836f0c2a3bb2042c5e5031e0e4c1c884cb0d0e03ec0ff8dc10eda1e6c042880d075e3a6c30583170ff102161c98391099617940c780fb067a1a1c0d08d811d36021406282330f822044066836f0f6908ce04280c503fe37043b686c5046620d43e1831700de05ea119c36f03fe37043b6879b0bca021406287b5019a1f5418b860c818b04d4011801502d603145d040fb867a1a1c3f787d90fba1fb40fd81a51d3636043b787db0f7a1adc07d40f78d0e179428886130cce0e1472481f907be0cf407b87ef0fb21f743f681fb034a1dbc0d886b71d36) (q (ReplayFast.packedGroup 6 0x279213bc15d04ee0ce2223c5550aae12cc25883f10952111c29b45718bee15c2096c12d03e515ce2ed82ea8923026427f87a3092214962ce8c3c892336a40d6809909fe0f5c4b044518522124476a424f80f6093c1298acc86d31f0403d41ad813213fc3d185c1013213fc6e48dd712c206b41b4852508a2273a248c33105d1113625885ff0ce21e4a04cc0991cd61a54105842d0fba1f643f185651c4a1b6c6ba81131dc204ce05f828f0b7605742a184bb0c22176c2ec81330773121c25743258322113a16cc2c9066902663ec831f0132277a168c28f0c4d0b361e985e2850309bc33640998b1e026213bc28105a20cda04cc5c10fbe1f8c2c587d91c4a186c3f18d751c4a1f7c70e87dd01820a340ae87d90a2236fc25982cd1d621f241dc8e191a1a33f46598325193231942b98099089a09dc16c8ce4864b11ec16b85430b8a343c1928ce4889b124417743b98aca19fa166c4b109661aec4f383bb07722b1c251844f0a120f4c0a582cd089a1d5a3f1c2690fb11f2628884d50f92151a3f0cc9907de34023efc28f0fbb1f6413486268eaf1d5c2f147db83fe24223b8cd090ee22ffc1f14601822226fc30042159342260c4ed89cf042a275a3ecce850641137e26f84e1129d1f5e11b8c3c884f1a3c21383f90a191f5615c8a5c8fa336ac55b8de08bff17fc2ca4385867e0e121ebc0fb18f22f2412a8c6e81f703ec1eb825b04b22f623e0cb13049a2b4a228ce8d0fa20f24643824d19490da622883690f811e463c88be1049a2f4a3e9ccc513da31fa3e8ce8d156e32ec1e48cbc828f051c0a680288f9f0f3464747cd808602240aa4243844e090c2b0c07b0ac113162628d928f9717f443844d183d213423e4cb6509990cce199812d05a51a7e1ba815f005207cc096830c832f065c34f47c78d0e37121dcc3b913cd136626c89f68f8b18242f947c3807a30523e0cc7f1942093c65f478f8f522faa02ac78f00a91efe29a85f28f7b01ac0c545df8bbe0baa3ddc4bb15251ed648489e31cce276a3d9c9090f5f39744dc47ad8bfa0c22300c5db0c0101960f6806505491e4e6c98b6509511d4e30487528f23096c12a8c748ebb390c27c451581fe04841f5414582e60512095c51504de04aa2ccc3730b2a16643ae4783829600a2248c8bf09211de60f181f102151dde2fe859481c7005c071477586160b541864225844a02d43b6477187c611c4684475d8c460fa2071c00d01c517fe28685ff07d11d5e70084b28eab07fc45947538bb2124239fcc3518660f2c5d6473187a6365a393c46708e230e2391cc17183a119460d46018bb204ca231c4631a0d17f630085fd07d1160e2c185948e3715f41f446ed8c7e19242ca46338c661bb45fd83c917f11bb61e683cf19ed1b6e0f181f102251b5e22984b08d633b4476146af815211f2354c22700f6176c181857707d119fe27c84fd07a6304a071c01901c519b630485db05dd198e47688e70bce23ba168c2d107d118ce67d8bfd079633e2317c6410c11189e2e0810e8c4b35e4276461b8b7605742b285bf0bf20fa22afc1a700121b9a088c1e303e20442265c3d30995002601a86bf0d6600221a1c343043d15262b683210aaa37ca268c67509a114966448ca7049a32f2230c54b14f50f56230852507a9118607980370d5e04721eac0f3012a0f5408ec037023911466458cbf049a32a21b4c25304b231ca001c0350d62000a1a4c3cf04b63b62161cdbf08a10a0e1b48b4e84070b141a48202832b0a0c0ca8dfe833f15345c040558792152401c85cb070e04642388d4f0abe0434392872b03ee1e440cf81150efa1d8c16185eb02b2185c34186331bfa1dfc04980550da9043623887231b2a04321f1c3e308c231a42358c5e88c3117c2308c6287c73b6c63540a7814e07ca1f0c3e307c2160c26744959dde17ca14dc4950535019e24a80668a5312542944539892a14e22bbc4950aed186624a88768c2b125443f444b892a112a0eac49503a9184624a8f0a8c1b12543c1460b892a389a2ecc4950bb1182624a8efe8c0f12544cf45db892a176a095c495025517e624a8e148b4f12546ad4561892a15822cdc4951a99166624a8d5e824712540914121892a04822cac4950cfd07ce24a81f28ad7125403383c480bb01741338dda8abf15244b1455b85ea0b022a8c5471456288426e89488a8f151c4a784d7128d151e26c84e3144915161b281c688b311642ea86190ca5150e2b28508848f13a450442038632080c70f83090cce091a16ec4770739008616982dd06d1006e2a180250036008400984728a870d540ae407f83d2078c03f406780ce24da0e2c18b03890cee072802885370cec0f9829b1b7914fe06180bd07e114e62bd85570742003400783c707ca144c1e98d4d0acd10fe08d843e8a6f14e42ac855700d600a2108c21115dd14be0fe80711a8e16da296c367039514a62ad855e889b11342eb8132802b00543aa4527802a3bea28dc0150d51145600a85a687a700541e94513802a1f3a0cbc015032d038e00a80e2831700540c5450f802a37b2284c0151e21140600a852689df005443444ed802a2612269c015151d12ee00a8e40894f00546cf44a1802a189a227c0151bc9109e00a8c94884b00542cd4421802a1eca1fcc0150c35048e00a812282bf00540af43f1802a34a21f5c0151a41) (ReplayFast.packedGroup 6 0xc363488377061a18540f085208c7b1814300463184aa09345e8440395f6100a315c22b0b210d4e1a9856e835706a40d58c1886a70c7c4e741e586a60a3405d80bf1b4e07940f381910a6e159a313c6370c821832051ce4705223b5431380a287e3261c488871f05ee23320dbc14d07e206da314ced918fd189e3a48afa827f303c61b8ccf19563264028813e8147028c204462586020a4230dcccf186e03bc60746059c8e1b44219460185221a4428c851f0ca603dc30f8ed515f6028c204810b0865177e55285df154517be0db84228a5b18dc32085ed03e509de6e5856304ee3bac14f44f789ee14b22efc149029e1eea19dc0e10675018603084068bbb24c468c89f88897340437b8c9881ef19ac07b41f58252112a075c66901d507ce0fa8526836f06dc0d981f28baf18f42ee87e687f305741fc865283370fc40cd80290952018c0f945bd923225a403788e088b3310422c45a79a1e34442328d00884700342114283850622fa2c3c7230e4e312c61945859c8e3c0a033c06703e615ac07080288b07001c59183cf14a516060f38406814f028c053457f8afe1f3c5e5457f87920f3c5e640e580f20f1c00b80e505761cd22b0c3750f45151e07d896087af09ac07d896107060f5a292c4850f89129e19884a689ff059427f451580ba0262287c5df04bd0f5e135841507ae1b5c3d142f783fe0bda209c0ab082506f60de8de287af10541eb826b12c113fe07289e8814b02941f244cb814a07ca0fdc20103f622c212fc2eb1d6a0bc212cc25904be2f42262cedd00f1129e2c2862a88630174218425798fe2fbc12e8cbe81f7095c1eb80fb15f1128e30383e8861717f4185449b8ab21962248c5950a521812239c1530f05118e649865288a30d345e1441791ae105c4eb41b98c8218dc21541b5837206d40f9444d80ba15ba096c9350556252a094c1290259103620683e4889335e4304440d8afe160a19bc40d066d111672f85908807100c2008e5b03c207b42c04441916a248c20f892086d300fc1b4442d96ca0232215c3750eed108667e8c37034a3192209c759069d0ed639083b487c7123c1b4821e87bf22dc72d43b98ee225641f184ad08de118a1c4c0390f850da601b803b182d0d3e22a819915f500260d28008866f35544fb43358892132a0e1c1e303850cce2778406861b129c15243058c3e3b52168c2a9055e264a164c57d0b210b1e163856e858b0b1419b867110e10b1e02e808a827f096c09f410d8b76189201ec03d021900862eb80208567103c24d4277845a1082127c24f06d106560fd8c7081bf037c0ca42478d22091a11fc03f1ae507d61138560835b0e24209402786de009a0cbc6891d01063e1b68628827f00c409f415f80ba2b6a099c34f118d04ae19f8630820b11e453e409990f62582044c19104ed00562c38197002901762c781051cd610b4105869500ba044c0c786db021e38946ba87d102660414216805d021e0a34105818f0fa2044c06c82d11aea389436d87891cd61a542e9856d1bb615543038089066a27246c9809909ce3abc1754089820a10b408780bf0416044c0ae84bb1aea04c42548105085a043c05f820b0226057425d8e6b095e139c1648d9280bb041421682c30b7639ac10585af00ba092c2b282690102057c05680c101760a3414780ff02ba14241f585c5022e04ac044807b000e0d1c137854d007e088c24386df0dc612bc27d874f0df6124c25a8441164e0acc584408980ba16ec082856504d202040af80bb051e057421682c30112082c28a82e882bf04143b9842d1bde1e5406b815f004a11ca0afc1051d161e545c3842d1aae044473586950a1212ec30883b90c010226082842d0d2a087428485db012e02b4088405d820a1e2402e820b07be15b42aa808902be030405f80bb051e03fc0fa8099020a39ac16382e882bf15b4082878900ba10b46ab89c9035902262b685550ba604143c4805d085a0b0c735820b011202b405f80bb01fe025c2cd815f0666169c32a415f8ada15541ef869f02be21c426285a6811315b42aa8105085a1e2402e87950222355c02c80d70b3636b411f80990ba60224169834d08a108fe11f830a858f121c3e641f595aa1a7a082c305017602fc16381f5020a162c146828f1b9a05740af85fd061a09144f384b109661ab42b182bf11f611ec60143058c4e17040fa8d57058e0414182805d139215b2182c1f50a490b3e5fb825b19150b1e16781050176087405f815f0b16163c1ba82c7058a142421285bf0aae1132167c105059e08742c585fd06ea16ec2df85c10bb6355c284855906150bf61208d36859f041417d8c3d05fa08742c585fd03ea17040878e65047f0b544388ed483eb041418d81050b1607d405f80bb051e0b3c0ae85090bfa08fc28741f5820a1f5c0fa858b00ba17046ab8305061608742fe41f58b1636ec087890b0b7a17f42e187ad061608fc35441058b1e12440fa84b3096236fc05f80bb015a159404c858b051a0a3c6e6815d0a120fc4289844509522ba41358081020a03fc1f58ab70d762b1c0cb8d670f3a121c13741f58c4e124404c84ff0b82355c08881f50b7e16ec2b28a9d0962184442f854283eb170408884910b7e16ec0408565013213fc4f3842b14960f1c0fa84b30946165442f86130a120f4c2f785db05d60cf44ef85470f8e))) (q (ReplayFast.packedGroup 6 0x59634786370b1216ec094c62f094504863128111079e0f242bf853d17d904463188d70821b10c4217410b85f2089c7234109819a165c156852e82072ebc20787430a4504060678d3503f21ad2025c04b05c2362a025c4b308f612c4163804b04120b840a5815d097604040e683810cd212a40b2844e8203012c259814b05c2057425d8103058e0824085829d048a04040ae84b304120dc4305827708e5040e163804b041212cc170814b02ba12ec089404b80ba012c00540ff9d1a002a04fc3710ac102261b4838881071f6c4ef408185ea08c203ac00707de0d1a015c2750456159c289802a80db32341f78cee802b0b1c133805d00da01d421781070102020c723805d04ea08ac2b38e690b22155c2a08ebd002a0a4203ace8d00ba08ac03682c704ce09a412580e90ace39a42c8854f0aaa155c29883370112111403a4089997e2d446548ced191633c4376805704e600fc2a684f903821b9c67982930d660474658828d185901d636b87b280db022402e8429078608ac2c886910ace155455b8107058e09a4133806d095e114c04f81e903de12a4469836300ea3b9c4f9813c813f01742b3855504561644734860d0dda18dc30f850e80db12ac0448429058e040c2e8840b04d20e0c03689cf1306275c1d489da8113027c044805d0456017414885910ca2042204fc2c7010609a402e80c1051e1ab42c686bb02121bf460240898112027c02e822b1665027e163808901fe082c10d809f051209a4090812881130b1c10d809f0222082c6c48e8b003e086c02e828b021a3b5404485550e023b02044c57d0516086c25080888e031854084409f810612ec1f5809f0e9917c666483ef1905130e200840703da130a2f3c5e71a8a2f12279c04307e30fc4043406195d2018412444638b8210d42e0800b0e020e8468e839d0d220d8c00885f109e6019418c84628e37163c005446388c60bba383c05f1c9519b6145866c878b1a2c17b43c1878a0f0425584228db7017415846bb841637aa354c6db021e242c35d805d0d52002c76485550df3155c43346db80ba36fc00546bb86c61ab2358c68513c9037610580dd0852044a356c05d0c55197e32f8ac28d57103c4eb42c380ba0b0c00546a9841601740058dbf07420e7476b8291001e15f414385910baf187c2eb427780ba09dc21744a78bb6129c2ca46318c622f7a294c529078d124631b864109211a7e4ea8b5685d3144c254412982520ba233fc05d021e38e408542ff8cfe07f446d41999aba0bfc0cc467f87c2243a0fdcd2303f62522312c78f0f522f2c1268bda876b0ed425c461b846e391a1f0c2010ea90dfe1f084cc859f2bcc46b425981e60dfa062c4930189095e12b8259059d022600f8089050d03e60fe80f889f335bc312425f8d56097a166c4f90eba0b322f6c61b0997132c2f641bd8e0e06f22bfc57f159114b610c852c8cb3017469d444580ba11122ebc691134d15e62bc85d68a3708b428d405584361c6a000c00100a905e618a817885370dcc14d4655843a1aa2297c41d0a5d0df61be875b06f50d0e01b8342829f062c0e44149829e05240144421835233020b4c1690841132e07a80f3175507ee0ff81fa84531a4427482288987130c26582ba8c9308dc229463f9a36347c3de81c88c7b2ecc07d4601974e2ea42328bac89ef17f42804417882e2782277cdd3127d0c3668e84f683eb07c433e873481a70fb400540658ade002c74684ef0036092c1328dbf07420e7411585671a2a003c22e85910a6a155c2aa862d0c02120c23b806506c607d434885dd01a6334463f84431999034e069869103e901967348065061a219a300c22b0b22002c1d0800f1cd20e746df8265086a1814279869106c607d20d5c1ab006a00ec61241ab987e00dc60c4169835605a22f6cbf101e2309a277cd1d0015129607b8eaa8017002c223c269058d10b60088b5287e325f4257433b8676101a1a9c32b188e33342338cc486573314182c3ef18fd08565638290802b005430f8afa83eb0c1432941e58bda13ba0cdce8b08520cac1238ac682031294258400b80160404087809b051e057436d8d750456159c73485910aae155430a8e55089e1ac4084c69114110406080870100160a3c3bc863f0c921832080c62b0016026c1a983f10d2202b4080867504de0b945ca41018ade0c6c005809b06a60fc42148691020204240f280bf0176030473486d10ace155472f815d0816189c30681f50c3a0bbc5e08121033608521f8c00b0202002c05f80bb0ace057422343539cd21b442b385570ef2189c30085670aaa39a43bc861505222a942ab842f01ba1024216845484ef13fc2584077806201da103c27715d1002e1158ebd0015026e1328bb2801718ac1a9809b0ade002c6c5856f04ca006c2b38e690a6a155c2aa8bed061a244418d871f119a278401188d68147001c05183c9079e298a005c00b06a624c404d85670aae2fb457280d39222349c18d83f08147001c0698a66801709941a9830f126239a415281e1001627844f189df0d1a065c49588d6813715bc37c8433086a09942b38e690aae026c2b385571cd2099431382e506e609bc05680a28137146418d84330d22006c10386530c7a187448a8a39158e324c20482ef013611cc695420786ce05741038dd909ea1a44620863d158e030c20481890675) (q (ReplayFast.packedGroup 6 0x2e4c2358b8e831b092c16383ae82cb05940c4c07b044e0dd41b882c706420f5a0b2c5650036048c33a8679008e02b46df8ec90a12025c2f1847b05b612cc6638e2a8247059433a866f06ee0b1c091856e82cb01ec11382e503121234172807b044e19e4023826b02ca0fc4259802114f9062600a826a82e71cd46d54165808e055400a842c82af122c1d1414582ca189a08ecd3b0baa109207ac61703ee0604272843a81d3172438e40b1883603d2019c909004f009c0a2831b01d202c44f040278066279419e815d0b1e16344f080b1004e17f44e7805f0ade34ec70140b19342278c01388d70046273a013c9e3006627942c789e10d1224fc4e08181189224240fb811d0016051418d89a1004e02c416140279212082c0cd89d7004e260c06d8e8d096d009e28381590bee009c06a8327031d0516019818913c9047608e82c7023a00cc4f2858f0c7a258208ec03313ca312419e815d023a1a4400a826b044e1564296807b0ae6149a08ec01513c602c4484803313ca163c4f086890b1a0cf40ae826b1aea089c27b87a5134102c607480b081eb1a2c039823281d300cc059c58f13c902c64ef868b081600cc4f2833d016210d4624890905ee26840598157130502ce4ef890913c2165c5dd89ce816327844ef840b1212330c0cb8ad080c3068c72d8060815f16fc303856c813709740a240698b92046c35e877d181a05042f4868302e6063202bc54b00620974111402d81e206c2001c02d1946000c02b8bf2800707540348015005a328c64280030dde1cbc37482731971000e021800319ce0f247068ce080d301a45f9801513020bb2034c02d1946015e64282510006339c02b824319bd015e31a8cb9005a328c642824d00ae0fbc66f405780ae01a4671802d19463214126800319ce36fc1d08c2b001a0f541f38daa80d32d0400d853880af32140018ce7005a328c6708057197209340348cdf1d1a2fcc07a83cd1aa501a61e486f6800732e40168ca3000601a4149828d195d01a60168ca301362fcc02885c1190a01a466f803f0a9a09340e0854f0acd026e642802d194601a466f82730dbe1bac3798003049a0a34657829307561bfc67080b319c501a66df8003990a30ac0168ca3049a01a40018cdf0a9a09cc5a286e7195e1acc04d811c800701a468e83ed073a3144675845d08ee069c674811b000501a6642802d194603bc5f98e8d19be09cc373872d049a0fbc22e80e9168201a467483ff0b52392c675805900b617ba034cc85005a328c0778bf31d1a337c13986e70d661534126806902ce07e46578ce301370a2c2094069990a00b465180ef17e63a3466f82730dce1acc12683ef08ba0674057806918a211b40588ceb19b201de3288e9c80d3010c5e0402d94da2fcc0348c2b1972321401b825b005a1b9c10f402d805a337c65c8069185629b45f980ef190a096c353809b19c2014c03b8d1d18a205cc118409b8d6600b466f8cb900d230ac5368bf3190a096c10c8b410ac60f9c04d8ce707aa14e4671409b805a337c65c8069185629b45f980ef190a195c04d402d997201a46158a6d17e603bc642825b0a9a12e437386a70d661cb408e820719ce00b434d8ce0805b014c1e5802c840f0f3c1cb411d9856321404dc11d19c501a61278cb900d2321412d8dbf1db2337a034c09b046a33840348265048a0ff42ae8289054501a611a8ce100d215641e3809b1aa20a241034235879608d204dc2ef0136093e5368bf28137347466f824f19ce170404d82ea849f32141a48cb8848712e4373872d079e1bba11acdbf19bd08c677e8cd483cb0a4c4aa41d59d1a337a0e3c5ff0a51070e30b833f1049053e242814f0be506e60ae85de8317005455d40c39a8a2b42026c58f06ce0574010858d009a192c3208637018610d42ee814d0e360d7c2b38e690c1a15540ea81b903d6078c03d8b51038e0b7c5918b3b05ea2332061c0c1002a346c55d404d829a062c061804d0312062c1b3804304d20bc20c5c36707421c6c01082f102a212ca0c4c58f0add05de0f481c2829b05341ce414f8c8618e430484a2829b36fc186412386ea0b9412183d6811301742ce808b07ad017e46b898313c62784084890880430d94010404f81120e6a010cdd909ea00840278ba50b1e10ca027c04f0042376428f869109ea0c4c00d8365039623440e38dbf03ce07a438d858d0186062c02f801b02460794204412380d20fdc1dd830b0c12124202fc4a50245013e0108dd90a3e13d42bd89a90a89008602f8dd90af626a428f84f500423ac42e6402180be37642bd89a90a3e1a4427a80210a6a0d9c0e483f908722b1a010cdd900be0fd41f983e7003615ec4d48d1d02a2147c34884f506ce09d429381c90a9e02b456380a1008e0a34285861d0452049c22b842b0bfe0084014849300f6001c1278347009e12e436f869d0dd60edc11a8b4b05ea2ce2091c3f9077a102202fc36702ba13c46ec851f09ea06240a6815104620be468f814f0b1a017c091852d00d203ac756405f80be0ba425741238b1a163c1b384f51bb2147c0e481e902ba053c3488277095e13fc28983bf08660fe40bb812285f313c41b38dd90a3e13d40c4823102a20d9c0ae858f095e14fc015427782ba18fa13acd1d0e3508c634884f508f6120422c41f9806e270c53f404d829a01320e6c64b0f89) (ReplayFast.packedGroup 6 0x17642fd8427090e07344e2803f1b1614742cc85c1001214ec1f681b30522013c30881ed00aa09ec0db40558522067429d824b00ba0a1c04787411212273c2bf89d906861cfc30080710cc5013e56e856b014e34c4143403f8b7e16ec2b2802b0002121c0e68651037e121c00d84fb007a00b2004c53b090e07343d5803f0ca20024257403f852201d401f803d8bf61cc2016c4af09ce12c2004c5db0c1217642fd850d0e62373c2608049001e007c0708add00ce06d428e82cc80030004016802b07da13542dd85c10b7e092c02e80970bb218242ed804f007a002464880f318f5002630485db007a092c26a85d9009e0f8c1b486df0dce1b9408a877d00aa03cc62e8d0319fe11a400440558c12176412588f30be200262ed85d90b8a3a442a585eb0012317462280f30079002635986bf09aa3374004870300aa336c66b8cb505161ccc65640558d062a543b18e7d0f322dfa027cc29182e308c6198c310b0e047c1e8803b043e152c221873d0dbe1a0c69181150f621b02000c02d00560fb42dd85c10b7e092c02e8001012e17642ed803d0c12161c17683ef1302307c4d98c24800300b401583ed0b7617042df805d0036000402782910ca214942a185db049617641a9803d05da03bc4c08bb513da2f42027c02d0aca16ec2df866d00a900fe209834f060208dc0304001805a00ac1f685650b7616fc125805d012e176430485db000200f674d88d6800303cc0788bbd11e6013c4f680010e4a320463b8bc7018a2192016c01b0a8600ac1f6826f000e13542e0824b00ba00b42f285d50c9612141b9803d07de011c01f8ab908ce2e2a023caa708ce2c9a01fc4b90dce1acc2a680f30e8e23b447788d502562cfa01ecadf159a2a8457080f31e0900b6137800706e2092c02e803d130200b456f8a4f079e273a016c00700f601741f78ed908ba160c2c7803f005a03cc3318a72807f2ae459a8b92807b0dd41b887b3000e2ab45698b3516ad00061f78acb183e31f461d8c8318ee0f2401e81a5000100ae015801f002e003c03685650b7617042df824b00ba006c2c784d3008e00fc2e783b101c20cec39a80ab07ba0a44035829106c2154454c8b0b15c60964595406b81522b7400f800f00ba006c033874107ae0de41b0820e807f170401f802b002e003c00d858f074201b4125806b06e207a40f1800715be277c1f784df031e02f40e282e7039101ae2e0803f003616fc2dd856500da00ac00785430b1e0e8430485db00d61d4c259406b803612c425985fb0e6205442a840479dfa092402384b0805716ec2df801b0a8600ac0358081001a0e840a8807e8103052403f8dbf0f3d01ae03684b2805701b425985bf00ba006c2a185bb0b1e01b42b2824b005636fc6f18090805717042df805d0036150c2c585bb0b1e01b42b2824b00560244035855107ca039401f84c50b9e0eb4040406b80d6144c258402b8b1616ec2e085bf003611dc1d0800d014219c433c81c701ca00ac2c084ce81cb162c2e085bb0b1e01742a883e5007e10042e740a19d1a162c2e085bb0b1e16fc02e801b0b3201ac2a883e5007e17b42e788c903ea34c426285ff1daa184c19e88e911de07ec3e3409188ba1d4c33c800700d60fbc2a88ae28103006c239407f80fe1d4a03ac455042901b62dd85bf0b8214840f1806d0aca006c25784270f8a07840ef8d591c56162c2a1839d0bfe176430883d301020f944f980748103356439a83c100eb0ee44ec406d8b8216fc2908d5900ea025c29d8091007e11740ef824b00ba006c14784f711ae132c4c08e8d0f6601b203ac5c1095616fc29081e303ba38ac2b285bb00ba025c6b385db0bf2020468e814b02a63a9c4c085c11ab238ac2dd8074812f006c2a140918b8216fc29081dd1ab238ac00d858f0a86359c27740818c120bba03ac0e5139e00cc319406b87a607ac6b340479aa21954229403f80ba333c0358efd195600fc4c08c0f171e16ec2d78047015e15b46e486130a9e342c03a8d01079623042f6828d19660a840f24075870e32ac1098c0f00a2333c5c683111a3a36fc1c882dd18ca06ac61b85ed027e32646888d0f1cee0ad40b6816f02d6152c2e4811b0dbe0a5c14c81ad0dba02442ba86d8808f16ec02e8ccf00d63bf4655803f13022e3c2df801b0b5e150c3048c991a22152c11086e30df6011c6df85ed056d011e02e8ccf00d63bf4655803f0b7616fc5c7801b0a8618246888c990a960884373872d0dbe1d3c2ed8ce50bb2343c2b2858b1302303c68085a70896011c1e583450a26342c25a80e480d72e3c2dd85bf0036022412585430bb218242ed82ed1a3a169c3f040479a022e3c2dd85bf003615dc1f485d90b4e067a01fc25304aa33d44c08c0e805714d46b386af066900a610b8eba800702b468e8347005200fc03a81ef0cfa07c40f186790056000c28c8487022612bc211818702e612a2001c1650456000c03a81230cea19bc0f185210ca61882015c165005207bc0a8802b095d00a603d8227007e000c0ae816503de19d40f88047024e331c5e0847b095e3bbc24e8db500d637540508028807f2bd400180ad1a3a025c09182ea800706ec0568d1d012e001c0918047031a12e436f811507de01ec22e82db02aa0b8434f8117007e000c2ad8b98807f00fc03d846501022cf203ac0ad1a3a06344728074831f)))) (q (q (ReplayFast.packedGroup 6 0x1a60ce87911b6e139403689ba80a3248c47e82ab11e9011e00b898f142a0aac18f896c80770d5400b40219cbe005e0018017008e0b3c4f1803b1cd2260c4f0890913ca01440108691127e07dc4e7806913b612ac4ec813b00ee01d40e881d902b2268430185950c26187430f89dd1382009c26d81af1c621b2a03ac03b008e278c167898313c201444e78e69002e279403489db00ee008449f89090956276409d81f70d120dbc03a89dd0a06060c26d86d501722da436689a1061e06bc600803280ef082c484829701aa2d7c4eb89a10852027406e4075800600ec734804713c60b3c4f0801713ca01444e7806913b62424010893f03ee1a444c1836f09d2187412384ab0b2a10a44ec8603093e275c09d87b3011a141c06a817f16d101a6484898310be056c08189d706c6024404b4051808e020c4ef89e11306165c2d889ce802f011c167862d045e3b0400b89e3007601444ef8069051e0054764810e80d3011c16789090076023c49f81f70c5a08bc760801713c61a0c04080ad00d2029c4e0802701ea1ec44ec84d509de19940c94069817602fc10584bb07d63b2408940519212023c49f81f70d0606541c2876d13820d3404080a702f2113c4d0823d06360e7a023c00100771454158403984f20a8c14f82390ce6238c19283388053167c05088c8800f01c44624003807200a4003800300f6089c746846304d500e600a800303e2078c25b4029805200e4001866f03c62bb201cc0070002000c0f786790df2159a003c00706e200e403d822703e2026201cc37706e21b6c0034029873a000a003c007162600a4597800305c61b846df80a880532b3401c8aa70a9600ec0038b1300f6063457a846114a61b7c37286eb0e9e1df40148b1111a62c9c2e4811b08d2110c074843d1a861a0c034806d06ad00a65668039154e063423086e50efa1b9c35f86df0e9e0454375807b000e2c4c57a8a5300a2152c01d8a3b0232172c3b18047164e11a42218029087e3a546a580e91a861a0c0c2806903ee02e406883aa808f01ec0038b1315ea294c0288acd00722a9c0c684610dbe000c2a5803b06e60ddc23b83a51a5e2a0400681ad1d322c7c58d8afb070e024c57f40399a3a000a003c003061e01ec113809f1d1a09aa001c003000e01d41bb837101b1001e05680c4800701dc0238aff06ee0dcc57d8b1f000e01f40018a8100720254070819d016e1acc3738007031a035a070cb1506e60dc4019407d962a0dcc1b8803300fa05da03bc07704da011c767826e80ef09b402380030521011e03b804706ee0dc413780ad00ea0366167807b044e07c41b880010131011e03b8aa7000e2b3459a89ed095a2cbc22e80470c9e2caa06bc4b9159901de0c6800301ae2b3403a80071db201dc1e783c914a61c1c58d407781ae0a2c57f80031502001c566854d031a00e411186e70d66059c0ce83ef0e5a2c8c22e80031502001c1738b2f072601dc59540d781ae00040c440d7800601d41b88377059d0316001826e817b172c6be40b98b461e845bf4099813234dc39440ab85560abc4cb89e5053a23ba054c00f027900a61c58028814f064416c40a387c20bfa00bc05d002d02862ab84c4812f020405d82bb0809024604080bb00ba1a44123861d09d208a421481071b7e002c23e84d1089207cc135408f86c2023a040c05d0101023e02e80c10103005c148407f80ba173a036c0b916c1005e036820b002e0a3400a8ed680db005c0368ef100fd01b6036801680ff391c086406d851a00546b240618476159a00bc2c900c20054354828d002a242c552806100da0a2c10d82eb05e2049400b827f059604cc293869100fe003406c853680ff11cc259401785160184146801500da397c2be8afb050e005c06b890b01ee03ac0af840900fe09ac2a3407f848a140412f406d851a01b403ac0150ef101b603684870906002c68b406d8afa086c0368513095d01b6146857d0c2a12cc74585ac80c3005416486410c6e0a343bc857d04361964094404f809e273a02ac3910015013e027835500aa163c70889fd03c20834030840b0b9e167c203806b8aae00042b640619c2208344fb86870a560c3c4fb89170d2e22ec74d89ad12ce1e5a02ac04f11be0d544fc80551b2227dc2ee843504021a340358061015a0a3439c837d1319018626a8d9113ee0184036894306be08144fe84d713e901b626a8d9113ee138427184d913e227f44fa86931b6218740ee8e210ca501ae6c889f70d1a0804750876b0ede1dfc3c285b5131a0d2c3848f13138e250c46e89fc80cf120c6ac4061839605a44a1405580160e7468e8dbf009e0d546c582910bba10d42be8591029a250c2418168809f0d5401fc05d0412360434c83fb001603fc6df867e807b1ac44f0402b84960b1a00fc3f31d6100262bd84bd135619ec00f86190c8e170c33240018b7e16ec00080ad00560fb402e8009051e006c14085428013121c0de400180560fb42e0805d0036000424380090cf219d403d8227095e00f401f826b05ca013c24e85e30a85013e0518371139d00fe4e28679090e2604021842d02aa0fc40df84eb04e100f603d82270cf2017416b88d309e60f5a004c5bb0b7e006c00485db0a85002600d85430056000424384af0b7616fc0158001090e07342b2801b084e00f427d801b0aca00ac00085bb0b7e) (q (ReplayFast.packedGroup 6 0x1a600184a680a3000c2f7404f80061032025c0030dd9011e00186068083000c2cd403d8006165201dc479092900e6001868f0c3a181a01ac5d30be500ce0fe85b8804f24240378960804301fc19b401d83fe07dc4a440178d46106432f400d802e08b4013801d009a279401080330a3600340f689e3006a1a0c48489cf0616018201ac02700a2007402689e513c61a0c00b8021139e0184484400d804e005c0198e4713ae141c006801d009a0d444e08d37054a00ec01e8593006a0c6c4d0403593c60c3c37a89e4806700341328267008d008606d818a803b00d401389a1004e008402e801d008200e401e800d002e186c11b86d10b2600cc38a89e306d627944eb89db0c2e141c2fa877a8067008400b800d046e1b4433b8ab104da00e40138033127e060419482b906360c1a01cc021004e003400b8039046e2ac413c89c0807300d4010800d002e00e44ce4041806a009c00680170096268201ac027006a242201cc34d007100d61b6802100ba009c00e803d002e24fc4f2804113c6089c2fb8e4715621b444eb826d04f2164c28386cf138100ce0108027001a005c19e8039006500760108027002e00d400e822712120106179805d008100d60138017001a008400e823713410086013800d006a008418d89a1004e00d448489e111ae278c011804e80c3278c46b84c91341014618d800c80970c6c3244027802e003418f8415004d00e606d822d007101064f089a116be278a01dc08f004300840068017004f2ec41aa812f06f9008600b8021008e0d8401d85a504fa038c013403b80760082013ce970521008646b89e11212003400b80210c3619244eb89db139e1cdc4f1402192121ebc48489a1009624240ac836d10c224fc0fe800d049600845e48a5b00821c3c363802702ea06040d089c1069a2fd2020c00d04d6089c4848e7313c5009e0fe86c703b605d406480cb027204dc1084021921205641b68861127e07f4006824b002e00840ba8135027204dc028802713820604030826d04f6010403680750e2e1c64386806903b501d60c0832d0652171c4f2406d81da03240658211184101a600b85070cc2042c4eb4061830207f400b8dcb082e275c28380cf0d421ad43d380f9015a069c1488363007a23744f24051869a09e406f804105210086484815906da24fc0fe80170d861b14385871300c2008413c8051054100860ac836d002e009c4e0818100421b4c06381d3054a196c6f34021802e141c32e802113ad018633985ab13ae141c06786d302fe060475489c080a3099c006404b80e2273a023c00d002e00d4030826b001900ee0268590806b000400640218f6e372a006c56f0042005c2d0800d006a1a5c01d896f11ea22ec1aa895b0fca089c537403b806a105400680170b8200ec77e85851cb500d601a8017001a258401d85c107bd00ee02e803a806b258402e800d006a00ee2e7810d0b3a022c088403585e601744e7800d13be005c0108dcb04da09e44e080a31986163c02e89e50bce185c34588d71212106c4958a85131205f406187b90ed2074401a8713017a0cba006c017001a1674723400d808e00ec4b2804b1d1a0e840068f01064203ea025c01712ca00ec4e782c70095011e1638047002e259401d89cf00973c0c2e0859d0241011e00b822d0b42162c34a842b1e12163c0238323073a15b425582fd1b2600b423b81e70999011e00b89650b4208b44e082791bbe0a840f381e103da011c4b289c1002e168413c849b0541011e12080470c461422023c24102e20c0c14d403b92ca2582010c03b0b1e008201dc973089a28c400b88ed055e28b44f1896506962f8c5148e4f139a25340fd8687007603cc3d8403b929a27347038a30804328b44b982af13c6397c4764017802e163c01040178076005c010805d11de265c1548974802f005c01080471236008402e801712ca23a44b782a91321011e00b802100ba1444343803b17c622ec0fd8355008e012c0288069016a1db41ae88b9055224d2034c02100ba233c154897a80a3008402e88fd055222d2025c687125e23d44ad826306b9011e010805d11da25cc1548994807700ec00b80210d2e37da010c0170042011c47582d112e2012c51783551d36259418f890d145a1a04334866703f6248c513894b06ba1db46e181791396387c4db404b808e008447582d112e22ec400b40478042005c02388cb055e255c0258bb1132d012e023802111960abc4ab801706aa3a6c4b2831f121a265433488fd13220dec49a835d083e077c3b483c50e2625ec10183090faa25fa023c01706aa008415682ab1186011c45c80171b1623a445a88ed1d362ec418f866911de0dec034835d03be233c3b4830904061c4c15c8a5d11a9011e48680168043005c73a80510042005c163804b008e0d6c0dc405180ea005c0368e5f00a201dc1aa8e4d1b020c3c18c868100f602ac517407b80f60aac4c8899512f6138c2b8407b945a26dc1128a2680ef01d400b806d1cbe01444ba897112de39344b9831900d2256a03ac965002d01b673a801680d306543b6879b0d122dfa010c02100760202010c017004239d4025c0c1008f04b44974021802e0674010803b07f636046c5868109fa011c18f804b00d21efc2b44069802e0fec18f8051058e0c641878d8b05de0ae46d4806912ea25cc4ad871112dd) (ReplayFast.packedGroup 6 0xe72014c06b17d9009604889e0803310d40024011870601745724007801a00160088d1d198a001c0158bed000a092c314400780620044003847514b214d456e8e9900c60142008c02b000a020400c8c4718fe00141258cc509721b9c396808f000a000400382e302ba014a003c007000a092c0088cc51dea0c12008c01119a200c423c839c8023004400cc2dd006100460038c47199e11bc3e94007800a00ac000800719a20b943a2400798fe3474662803108f6333c002824b005611ac0038265095e3284249849d005d001601882dd0062001422e801100323344662847108d6311c66785d30ade36d425f806e8033007c01a8751007215ba008c0310052001422e8019002200940938161188e013c6978cc51dea11c4668811d00e900be6658cc517da0ed2014c74b0009006624e8e990032174c6d74007806200ac003809517d9001e662802b18fe095c37b4005805600146238d1d198a00c463f800717da3042003c5d314b1001601b802b17de0014018809308ee0e942ce810f0222001c2de4005806200ac5f7802f00761af40a08119196e178410e8117000a00a401e88f70bc2087408882570ab20bec16a83e905a636a41428282807b31fc018802b08ee11d46628bed199e1bdc0d4803c8053155c24e8e7907d2116c03c83db005100f612b82d5198100ee395803118fe00ec66884790baa00f4370856f0be6004400f80390ea100f60158cc5011208fa01dcc7f0dca00ac01e8460806300ec0188cd1091a122402b4031807600ac0188c7f0086122c0268c46808700c402140578106311a021c02b17de31fc02b8cbf198a12e477e811080631b9c396803b08ba00ac5f78c7f0062152c021839b1989010e2a5802b17de00c4372877d0dce1afc36f874f199a172401d845d0916120c6238341199d00ee666802b17de00ec66885c918fe00c42a58043188e046c23480590dbe1b9c372874f0d7e1df421f8143181a12d40ce84dd0c5a13ec66740598086311c63f803b19a200ac026c06708c1010e01d8ccd19a2347466284650fa500ee01d8cbf199a00ac63f82570086311c68e8cc505be32dc25c86df022a0b0417a805f1941010e0158c7f007604d41ce808c807700ec66682e5188e119c03e403b8056019c182807c80573a3401d802b188d00ee00a8043010e055c163809718fe010c00c8155009a0164667824b198a0fbc22f846b0002333401d8cd0812f11742458cc5058e092c1824059890e016204ac32b052a095a049cbed1dc9020e0158083011300dc5f64083999a00ac6628c7f08ce1bdc033c24b007b1674088402b80560b1c6628ccd08ce092c195402b803604d4015801f010611e42a98555020a014c2b7804d176200f46678ef508422502015c02b18fe33142238cbf052a332c09a84b9003e1b7c29a85590dd632840338357196e0bcc044408f9a9e3342040c0010e89019e17a8cc509721b7c375811506ae0b0466582951999017e2ac801e808f364c023404b808e007a009c05f139d003e2e0862b0742004c03384ed073a1704004800f1b7e149c2ac85550c0a012c0408ed50bae10d2033c5c11ddd0116022805d011e008403389cf11ae10444eb408f808a120c23b80370b3e0e3c203808f03ce133c33881ed006e219a047c037008a167c20388c9014a013e299801e808b011404785dc808b023c6df8477090600dc0108e610a6219dc33586731d1a0e84022800f099e013a047c483006e019c0498a090cd614c404786ab139d024e033808f139e024620e88d6811f019c4f04069812200042ce8dc91b7e39a42e0858f0b7e15b41f68d1d07420b74023855505220bbc0078331011e382c0348d3703ce0dfa048c0910ade159c2ac8e8d04d60c7c032409180ba0054045c56f0ace1564045408f9cb6100a03dc0d31ab1016e0ad81fd00e2024200ec93f012624ec4a1894d00f622e402e894b00b623c400e8699063a15ba03dc94d00f60c3c02d808f0ee62522047c94d00f6016c18780931276250c006868b0402106c4958a6911e21dbc0f08071062e1adc07e892f019a0e6449a407b92862534006808f12921a2c20d892b00f623c2047c08f012723c44a1894d062a0564049894912ca24fa049c94d0a221a2c542801d117201744a5409188220402047cdd1127500760068949003a005a02dc94b12860c3c1c1800d129223c400e8317062a1a8c497893b0b2e1e1c49a405980b2016c028408d997e2fbc6238cc501363332045c6a904d502260988bce8107111c03fc001011101f61ce8cc480a734ec1158eef00e9000e0018e86807b191431d803c806f155c00f4009801218aa001c00300fd007e2b680010acd000e00185c11d9200247604003801a007c03e8a83159e152c01b8053165a0fb458c848f071a1b7c37387050e5a0e541cd8b2108ba11940018b2880a7327c58c839d1a3a1174554855f0ecd007e03e828d001a0e345808acf0106041c52a80310eca1b7c34e870507b22c8400f8b1d1b7e014c58c4083801a2b3c147838d051a2c040418dbf086a2c6424786df0e0a0f645908ac704521992041c5c100ff00341c640538a0e141402983cb076501f60068b3080f701c40fe876d0ede1b1435b817b03ae00ca03bc9d9053a263a004c64d02ba01da001c003001101de001814480eb000c0a7406f800602ba036c0030985))) (q (ReplayFast.packedGroup 5 0xe00089e513c200344f1800513b6273c15989d700121a0c2fa80150b6e1e0400189c11c5a004a00ac00d13c600144ed82b313ae165c4c1861b003a003a002c005000200144e78009002900164e7800f000a278400489e31986006a00ac9e113c6003c00a8017001a273c009801f061e192200dc017001a007c4e74015802a00044f089a1002e273c01789e2802b26843d18321001e056400b81fd003605ec361870b139e0b1c4f180231ce2278411383d68017005c4ef89cf13c6106c604876f0d6e1db43af868b04020034007802100e2005401986a5061e1ebc06380cd13ae260c1cc86490b56002c52b87b48043003c00b89df0402003400d89cf0836278c6618014803f1a2400f878b0f42183a00fc6b90d9200cc0eb8e528037009c00b400792ca001400d800b000d0026004802480270024009401d8012018200dc0090bb900660048432802f002446b401595a21dbc35b8016801710d4004c01500ba022c004800580fe0014000800b0032006c00e806508c601ea00ec0550037006400d820d06aa384200dc01b00321a542e0806b0b3a00742c7828b051e0b8c3c6832108a21dd400f81df1bf5006e00c869500363b8c2e0806b0b3a174c223858f0b160c840148075003e008415e84510056058c0a3401f8096007c0238579057e00b2015c3210332008415e845109f6058c23940298642163c7158dfb03ba077c162854900d2273c3198121125900863e58320803315bc2e0802080170174002c005001500464f889d9003200a400888e68053003c014898f005628540848a16805300ac50a80290f0e26c450b802f8046003a00cc02b142a003450984190032284c00781ff0056285400680770b2e1a8c50b402b800200a62b7802912da285c4f8802b142625944ec402b80ba239c039800d0d1608040588517018e03343b6898f0de234dc1138261062e003a014c56f0816003400282c7005227c2010c01b0002174c0108037066607842cf806b003a010403688c90962131c02440218042001a00ec555003d005e7228e62801f242400789210056248c01789270d0a005c01a801d006229243b78785053a39d447e8d6b11e900c60078921005600c44914035802e0d6c01f4017801e24840158923116a005c1a58034802f003c0158441124200bc4938907002e070c00e4017801e248445a82010056248c00689250e120c3c00b40398c361eca01ac47f11f900c620c8916805f00bc4844017802e245a017c359005600346c28d8b08820062015c90906aa249400789211212017445a802b063e0c6447a8901010a245a015c52b1211003e4b28908800b003c0068005008a) (q (ReplayFast.packedGroup 2 0x125c4f0868301650006006800113c2000c3b08785139e00242d940038006002c00289db001e278c24c84370022073c3da83a70002278400b800d139e004c02d802313ae268407385ab0e7611541534011801e278c00089e10016000c00b800d03ba00540088deb139e004c20580190072007a00ac0050e95) (ReplayFast.packedGroup 0 0xe003c4f18017000a276c00089611002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22553 : (runProg 6 (evenMask 217) (s22553,get4 s22553 0) p22553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4551 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h86 h88 h90 h100 h102 h108 h116 h118 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u118 (R u116 (R u113 Z2568 113) 116) 118)
  have u52 := (R u116 Z2647 116)
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s22553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4156 u38 38) u102 102),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R (R Z5789 u38 38) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2024,Z6838,Z2024,Z2024⟩,(R u127 Z3062 127)⟩,⟨⟨Z173,(R (R Z4608 u38 38) u102 102),Z173,Z173⟩,⟨(R u86 Z1058 86),(R Z6046 u88 88),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2172,(R (R Z7209 u82 82) u88 88),Z2172,Z2172⟩,Z3264⟩,⟨⟨Z383,(R (R (R Z4982 u38 38) u76 76) u102 102),Z383,Z383⟩,⟨Z1375,(R Z6295 u88 88),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7750,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3555⟩,⟨⟨(R u15 Z621 15),Z5447,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1656 u88 88),Z6578,(R Z1656 u88 88),(R Z1656 u88 88)⟩,(R u113 Z2739 113),Z3826⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4244,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R Z5807 u38 38) u102 102),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R Z2051 u38 38),(R Z6905 u82 82),(R Z2051 u38 38),(R Z2051 u38 38)⟩,(R u127 Z3162 127)⟩,⟨⟨(R u65 Z227 65),(R Z4704 u124 124),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1177 u88 88),(R Z6102 u82 82),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2219 108),(R Z7313 u88 88),(R u108 Z2219 108),(R u108 Z2219 108)⟩,Z3325⟩,⟨⟨(R u65 Z434 65),(R (R (R Z5025 u38 38) u76 76) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1445 u76 76) u124 124),(R Z6371 u88 88),(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,Z2504,Z3613⟩,⟨⟨Z677,(R (R (R Z5599 u32 32) u38 38) u102 102),Z677,Z677⟩,⟨(R (R (R Z1761 u100 100) u102 102) u114 114),Z6713,(R (R (R Z1761 u100 100) u102 102) u114 114),(R (R (R Z1761 u100 100) u102 102) u114 114)⟩,(R u127 Z2841 127),Z3864⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4440,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,Z5915,Z961,Z961⟩,⟨Z2109,(R Z7047 u82 82),Z2109,Z2109⟩,(R u118 Z3214 118)⟩,⟨⟨(R u86 Z287 86),(R Z4774 u100 100),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R Z1259 u26 26),Z6155,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2329,(R Z7515 u88 88),Z2329,Z2329⟩,Z3420⟩,⟨⟨(R Z483 u26 26),(R Z5141 u32 32),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),Z6446,(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,(R u113 Z2537 113),Z3683⟩,⟨⟨Z717,(R (R (R Z5654 u32 32) u38 38) u102 102),Z717,Z717⟩,⟨(R Z1812 u100 100),Z6747,(R Z1812 u100 100),(R Z1812 u100 100)⟩,(R u118 (R u116 Z2897 116) 118),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4519 u32 32) u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z995 u52 52),Z5991,(R Z995 u52 52),(R Z995 u52 52)⟩,⟨Z2142,Z7133,Z2142,Z2142⟩,(R u63 Z3242 63)⟩,⟨⟨(R u79 Z341 79),(R Z4861 u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1326 90),(R Z6210 u82 82),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2361,Z7604,Z2361,Z2361⟩,Z3489⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5259 u32 32) u38 38) u102 102),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z6502,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,(R u113 Z2635 113),Z3721⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5722 u32 32) u38 38) u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),Z6775,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u113 Z2958 113),(R Z4076 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4176,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z792 79),(R (R Z5793 u38 38) u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2029,Z6852,Z2029,Z2029⟩,(R (R Z3092 u44 44) u52 52)⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R (R (R Z4616 u38 38) u102 102) u124 124),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u86 Z1110 86),Z6058,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R u108 Z2176 108),(R Z7229 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,(R u63 Z3269 63)⟩,⟨⟨Z394,(R (R (R (R Z5003 u32 32) u38 38) u76 76) u102 102),Z394,Z394⟩,⟨Z1390,Z6326,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7765,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3561⟩,⟨⟨(R u79 Z645 79),(R (R Z5462 u32 32) u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6599,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u118 Z2781 118),Z3831⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4324,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z922,(R (R (R Z5812 u38 38) u102 102) u124 124),Z922,Z922⟩,⟨Z2065,Z6961,Z2065,Z2065⟩,(R u127 Z3166 127)⟩,⟨⟨(R u65 Z238 65),Z4720,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1188,(R Z6115 u88 88),Z1188,Z1188⟩,⟨Z2241,Z7336,Z2241,Z2241⟩,Z3359⟩,⟨⟨(R u65 Z446 65),(R Z5048 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1468,(R Z6379 u88 88),Z1468,Z1468⟩,(R u49 Z2512 49),Z3635⟩,⟨⟨Z690,(R (R Z5606 u32 32) u124 124),Z690,Z690⟩,⟨Z1770,Z6725,Z1770,Z1770⟩,(R u127 Z2850 127),Z3874⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4460,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z969,Z5954,Z969,Z969⟩,⟨Z2115,(R Z7089 u88 88),Z2115,Z2115⟩,(R u118 Z3218 118)⟩,⟨⟨(R u15 Z302 15),(R Z4802 u32 32),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1267 90),(R Z6174 u82 82),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2339,(R Z7530 u88 88),Z2339,Z2339⟩,Z3439⟩,⟨⟨Z492,(R (R Z5161 u38 38) u102 102),Z492,Z492⟩,⟨(R u90 Z1527 90),Z6455,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u49 Z2549 49),Z3691⟩,⟨⟨Z721,(R (R Z5676 u38 38) u102 102),Z721,Z721⟩,⟨Z1819,(R Z6752 u82 82),Z1819,Z1819⟩,(R u49 Z2920 49),(R (R Z4016 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4551 u32 32),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u116 Z1016 116),Z6006,(R u116 Z1016 116),(R u116 Z1016 116)⟩,⟨Z2146,Z7162,Z2146,Z2146⟩,(R u127 Z3249 127)⟩,⟨⟨Z353,(R (R Z4872 u38 38) u102 102),Z353,Z353⟩,⟨(R u90 (R Z1335 u82 82) 90),Z6234,(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2377,Z7622,Z2377,Z2377⟩,Z3496⟩,⟨⟨(R Z562 u76 76),(R Z5270 u100 100),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1553,Z6530,Z1553,Z1553⟩,(R (R u116 (R Z2695 u114 114) 116) u124 124),Z3758⟩,⟨⟨(R u79 Z749 79),(R Z5747 u32 32),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1983,(R Z6795 u88 88),Z1983,Z1983⟩,(R Z2989 u26 26),(R Z4092 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4196,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5797 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2037,Z6873,Z2037,Z2037⟩,(R (R Z3097 u44 44) u52 52)⟩,⟨⟨(R u1 Z199 1),Z4636,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z6067,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2187,(R Z7250 u82 82),Z2187,Z2187⟩,(R u127 Z3293 127)⟩,⟨⟨(R Z403 u88 88),(R (R Z5009 u32 32) u76 76),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1402,(R Z6350 u88 88),Z1402,Z1402⟩,⟨Z2454,Z7829,Z2454,Z2454⟩,Z3579⟩,⟨⟨(R u79 Z656 79),(R (R Z5477 u38 38) u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6639,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u118 (R (R Z2800 u102 102) u114 114) 118),Z3848⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4356,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z939,(R (R (R Z5816 u38 38) u102 102) u124 124),Z939,Z939⟩,⟨(R (R Z2078 u100 100) u102 102),Z6995,(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,Z3200⟩,⟨⟨(R Z268 u22 22),(R Z4733 u76 76),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1203 u22 22) u32 32),Z6126,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),Z7427,(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2293 u76 76) u100 100) 108) u124 124)⟩,Z3376⟩,⟨⟨(R u65 Z452 65),Z5090,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1491,(R Z6399 u88 88),Z1491,Z1491⟩,(R u49 Z2524 49),Z3642⟩,⟨⟨Z695,(R (R Z5618 u38 38) u102 102),Z695,Z695⟩,⟨Z1786,(R Z6734 u88 88),Z1786,Z1786⟩,(R (R Z2880 u52 52) u54 54),Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4484,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z973,Z5966,Z973,Z973⟩,⟨Z2122,Z7106,Z2122,Z2122⟩,(R u118 Z3223 118)⟩,⟨⟨(R u15 Z314 15),Z4833,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1280,(R Z6182 u82 82),Z1280,Z1280⟩,⟨Z2345,(R Z7551 u88 88),Z2345,Z2345⟩,Z3458⟩,⟨⟨(R u90 Z504 90),Z5210,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u86 Z1534 86),Z6466,(R u86 Z1534 86),(R u86 Z1534 86)⟩,(R u49 Z2610 49),Z3699⟩,⟨⟨(R u15 Z731 15),(R (R Z5710 u32 32) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z6757 u82 82),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,(R u113 Z2940 113),Z4036⟩⟩,⟨⟨⟨Z159,(R Z4574 u100 100),Z159,Z159⟩,⟨(R Z1044 u22 22),Z6015,(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2156,(R Z7178 u82 82),Z2156,Z2156⟩,(R u127 Z3253 127)⟩,⟨⟨Z366,(R (R (R Z4912 u38 38) u76 76) u102 102),Z366,Z366⟩,⟨(R u90 (R Z1340 u82 82) 90),Z6250,(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2384,Z7653,Z2384,Z2384⟩,Z3510⟩,⟨⟨Z577,(R (R Z5282 u38 38) u102 102),Z577,Z577⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6542,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,Z2700,Z3762⟩,⟨⟨(R u79 Z754 79),(R (R (R Z5754 u38 38) u100 100) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2002,(R Z6802 u88 88),Z2002,Z2002⟩,(R u90 Z3010 90),(R Z4108 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5802 u38 38) u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2047,Z6894,Z2047,Z2047⟩,(R u127 Z3151 127)⟩,⟨⟨(R u1 Z213 1),Z4680,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1136,Z6086,Z1136,Z1136⟩,⟨(R Z2212 u44 44),(R Z7274 u82 82),(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u1 Z414 1),(R (R Z5014 u76 76) u100 100),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1421 90),(R Z6363 u88 88),(R u90 Z1421 90),(R u90 Z1421 90)⟩,(R u108 Z2491 108),Z3595⟩,⟨⟨(R u79 Z660 79),Z5493,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1736,Z6670,Z1736,Z1736⟩,(R u63 Z2826 63),Z3859⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4428 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z949,Z5891,Z949,Z949⟩,⟨Z2104,Z7026,Z2104,Z2104⟩,Z3209⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z4759 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1235,Z6142,Z1235,Z1235⟩,⟨Z2313,(R Z7500 u88 88),Z2313,Z2313⟩,Z3399⟩,⟨⟨Z470,(R Z5116 u32 32),Z470,Z470⟩,⟨Z1497,Z6414,Z1497,Z1497⟩,(R u113 Z2533 113),Z3654⟩,⟨⟨Z713,(R (R (R Z5623 u38 38) u102 102) u124 124),Z713,Z713⟩,⟨Z1808,Z6740,Z1808,Z1808⟩,(R (R Z2885 u52 52) u54 54),Z3885⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4504,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z981,Z5982,Z981,Z981⟩,⟨Z2134,Z7122,Z2134,Z2134⟩,(R u63 Z3235 63)⟩,⟨⟨(R u79 Z331 79),(R Z4852 u32 32),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1318 90),(R Z6195 u82 82),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2352,Z7587,Z2352,Z2352⟩,Z3464⟩,⟨⟨(R u15 Z518 15),(R Z5236 u32 32),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1539 90),Z6491,(R u90 Z1539 90),(R u90 Z1539 90)⟩,(R u116 (R u113 Z2624 113) 116),Z3706⟩,⟨⟨(R u15 Z737 15),(R (R (R Z5718 u32 32) u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1897,Z6767,Z1897,Z1897⟩,(R u113 Z2952 113),(R Z4052 u76 76)⟩⟩,⟨⟨⟨Z164,(R (R Z4600 u38 38) u102 102),Z164,Z164⟩,⟨(R u86 Z1051 86),Z6031,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u108 Z2165 108),(R (R Z7203 u82 82) u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,(R u127 Z3259 127)⟩,⟨⟨Z375,(R Z4932 u76 76),Z375,Z375⟩,⟨Z1366,Z6278,Z1366,Z1366⟩,⟨(R Z2398 u102 102),Z7690,(R Z2398 u102 102),(R Z2398 u102 102)⟩,Z3522⟩,⟨⟨(R Z588 u44 44),(R Z5432 u32 32),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1644,Z6555,Z1644,Z1644⟩,(R u118 (R u113 Z2731 113) 118),Z3771⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5758 u38 38) u100 100) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2015,Z6829,Z2015,Z2015⟩,(R u63 Z3037 63),Z4124⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4160,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R (R Z5790 u38 38) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2025,Z6842,Z2025,Z2025⟩,(R u127 Z3063 127)⟩,⟨⟨Z179,(R (R Z4610 u38 38) u102 102),Z179,Z179⟩,⟨Z1063,(R Z6047 u88 88),Z1063,Z1063⟩,⟨(R u108 Z2173 108),(R (R Z7214 u82 82) u88 88),(R u108 Z2173 108),(R u108 Z2173 108)⟩,(R u63 Z3265 63)⟩,⟨⟨Z386,(R Z4986 u76 76),Z386,Z386⟩,⟨Z1382,Z6306,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7753,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3557⟩,⟨⟨(R u15 Z622 15),(R (R (R Z5455 u32 32) u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1657 u88 88),Z6579,(R Z1657 u88 88),(R Z1657 u88 88)⟩,(R u113 Z2743 113),Z3828⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4248 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z887 u22 22),(R (R (R Z5809 u38 38) u102 102) u124 124),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z2052 u38 38),(R Z6907 u82 82),(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u127 Z3163 127)⟩,⟨⟨(R u65 Z232 65),Z4708,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1179 u88 88),Z6106,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2223 108),Z7331,(R u108 Z2223 108),(R u108 Z2223 108)⟩,Z3352⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5026 u38 38) u76 76) u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z6374 u88 88),Z1447,Z1447⟩,(R u49 Z2509 49),Z3620⟩,⟨⟨Z682,(R Z5601 u32 32),Z682,Z682⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z6714 u82 82),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,(R u127 Z2846 127),Z3866⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4448,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z965,Z5931,Z965,Z965⟩,⟨Z2110,(R Z7049 u82 82),Z2110,Z2110⟩,Z3215⟩,⟨⟨(R u86 Z290 86),(R (R Z4775 u38 38) u102 102),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1260 u26 26),Z6166,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2330,(R Z7522 u88 88),Z2330,Z2330⟩,Z3432⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5148 u38 38) u100 100) u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),Z6447,(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,(R u113 Z2538 113),Z3684⟩,⟨⟨Z718,(R Z5656 u32 32),Z718,Z718⟩,⟨(R Z1813 u100 100),(R Z6748 u82 82),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R u118 Z2899 118),Z3992⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4520 u32 32) u38 38) u102 102),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1004,Z5994,Z1004,Z1004⟩,⟨Z2143,Z7136,Z2143,Z2143⟩,(R u63 Z3245 63)⟩,⟨⟨(R u79 Z343 79),(R Z4863 u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1327 90),(R Z6218 u82 82),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2364,Z7611,Z2364,Z2364⟩,Z3491⟩,⟨⟨(R u79 Z555 79),(R (R Z5266 u32 32) u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z6506,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,(R u113 Z2636 113),Z3737⟩,⟨⟨(R u79 Z745 79),(R (R (R (R Z5723 u32 32) u38 38) u102 102) u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),Z6778,(R Z1920 u102 102),(R Z1920 u102 102)⟩,Z2961,(R (R Z4080 u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4180,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z793 79),(R (R (R Z5794 u38 38) u102 102) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2030,Z6855,Z2030,Z2030⟩,(R Z3094 u44 44)⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z4620 u38 38) u102 102),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1111 86) 118),Z6062,(R u118 (R u86 Z1111 86) 118),(R u118 (R u86 Z1111 86) 118)⟩,⟨(R u108 Z2177 108),(R Z7231 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,(R u63 Z3270 63)⟩,⟨⟨(R Z400 u88 88),(R (R Z5005 u32 32) u76 76),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1392,Z6334,Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7778,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3572⟩,⟨⟨(R u79 Z646 79),(R Z5463 u32 32),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6630,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u118 (R u86 Z2783 86) 118),Z3832⟩⟩,⟨⟨⟨Z35,(R (R Z4336 u38 38) u102 102),Z35,Z35⟩,⟨Z934,(R (R Z5813 u38 38) u102 102),Z934,Z934⟩,⟨Z2066,Z6970,Z2066,Z2066⟩,Z3175⟩,⟨⟨(R u65 Z239 65),(R Z4724 u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1189,Z6118,Z1189,Z1189⟩,⟨(R u108 Z2269 108),Z7379,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3372⟩,⟨⟨(R u65 Z447 65),(R Z5053 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,(R Z6386 u88 88),Z1470,Z1470⟩,(R u49 Z2514 49),Z3637⟩,⟨⟨Z691,(R Z5607 u32 32),Z691,Z691⟩,⟨Z1773,Z6727,Z1773,Z1773⟩,(R u127 Z2852 127),Z3875⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4464 u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z970,Z5955,Z970,Z970⟩,⟨Z2116,(R Z7094 u88 88),Z2116,Z2116⟩,(R u118 Z3220 118)⟩,⟨⟨(R u15 Z305 15),(R (R Z4804 u38 38) u102 102),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1268 90),(R (R Z6177 u82 82) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2342,(R Z7532 u88 88),Z2342,Z2342⟩,Z3451⟩,⟨⟨(R u90 Z495 90),(R (R Z5162 u38 38) u102 102),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u86 Z1528 86),Z6458,(R u86 Z1528 86),(R u86 Z1528 86)⟩,(R u49 Z2550 49),Z3694⟩,⟨⟨Z722,(R (R Z5677 u38 38) u102 102),Z722,Z722⟩,⟨Z1822,(R Z6754 u82 82),Z1822,Z1822⟩,(R u49 Z2921 49),Z4028⟩⟩,⟨⟨⟨Z139,(R (R (R Z4554 u38 38) u100 100) u102 102),Z139,Z139⟩,⟨(R (R Z1017 u82 82) u88 88),Z6007,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2153,Z7169,Z2153,Z2153⟩,(R u127 Z3250 127)⟩,⟨⟨Z354,(R (R Z4873 u38 38) u102 102),Z354,Z354⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z6238 u88 88),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2378,Z7629,Z2378,Z2378⟩,Z3498⟩,⟨⟨Z567,(R Z5272 u100 100),Z567,Z567⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6534,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u116 (R (R Z2696 u100 100) u114 114) 116),Z3759⟩,⟨⟨(R u79 Z750 79),(R (R Z5750 u32 32) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1989,(R Z6796 u88 88),Z1989,Z1989⟩,(R Z2990 u26 26),(R Z4098 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4204,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5798 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2038,Z6880,Z2038,Z2038⟩,Z3124⟩,⟨⟨(R u1 Z200 1),Z4640,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1130,Z6070,Z1130,Z1130⟩,⟨Z2189,(R Z7251 u82 82),Z2189,Z2189⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z404 u88 88),(R (R (R Z5010 u32 32) u76 76) u124 124),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1403,(R Z6354 u88 88),Z1403,Z1403⟩,⟨(R Z2477 u44 44),Z7839,(R Z2477 u44 44),(R Z2477 u44 44)⟩,Z3589⟩,⟨⟨(R u79 Z657 79),(R (R Z5478 u38 38) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6650,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z2806,Z3849⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4360,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z5875,Z940,Z940⟩,⟨(R (R Z2079 u100 100) u102 102),Z7000,(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,(R Z3201 u54 54)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4740 u32 32) u76 76),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R Z1204 u22 22) u32 32),Z6130,(R (R Z1204 u22 22) u32 32),(R (R Z1204 u22 22) u32 32)⟩,⟨(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),Z7470,(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2294 u76 76) u100 100) 108) u124 124)⟩,Z3378⟩,⟨⟨Z455,(R Z5091 u32 32),Z455,Z455⟩,⟨Z1492,Z6402,Z1492,Z1492⟩,(R u113 Z2530 113),Z3645⟩,⟨⟨Z704,(R (R Z5620 u38 38) u102 102),Z704,Z704⟩,⟨Z1787,Z6737,Z1787,Z1787⟩,(R (R Z2882 u52 52) u54 54),Z3880⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4492,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z975,(R Z5974 u88 88),Z975,Z975⟩,⟨Z2125,Z7119,Z2125,Z2125⟩,Z3226⟩,⟨⟨(R u15 Z317 15),(R Z4838 u32 32),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1287,(R Z6186 u82 82),Z1287,Z1287⟩,⟨Z2347,(R Z7556 u88 88),Z2347,Z2347⟩,Z3460⟩,⟨⟨(R u90 Z505 90),(R Z5211 u32 32),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u86 Z1535 86),Z6470,(R u86 Z1535 86),(R u86 Z1535 86)⟩,(R u116 (R u113 Z2621 113) 116),Z3701⟩,⟨⟨(R u15 Z732 15),(R (R Z5712 u32 32) u100 100),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1893 u38 38),(R Z6760 u82 82),(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u113 Z2943 113),Z4040⟩⟩,⟨⟨⟨Z160,(R Z4576 u100 100),Z160,Z160⟩,⟨(R Z1045 u22 22),Z6026,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2157 u44 44),(R Z7181 u82 82),(R Z2157 u44 44),(R Z2157 u44 44)⟩,(R u127 Z3254 127)⟩,⟨⟨Z369,(R (R Z4926 u32 32) u76 76),Z369,Z369⟩,⟨Z1341,Z6254,Z1341,Z1341⟩,⟨Z2386,Z7660,Z2386,Z2386⟩,Z3517⟩,⟨⟨Z579,(R (R (R Z5283 u38 38) u102 102) u124 124),Z579,Z579⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6546,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u49 Z2719 49),Z3763⟩,⟨⟨(R u79 Z757 79),(R (R (R Z5755 u38 38) u100 100) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2004,Z6817,Z2004,Z2004⟩,(R (R Z3012 u114 114) u124 124),(R Z4112 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4232,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5803 u38 38) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2048,Z6895,Z2048,Z2048⟩,(R u127 Z3152 127)⟩,⟨⟨(R u65 Z221 65),Z4684,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1167,Z6087,Z1167,Z1167⟩,⟨(R Z2214 u44 44),(R Z7279 u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3317⟩,⟨⟨(R u1 Z415 1),(R (R Z5016 u76 76) u100 100),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1422 90),(R Z6366 u88 88),(R u90 Z1422 90),(R u90 Z1422 90)⟩,(R u108 Z2492 108),Z3596⟩,⟨⟨Z669,(R Z5587 u32 32),Z669,Z669⟩,⟨(R Z1737 u38 38),Z6671,(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u127 Z2834 127),Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4432 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z950,(R Z5899 u88 88),Z950,Z950⟩,⟨Z2105,(R (R Z7039 u82 82) u88 88),Z2105,Z2105⟩,Z3210⟩,⟨⟨(R u86 Z276 86),Z4763,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1247,Z6146,Z1247,Z1247⟩,⟨Z2319,(R Z7502 u88 88),Z2319,Z2319⟩,Z3412⟩,⟨⟨Z472,(R (R Z5118 u38 38) u102 102),Z472,Z472⟩,⟨Z1499,Z6422,Z1499,Z1499⟩,(R u113 Z2534 113),Z3661⟩,⟨⟨Z714,(R (R Z5624 u38 38) u102 102),Z714,Z714⟩,⟨Z1809,Z6741,Z1809,Z1809⟩,(R u118 (R u116 Z2886 116) 118),Z3886⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4508 u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z982,Z5983,Z982,Z982⟩,⟨Z2135,Z7124,Z2135,Z2135⟩,(R u63 Z3237 63)⟩,⟨⟨(R u79 Z334 79),(R Z4855 u32 32),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1320 90),(R Z6198 u82 82),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2355,Z7590,Z2355,Z2355⟩,Z3465⟩,⟨⟨(R u15 Z519 15),(R (R Z5238 u38 38) u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u86 Z1540 86),Z6494,(R u86 Z1540 86),(R u86 Z1540 86)⟩,(R u113 Z2632 113),Z3713⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5719 u32 32) u38 38) u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1911,Z6769,Z1911,Z1911⟩,(R u113 Z2953 113),(R Z4056 u76 76)⟩⟩,⟨⟨⟨Z165,(R (R Z4602 u38 38) u102 102),Z165,Z165⟩,⟨(R u86 Z1052 86),(R Z6034 u82 82),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u108 Z2166 108),(R (R Z7205 u82 82) u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,(R u127 Z3260 127)⟩,⟨⟨Z377,(R (R Z4955 u32 32) u76 76),Z377,Z377⟩,⟨Z1369,Z6290,Z1369,Z1369⟩,⟨(R Z2399 u102 102),Z7698,(R Z2399 u102 102),(R Z2399 u102 102)⟩,Z3547⟩,⟨⟨(R Z590 u44 44),(R (R Z5434 u38 38) u102 102),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1653 u88 88),Z6566,(R Z1653 u88 88),(R Z1653 u88 88)⟩,(R u118 (R u113 Z2732 113) 118),Z3774⟩,⟨⟨(R u15 Z762 15),(R (R (R (R Z5759 u38 38) u100 100) u102 102) u124 124),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2016,Z6830,Z2016,Z2016⟩,(R u127 Z3056 127),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4168,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z787 79),(R (R Z5791 u38 38) u102 102),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2027,Z6847,Z2027,Z2027⟩,(R Z3068 u124 124)⟩,⟨⟨(R Z188 u76 76),(R (R Z4612 u38 38) u102 102),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1064,Z6050,Z1064,Z1064⟩,⟨(R u108 Z2174 108),(R Z7226 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,(R u63 Z3266 63)⟩,⟨⟨Z390,(R (R Z4991 u32 32) u76 76),Z390,Z390⟩,⟨Z1388,Z6310,Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),Z7755,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3559⟩,⟨⟨(R u15 Z633 15),(R Z5457 u32 32),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6586,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2744 113),Z3829⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4318,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R Z5810 u38 38) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R Z2054 u38 38),(R Z6910 u82 82),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u127 Z3164 127)⟩,⟨⟨(R u65 Z233 65),Z4712,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1180 u88 88),Z6110,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u108 Z2224 108),Z7333,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3355⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R Z6375 u88 88),Z1452,Z1452⟩,(R u49 Z2510 49),Z3632⟩,⟨⟨Z688,(R Z5603 u32 32),Z688,Z688⟩,⟨(R (R Z1763 u102 102) u114 114),Z6720,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,(R u127 Z2847 127),Z3868⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4452,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z966,Z5939,Z966,Z966⟩,⟨Z2112,(R Z7085 u88 88),Z2112,Z2112⟩,Z3216⟩,⟨⟨(R Z295 u102 102),Z4777,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1262 90),Z6167,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2331,(R Z7524 u88 88),Z2331,Z2331⟩,Z3434⟩,⟨⟨(R Z485 u26 26),(R Z5152 u100 100),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6450,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,(R u113 Z2539 113),Z3686⟩,⟨⟨Z719,(R Z5662 u32 32),Z719,Z719⟩,⟨(R Z1814 u100 100),(R Z6749 u82 82),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2912,Z4000⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4527 u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u116 Z1005 116),Z5995,(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2144,Z7154,Z2144,Z2144⟩,(R u63 Z3247 63)⟩,⟨⟨(R u79 Z344 79),(R (R Z4868 u38 38) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1330 90),(R Z6230 u82 82),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2367,Z7614,Z2367,Z2367⟩,Z3493⟩,⟨⟨(R u79 Z556 79),(R Z5267 u32 32),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1545 90),Z6510,(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u116 Z2680 116),Z3739⟩,⟨⟨(R u79 Z747 79),(R (R (R Z5724 u32 32) u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1922 u102 102),Z6792,(R Z1922 u102 102),(R Z1922 u102 102)⟩,Z2965,(R (R (R Z4086 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4184 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z794 79),(R (R Z5795 u38 38) u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2035,Z6862,Z2035,Z2035⟩,(R (R Z3095 u44 44) u52 52)⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z4628,(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R u118 (R u86 Z1112 86) 118),Z6063,(R u118 (R u86 Z1112 86) 118),(R u118 (R u86 Z1112 86) 118)⟩,⟨(R u108 Z2178 108),(R Z7234 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,(R u63 Z3272 63)⟩,⟨⟨Z401,(R (R Z5007 u32 32) u76 76),Z401,Z401⟩,⟨Z1393,Z6346,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7799,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3575⟩,⟨⟨(R u79 Z647 79),(R (R (R Z5464 u38 38) u100 100) u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6637,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u118 (R u86 Z2788 86) 118),Z3842⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4348,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z935,(R (R (R Z5814 u38 38) u102 102) u124 124),Z935,Z935⟩,⟨Z2076,Z6975,Z2076,Z2076⟩,Z3177⟩,⟨⟨Z247,Z4728,Z247,Z247⟩,⟨Z1192,Z6122,Z1192,Z1192⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),Z7413,(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,Z3373⟩,⟨⟨(R u65 Z449 65),(R Z5062 u32 32),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R Z6387 u88 88),Z1471,Z1471⟩,(R u49 Z2515 49),Z3639⟩,⟨⟨Z693,(R (R (R Z5608 u38 38) u100 100) u102 102),Z693,Z693⟩,⟨Z1782,Z6730,Z1782,Z1782⟩,Z2855,Z3876⟩⟩,⟨⟨⟨(R Z87 u82 82),Z4468,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z971,Z5958,Z971,Z971⟩,⟨Z2119,Z7101,Z2119,Z2119⟩,(R u118 Z3221 118)⟩,⟨⟨(R u15 Z308 15),(R Z4827 u32 32),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1271 90),(R (R Z6178 u82 82) u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2343,(R Z7546 u88 88),Z2343,Z2343⟩,Z3452⟩,⟨⟨(R u90 Z502 90),(R (R (R Z5163 u38 38) u102 102) u124 124),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z6459,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,(R u49 Z2551 49),Z3696⟩,⟨⟨Z723,(R (R (R Z5678 u38 38) u102 102) u124 124),Z723,Z723⟩,⟨Z1825,(R Z6755 u82 82),Z1825,Z1825⟩,(R u49 Z2930 49),Z4032⟩⟩,⟨⟨⟨Z141,(R (R (R Z4556 u38 38) u100 100) u102 102),Z141,Z141⟩,⟨Z1023,Z6013,Z1023,Z1023⟩,⟨Z2154,(R (R Z7174 u82 82) u88 88),Z2154,Z2154⟩,(R u127 Z3251 127)⟩,⟨⟨Z356,(R (R (R Z4874 u38 38) u102 102) u124 124),Z356,Z356⟩,⟨(R u90 (R Z1338 u82 82) 90),Z6242,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2380,Z7645,Z2380,Z2380⟩,Z3500⟩,⟨⟨Z568,(R (R Z5278 u38 38) u102 102),Z568,Z568⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6535,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R (R u116 (R (R Z2697 u100 100) u114 114) 116) u124 124),Z3760⟩,⟨⟨(R u79 Z751 79),(R (R Z5752 u32 32) u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1990,(R Z6797 u88 88),Z1990,Z1990⟩,(R u90 Z2998 90),(R Z4100 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4208,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5799 u38 38) u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2039,(R Z6884 u82 82),Z2039,Z2039⟩,(R u63 Z3127 63)⟩,⟨⟨(R u1 Z201 1),(R Z4644 u124 124),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1132,Z6078,Z1132,Z1132⟩,⟨Z2203,(R Z7253 u82 82),Z2203,Z2203⟩,(R u127 Z3298 127)⟩,⟨⟨(R Z405 u88 88),(R (R Z5011 u32 32) u76 76),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1404,(R Z6358 u88 88),Z1404,Z1404⟩,Z2478,Z3591⟩,⟨⟨(R u79 Z658 79),(R (R (R Z5479 u38 38) u102 102) u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1734 u38 38),Z6658,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u63 Z2814 63),Z3854⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4364 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z5879,Z941,Z941⟩,⟨(R (R Z2082 u100 100) u102 102),Z7008,(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,(R Z3203 u54 54)⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z4742 u38 38) u76 76) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R Z1205 u22 22),Z6131,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2295,(R Z7491 u88 88),Z2295,Z2295⟩,Z3392⟩,⟨⟨Z459,(R (R Z5093 u38 38) u102 102),Z459,Z459⟩,⟨Z1494,Z6406,Z1494,Z1494⟩,(R u113 Z2531 113),Z3649⟩,⟨⟨Z707,(R (R Z5621 u38 38) u102 102),Z707,Z707⟩,⟨Z1789,Z6738,Z1789,Z1789⟩,(R Z2883 u54 54),Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4496,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z976,(R Z5975 u88 88),Z976,Z976⟩,⟨Z2130,Z7120,Z2130,Z2130⟩,(R u63 Z3233 63)⟩,⟨⟨(R u15 Z320 15),(R (R Z4840 u38 38) u102 102),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1315 90),(R Z6190 u82 82),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨Z2348,Z7577,Z2348,Z2348⟩,Z3462⟩,⟨⟨(R Z507 u76 76),(R Z5212 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z6478,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,(R u116 (R u113 Z2622 113) 116),Z3703⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5715 u32 32) u100 100) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1894 u38 38),(R Z6763 u82 82),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u113 Z2946 113),(R Z4044 u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z4592 u38 38) u102 102),Z161,Z161⟩,⟨(R Z1046 u22 22),Z6027,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u108 Z2163 108),(R Z7184 u82 82),(R u108 Z2163 108),(R u108 Z2163 108)⟩,(R u127 Z3256 127)⟩,⟨⟨Z372,(R (R (R Z4928 u38 38) u76 76) u102 102),Z372,Z372⟩,⟨Z1343,Z6262,Z1343,Z1343⟩,⟨Z2390,Z7669,Z2390,Z2390⟩,Z3519⟩,⟨⟨Z586,(R (R Z5284 u38 38) u102 102),Z586,Z586⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6547,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R Z2724 u54 54),Z3764⟩,⟨⟨Z758,(R (R (R Z5756 u38 38) u100 100) u102 102),Z758,Z758⟩,⟨Z2006,Z6818,Z2006,Z2006⟩,(R u63 Z3024 63),(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4236,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5805 u38 38) u102 102) u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2049,Z6900,Z2049,Z2049⟩,(R u127 Z3153 127)⟩,⟨⟨(R u65 Z225 65),Z4692,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1168,Z6098,Z1168,Z1168⟩,⟨(R u108 Z2217 108),(R Z7308 u88 88),(R u108 Z2217 108),(R u108 Z2217 108)⟩,Z3318⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5022 u38 38) u76 76) u102 102),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1425,(R Z6367 u88 88),Z1425,Z1425⟩,(R u108 Z2493 108),Z3602⟩,⟨⟨Z671,(R (R Z5589 u38 38) u102 102),Z671,Z671⟩,⟨(R (R (R Z1759 u100 100) u102 102) u114 114),Z6698,(R (R (R Z1759 u100 100) u102 102) u114 114),(R (R (R Z1759 u100 100) u102 102) u114 114)⟩,(R u127 Z2837 127),Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4434 u38 38) u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z951,Z5903,Z951,Z951⟩,⟨Z2107,(R Z7043 u82 82),Z2107,Z2107⟩,(R u118 Z3211 118)⟩,⟨⟨(R u86 Z281 86),Z4769,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1248,Z6147,Z1248,Z1248⟩,⟨Z2326,(R Z7503 u88 88),Z2326,Z2326⟩,Z3417⟩,⟨⟨(R Z480 u26 26),Z5122,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1500,Z6426,Z1500,Z1500⟩,(R u113 Z2535 113),Z3665⟩,⟨⟨Z715,Z5644,Z715,Z715⟩,⟨Z1810,Z6742,Z1810,Z1810⟩,(R u118 Z2888 118),(R Z3976 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4512,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z984,Z5986,Z984,Z984⟩,⟨Z2136,Z7130,Z2136,Z2136⟩,(R u63 Z3239 63)⟩,⟨⟨(R u79 Z335 79),(R (R Z4857 u32 32) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1321 90),(R Z6202 u82 82),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2358,Z7591,Z2358,Z2358⟩,Z3467⟩,⟨⟨(R u15 Z531 15),Z5242,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u86 Z1541 86),Z6495,(R u86 Z1541 86),(R u86 Z1541 86)⟩,(R u113 Z2633 113),Z3716⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5720 u32 32) u38 38) u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1912,Z6770,Z1912,Z1912⟩,(R u113 Z2955 113),(R Z4064 u76 76)⟩⟩,⟨⟨⟨Z166,(R (R Z4604 u38 38) u102 102),Z166,Z166⟩,⟨(R u86 Z1053 86),Z6038,(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2168,(R (R Z7206 u82 82) u88 88),Z2168,Z2168⟩,(R u127 Z3261 127)⟩,⟨⟨Z378,(R (R (R Z4957 u38 38) u76 76) u102 102),Z378,Z378⟩,⟨Z1370,Z6291,Z1370,Z1370⟩,⟨(R Z2400 u102 102),Z7714,(R Z2400 u102 102),(R Z2400 u102 102)⟩,Z3551⟩,⟨⟨(R Z591 u44 44),(R Z5443 u32 32),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R Z1654 u88 88),Z6567,(R Z1654 u88 88),(R Z1654 u88 88)⟩,(R u118 (R u113 Z2733 113) 118),Z3806⟩,⟨⟨(R u15 Z763 15),(R (R (R Z5760 u38 38) u100 100) u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2019,Z6832,Z2019,Z2019⟩,(R u127 Z3057 127),Z4140⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4172,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z788 79),(R (R Z5792 u38 38) u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2028,Z6848,Z2028,Z2028⟩,Z3084⟩,⟨⟨(R (R Z189 u76 76) u100 100),(R (R (R Z4614 u38 38) u102 102) u124 124),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1075,Z6054,Z1075,Z1075⟩,⟨(R u108 Z2175 108),(R Z7228 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,(R u63 Z3267 63)⟩,⟨⟨Z392,(R (R (R Z4993 u38 38) u76 76) u102 102),Z392,Z392⟩,⟨Z1389,Z6311,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7758,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3560⟩,⟨⟨(R u15 Z634 15),(R Z5460 u32 32),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6598,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2745 113),Z3830⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4320,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z917,(R (R Z5811 u38 38) u102 102),Z917,Z917⟩,⟨Z2064,(R Z6955 u88 88),Z2064,Z2064⟩,(R u127 Z3165 127)⟩,⟨⟨(R u65 Z237 65),(R Z4716 u124 124),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1181,(R Z6114 u88 88),Z1181,Z1181⟩,⟨Z2229,Z7334,Z2229,Z2229⟩,Z3357⟩,⟨⟨(R u65 Z441 65),(R (R (R Z5028 u38 38) u76 76) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1454,(R Z6378 u88 88),Z1454,Z1454⟩,(R u49 Z2511 49),Z3633⟩,⟨⟨Z689,(R Z5605 u32 32),Z689,Z689⟩,⟨Z1765,Z6721,Z1765,Z1765⟩,(R u127 Z2849 127),Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4456,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z967,Z5951,Z967,Z967⟩,⟨Z2113,(R Z7088 u88 88),Z2113,Z2113⟩,(R u118 Z3217 118)⟩,⟨⟨Z300,Z4801,Z300,Z300⟩,⟨(R u90 Z1265 90),(R Z6170 u82 82),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2338,(R Z7525 u88 88),Z2338,Z2338⟩,Z3437⟩,⟨⟨(R u90 Z491 90),(R (R Z5160 u38 38) u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),Z6454,(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,(R (R u113 Z2540 113) u114 114),Z3690⟩,⟨⟨Z720,(R (R (R Z5663 u38 38) u100 100) u102 102),Z720,Z720⟩,⟨(R Z1815 u100 100),(R (R Z6750 u82 82) u88 88),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R u49 Z2917 49),(R (R Z4014 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4548 u32 32) u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u116 Z1006 116),Z6002,(R u116 Z1006 116),(R u116 Z1006 116)⟩,⟨Z2145,Z7159,Z2145,Z2145⟩,(R u127 Z3248 127)⟩,⟨⟨(R u79 Z346 79),(R (R Z4869 u38 38) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1333 90),(R Z6231 u82 82),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2375,Z7617,Z2375,Z2375⟩,Z3495⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5268 u38 38) u100 100) u102 102),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1546 86),Z6518,(R u86 Z1546 86),(R u86 Z1546 86)⟩,(R (R u116 (R (R Z2694 u100 100) u114 114) 116) u124 124),Z3756⟩,⟨⟨(R u79 Z748 79),(R (R Z5736 u32 32) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1977,(R Z6794 u88 88),Z1977,Z1977⟩,Z2977,(R (R (R Z4088 u38 38) u76 76) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4188,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z810 u76 76),(R (R Z5796 u38 38) u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2036,Z6865,Z2036,Z2036⟩,(R (R Z3096 u44 44) u52 52)⟩,⟨⟨Z194,Z4632,Z194,Z194⟩,⟨(R u118 (R u86 Z1122 86) 118),Z6066,(R u118 (R u86 Z1122 86) 118),(R u118 (R u86 Z1122 86) 118)⟩,⟨Z2179,(R Z7248 u82 82),Z2179,Z2179⟩,(R u127 Z3292 127)⟩,⟨⟨(R Z402 u88 88),(R (R Z5008 u32 32) u76 76),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1394,Z6347,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7819,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3578⟩,⟨⟨(R u79 Z648 79),(R (R Z5474 u38 38) u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6638,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u118 (R u86 Z2794 86) 118),Z3847⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4352,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z938,(R (R Z5815 u38 38) u102 102),Z938,Z938⟩,⟨(R (R Z2077 u100 100) u102 102),Z6985,(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,Z3196⟩,⟨⟨Z249,(R Z4732 u124 124),Z249,Z249⟩,⟨Z1201,Z6125,Z1201,Z1201⟩,⟨(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),Z7422,(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124),(R (R u108 (R (R Z2292 u76 76) u100 100) 108) u124 124)⟩,Z3375⟩,⟨⟨(R u65 Z450 65),(R (R Z5064 u38 38) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1473,(R Z6398 u88 88),Z1473,Z1473⟩,(R u49 Z2518 49),Z3641⟩,⟨⟨Z694,(R Z5612 u100 100),Z694,Z694⟩,⟨Z1785,(R Z6731 u82 82),Z1785,Z1785⟩,Z2859,Z3878⟩⟩,⟨⟨⟨Z88,(R (R Z4480 u38 38) u102 102),Z88,Z88⟩,⟨Z972,(R Z5962 u82 82),Z972,Z972⟩,⟨Z2121,Z7103,Z2121,Z2121⟩,Z3222⟩,⟨⟨(R u15 Z309 15),(R (R Z4829 u38 38) u102 102),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1277,(R (R Z6179 u82 82) u88 88),Z1277,Z1277⟩,⟨Z2344,(R Z7548 u88 88),Z2344,Z2344⟩,Z3456⟩,⟨⟨Z503,(R (R Z5164 u38 38) u102 102),Z503,Z503⟩,⟨(R u90 Z1533 90),Z6462,(R u90 Z1533 90),(R u90 Z1533 90)⟩,Z2594,Z3697⟩,⟨⟨(R u15 Z730 15),(R (R (R (R Z5708 u32 32) u38 38) u100 100) u102 102),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1831,(R Z6756 u82 82),Z1831,Z1831⟩,(R u49 Z2932 49),Z4034⟩⟩,⟨⟨⟨Z158,(R Z4572 u100 100),Z158,Z158⟩,⟨Z1037,Z6014,Z1037,Z1037⟩,⟨Z2155,(R Z7176 u82 82),Z2155,Z2155⟩,(R u127 Z3252 127)⟩,⟨⟨Z365,(R (R Z4875 u38 38) u102 102),Z365,Z365⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6246,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2381,Z7648,Z2381,Z2381⟩,Z3501⟩,⟨⟨Z576,(R (R Z5281 u38 38) u102 102),Z576,Z576⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6538,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R (R u116 (R (R Z2699 u100 100) u114 114) 116) u124 124),Z3761⟩,⟨⟨(R u79 Z752 79),(R (R (R Z5753 u38 38) u100 100) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2001,(R Z6799 u88 88),Z2001,Z2001⟩,(R u90 Z3001 90),(R Z4104 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4220 u38 38) u102 102),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5800 u38 38) u102 102) u124 124),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2040,Z6891,Z2040,Z2040⟩,(R u63 Z3128 63)⟩,⟨⟨(R u1 Z207 1),Z4648,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1135,Z6079,Z1135,Z1135⟩,⟨Z2204,(R Z7258 u82 82),Z2204,Z2204⟩,(R u127 Z3299 127)⟩,⟨⟨Z406,(R (R (R (R Z5012 u38 38) u76 76) u100 100) u102 102),Z406,Z406⟩,⟨Z1414,(R Z6362 u88 88),Z1414,Z1414⟩,(R Z2479 u44 44),Z3593⟩,⟨⟨(R u79 Z659 79),(R (R Z5480 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1735 u38 38),Z6659,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u63 Z2815 63),Z3858⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4424,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z948,Z5883,Z948,Z948⟩,⟨Z2083,Z7018,Z2083,Z2083⟩,(R u118 Z3208 118)⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z4746 u76 76),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R Z1208 u22 22) u32 32),Z6134,(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2300,(R Z7494 u88 88),Z2300,Z2300⟩,Z3395⟩,⟨⟨Z460,Z5095,Z460,Z460⟩,⟨Z1496,Z6410,Z1496,Z1496⟩,(R u113 Z2532 113),Z3652⟩,⟨⟨Z710,(R (R Z5622 u38 38) u102 102),Z710,Z710⟩,⟨Z1791,Z6739,Z1791,Z1791⟩,(R Z2884 u52 52),Z3882⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4500,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z978,Z5978,Z978,Z978⟩,⟨Z2133,Z7121,Z2133,Z2133⟩,(R u63 Z3234 63)⟩,⟨⟨(R u79 Z328 79),(R (R (R Z4850 u32 32) u38 38) u102 102),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1317 90),(R Z6194 u82 82),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2351,Z7578,Z2351,Z2351⟩,Z3463⟩,⟨⟨Z512,(R (R Z5213 u38 38) u102 102),Z512,Z512⟩,⟨(R u90 Z1538 90),Z6490,(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R u116 (R u113 Z2623 113) 116),Z3704⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5717 u32 32) u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1896 u38 38),(R Z6765 u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,(R u113 Z2947 113),Z4048⟩⟩,⟨⟨⟨Z162,(R (R Z4594 u38 38) u102 102),Z162,Z162⟩,⟨(R Z1048 u22 22),Z6030,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u108 Z2164 108),(R (R Z7202 u82 82) u88 88),(R u108 Z2164 108),(R u108 Z2164 108)⟩,(R u127 Z3257 127)⟩,⟨⟨Z374,(R Z4930 u76 76),Z374,Z374⟩,⟨Z1364,Z6270,Z1364,Z1364⟩,⟨Z2393,Z7688,Z2393,Z2393⟩,Z3521⟩,⟨⟨(R Z587 u44 44),Z5431,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6554,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u118 (R u113 Z2727 113) 118),Z3765⟩,⟨⟨(R u15 Z759 15),(R (R (R Z5757 u38 38) u100 100) u102 102),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2009,Z6822,Z2009,Z2009⟩,(R u63 Z3025 63),(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4240,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R (R Z5806 u38 38) u102 102),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2050,(R (R Z6903 u82 82) u88 88),Z2050,Z2050⟩,(R u127 Z3154 127)⟩,⟨⟨(R u65 Z226 65),Z4696,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1176 u88 88),Z6099,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2218 108),(R Z7310 u88 88),(R u108 Z2218 108),(R u108 Z2218 108)⟩,Z3324⟩,⟨⟨(R u1 Z426 1),(R (R (R Z5024 u38 38) u76 76) u102 102),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1431 90),(R Z6370 u88 88),(R u90 Z1431 90),(R u90 Z1431 90)⟩,(R u108 Z2498 108),Z3604⟩,⟨⟨Z676,(R (R Z5598 u32 32) u100 100),Z676,Z676⟩,⟨(R (R Z1760 u100 100) u102 102),Z6699,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,(R u127 Z2840 127),Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4436 u38 38) u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z952,Z5907,Z952,Z952⟩,⟨Z2108,(R Z7046 u82 82),Z2108,Z2108⟩,(R u118 Z3212 118)⟩,⟨⟨(R u86 Z285 86),(R Z4773 u32 32),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1256 u26 26),Z6154,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2327,(R Z7505 u88 88),Z2327,Z2327⟩,Z3418⟩,⟨⟨(R Z482 u26 26),(R (R (R Z5139 u32 32) u38 38) u102 102),(R Z482 u26 26),(R Z482 u26 26)⟩,⟨Z1510,Z6434,Z1510,Z1510⟩,(R u113 Z2536 113),Z3680⟩,⟨⟨Z716,Z5649,Z716,Z716⟩,⟨Z1811,Z6744,Z1811,Z1811⟩,(R u118 (R u116 Z2896 116) 118),Z3980⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z4518 u32 32) u38 38) u102 102),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z987,Z5990,Z987,Z987⟩,⟨Z2141,Z7131,Z2141,Z2141⟩,(R u63 Z3241 63)⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4859 u38 38) u100 100) u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1324 90),(R Z6206 u82 82),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2360,Z7596,Z2360,Z2360⟩,Z3488⟩,⟨⟨(R u79 Z550 79),(R Z5247 u32 32),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1542,Z6498,Z1542,Z1542⟩,(R u113 Z2634 113),Z3719⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5721 u32 32) u38 38) u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),Z6772,(R Z1918 u102 102),(R Z1918 u102 102)⟩,(R u113 Z2956 113),(R Z4072 u76 76)⟩⟩,⟨⟨⟨Z167,(R (R Z4606 u38 38) u102 102),Z167,Z167⟩,⟨(R u86 Z1057 86),Z6042,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2169,(R (R Z7208 u82 82) u88 88),Z2169,Z2169⟩,(R u127 Z3263 127)⟩,⟨⟨Z380,(R (R Z4980 u32 32) u76 76),Z380,Z380⟩,⟨Z1371,(R Z6294 u88 88),Z1371,Z1371⟩,⟨Z2401,Z7748,Z2401,Z2401⟩,Z3553⟩,⟨⟨Z618,(R (R Z5445 u38 38) u102 102),Z618,Z618⟩,⟨Z1655,Z6574,Z1655,Z1655⟩,(R u113 Z2738 113),Z3823⟩,⟨⟨(R u15 Z765 15),(R (R Z5772 u100 100) u124 124),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2022,Z6835,Z2022,Z2022⟩,(R u127 Z3061 127),Z4144⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22553 ok22553)
