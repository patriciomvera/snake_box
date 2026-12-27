import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s38120 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260685) (lf 114360618450986) (lf 57349)) (node (lf 846764701413179532) (lf 15033983072) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 1153027620231151776) (lf 837765196256067630) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16577798375) (lf 14966898758) (lf 16577798375) (lf 16577798375))) (node (node (lf 9740061028098951421958) (lf 3522875) (lf 114362765934666) (lf 9740061028098951421958)) (node (lf 1035927981531660455) (lf 8043645186436697161744) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 61028197556295) (lf 131953610063926) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 1098986074036666436) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3228003) (lf 101162318266424) (lf 13892706443)) (node (lf 133603213631667) (lf 12885426200) (lf 133603213631667) (lf 133603213631667)) (node (lf 1098997070428668052) (lf 981902374564741206) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 7986896951) (lf 93467615510536) (lf 7986896951) (lf 7986896951))) (node (node (lf 5838921751) (lf 286744) (lf 5838921751) (lf 5838921751)) (node (lf 12886417590) (lf 8043645193033766928412) (lf 12886417590) (lf 12886417590)) (node (lf 778327) (lf 1004400583371014164) (lf 778327) (lf 778327)) (node (lf 1056891) (lf 8560136003903971360780) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1597575) (lf 3375385) (lf 9002956957358282653738) (lf 1597575)) (node (lf 1564827) (lf 119859854639194) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 9298167915131978907694) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 13282196226605860044900) (lf 1564780) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 2885902347) (lf 3162439) (lf 14093746258) (lf 2885902347)) (node (lf 128104447402121) (lf 1080943083460100112) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092566125265038) (lf 8043744288718243676218) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 111057050501194) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 114908697059465) (lf 3285391) (lf 936852083834486844) (lf 114908697059465)) (node (lf 64325255864341) (lf 1008923970718318616) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804250415303) (lf 666607518017028104) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528305946681) (lf 134149546344456) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 48932092846089) (lf 13087506460) (lf 48932092846089) (lf 48932092846089)) (node (lf 138001260109995) (lf 8043744272225569259548) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709622460577) (lf 1099000914557960212) (lf 123709622460577) (lf 123709622460577)) (node (lf 2056439) (lf 115458653700116) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1155205) (lf 3227943) (lf 118759604551736) (lf 1155205)) (node (lf 4362346513) (lf 6420169578360718196752) (lf 4362346513) (lf 4362346513)) (node (lf 1035941177349128326) (lf 1008908577555300404) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8255283307) (lf 1004411580903374904) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887580933094851559428) (lf 3178833) (lf 7674692309255023198258) (lf 9887580933094851559428)) (node (lf 15772115115) (lf 92367030124568) (lf 15772115115) (lf 15772115115)) (node (lf 16174948497) (lf 8855446067257749012544) (lf 16174948497) (lf 16174948497)) (node (lf 111830139851395719213236274) (lf 115455969452114) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 5570256915) (lf 3424633) (lf 1098986069003436100) (lf 5570256915)) (node (lf 101717107859607) (lf 9297915703657241051164) (lf 101717107859607) (lf 101717107859607)) (node (lf 1549304248486510616) (lf 122604674187272) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16980599027) (lf 1098953083654471688) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537361547) (lf 107214061633582) (lf 10537361547) (lf 10537361547)) (node (lf 68723570810909) (lf 1008898681950601256) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892581) (lf 122606687453222) (lf 1892581) (lf 1892581)) (node (lf 8658034785) (lf 7969840197942238478356) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 11208351879) (lf 3162419) (lf 111063828348996) (lf 11208351879)) (node (lf 1368103) (lf 8043564121643404345360) (lf 1368103) (lf 1368103)) (node (lf 15772246155) (lf 1080977167783411764) (lf 15772246155) (lf 15772246155)) (node (lf 1639371844329750628) (lf 1044940129527726140) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1155205) (lf 3490139) (lf 7969885253729721565240) (lf 1155205)) (node (lf 131403384971431) (lf 117653515960344) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605092909203) (lf 14630715482) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867061) (lf 76974940848136) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 29139004465171) (lf 3473791) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339772715033) (lf 1008892084880834588) (lf 31339772715033) (lf 31339772715033)) (node (lf 1126021967331868874) (lf 909804096918732812) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727329366109) (lf 118756651761676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 51129237020685) (lf 981891933365026870) (lf 51129237020685) (lf 51129237020685)) (node (lf 516143) (lf 9298140890235679752232) (lf 516143) (lf 516143)) (node (lf 7315693637) (lf 1004421475568648234) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 118758396592166) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548869) (lf 3408145) (lf 127554758180906) (lf 548869)) (node (lf 221207) (lf 983075) (lf 221207) (lf 221207)) (node (lf 581699) (lf 117659421818926) (lf 581699) (lf 581699)) (node (lf 16040911015) (lf 13959422032) (lf 16040911015) (lf 16040911015))) (node (node (lf 756683911430455428) (lf 3408193) (lf 127556905664586) (lf 756683911430455428)) (node (lf 1384489) (lf 113259361976336) (lf 1384489) (lf 1384489)) (node (lf 100949364644899552838074382) (lf 8265123229802647207990) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 1004421477447696454) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 3178857) (lf 1098979471933669432) (lf 7600842263877932630150)) (node (lf 133053390700723) (lf 1135012667535654936) (lf 133053390700723) (lf 133053390700723)) (node (lf 48934106587207) (lf 1008926171352268890) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 97865662087176) (lf 16577880247) (lf 16577880247))) (node (node (lf 14429642887) (lf 117660831105048) (lf 14429642887) (lf 14429642887)) (node (lf 1531963) (lf 9298023790048298139676) (lf 1531963) (lf 1531963)) (node (lf 1827031) (lf 1004411578487455764) (lf 1827031) (lf 1827031)) (node (lf 1007735) (lf 8560226075896518934540) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1089541) (lf 3375389) (lf 114361155321906) (lf 1089541)) (node (lf 1826967) (lf 138546787582019) (lf 1826967) (lf 1826967)) (node (lf 47834057990151) (lf 837769590141796404) (lf 47834057990151) (lf 47834057990151)) (node (lf 13282196226605860044840) (lf 16376127604) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 10403029131) (lf 3342663) (lf 14496399448) (lf 10403029131)) (node (lf 128105521160329) (lf 85765396856856) (lf 128105521160329) (lf 128105521160329)) (node (lf 53331750412305) (lf 9298239979323086733370) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507124957392) (lf 1099000918181838922) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 720655664502898824) (lf 3482023) (lf 9002956967253887303740) (lf 720655664502898824)) (node (lf 93091568025198314593337364) (lf 1135026961187029016) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 8191327264458147414166) (lf 860290892048072712) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445950943288) (lf 7231952413996934955016) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 84628054252200188107210760) (lf 1008913529384468508) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 9224227824150619963546) (lf 8855446047466539712540) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153045214564843680) (lf 1004400584578973734) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 2023663) (lf 9932996628) (lf 2023663) (lf 2023663)))) (node (node (node (lf 1613957) (lf 3424553) (lf 134152767569976) (lf 1613957)) (node (lf 12953329821) (lf 85771570872336) (lf 12953329821) (lf 12953329821)) (node (lf 58829979639883) (lf 1008911876090232884) (lf 58829979639883) (lf 58829979639883)) (node (lf 7449960491) (lf 972878680487878712) (lf 7449960491) (lf 7449960491))) (node (node (lf 1206980094371930116) (lf 3277139) (lf 1044932977333436466) (lf 1206980094371930116)) (node (lf 1548459) (lf 837765192095219736) (lf 1548459) (lf 1548459)) (node (lf 50033618214931) (lf 119860592590926) (lf 50033618214931) (lf 50033618214931)) (node (lf 16443662515) (lf 122610042765400) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 3539321) (lf 118754504310872) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 7895990175650529263644) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1004393985764278284) (lf 1794139) (lf 1794139)) (node (lf 16846315739) (lf 7969660049559096819724) (lf 16846315739) (lf 16846315739))) (node (node (lf 14698111123) (lf 107215269134388) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472891) (lf 819747499211669544) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925351) (lf 14966669354) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 9002947938064399990804) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13356032135) (lf 3391797) (lf 13154091076) (lf 13356032135)) (node (lf 56628540137479) (lf 837748699420852240) (lf 56628540137479) (lf 56628540137479)) (node (lf 14027415749) (lf 1135026961187029044) (lf 14027415749) (lf 14027415749)) (node (lf 1957999) (lf 1004413780731969604) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3277149) (lf 7748569360841078079544) (lf 1140973575)) (node (lf 1071961176664260750) (lf 8053489688) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443449555) (lf 138553498501216) (lf 16443449555) (lf 16443449555)) (node (lf 13724918087124272316468) (lf 7969624018563054534664) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 10182836929063844724740) (lf 107212047581200) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 35737953542169) (lf 100066027552796) (lf 35737953542169) (lf 35737953542169)) (node (lf 9224371956382669815962) (lf 972854491702034444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 134149814779916) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85837127537679366701088780) (lf 927848738104918074) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1564847) (lf 11677368366) (lf 1564847) (lf 1564847)) (node (lf 1908965) (lf 11945893938) (lf 1908965) (lf 1908965)) (node (lf 3318163) (lf 134151559610406) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 286739) (lf 3522833) (lf 7969822195638356869162) (lf 286739)) (node (lf 86441664369572614215221262) (lf 16912449603) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630403) (lf 11677925422) (lf 1630403) (lf 1630403)) (node (lf 9076870068535266164902) (lf 14496235583) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 92368641532036) (lf 3522881) (lf 118761215164496) (lf 92368641532036)) (node (lf 57728185999369) (lf 131951059927056) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405666967751) (lf 105565599039546) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129856946281) (lf 122608834936902) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 18143082815497) (lf 3309929) (lf 909830484996472892) (lf 18143082815497)) (node (lf 33538930286643) (lf 15033171992) (lf 33538930286643) (lf 33538930286643)) (node (lf 65426781003847) (lf 9298240000213807661152) (lf 65426781003847) (lf 65426781003847)) (node (lf 66528440393833) (lf 108860778528776) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 48929945346069) (lf 13087211544) (lf 48929945346069) (lf 48929945346069)) (node (lf 67623924883483) (lf 123155772080156) (lf 67623924883483) (lf 67623924883483)) (node (lf 70925010313305) (lf 945837291984273428) (lf 70925010313305) (lf 70925010313305)) (node (lf 974943) (lf 7453250299084138692628) (lf 974943) (lf 974943)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 11946262578) (lf 1409392645)) (node (lf 1318945) (lf 837748699420622864) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 1008906378532012084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957033582820) (lf 882810542271004722) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11476885643) (lf 3260747) (lf 16375513180) (lf 11476885643)) (node (lf 10994736881380318601250) (lf 981870486713761816) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1513271053890756624) (lf 119859653066816) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 1990771) (lf 114355585384528) (lf 1990771) (lf 1990771))) (node (node (lf 936836693155233928) (lf 3178869) (lf 1044938474623041596) (lf 936836693155233928)) (node (lf 31339772796967) (lf 131949449314328) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777753) (lf 1004411577682149384) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 8560117987306438590472) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 3959660571) (lf 92362466721827) (lf 3959660571) (lf 3959660571)) (node (lf 35738222026781) (lf 9298239962830412316700) (lf 35738222026781) (lf 35738222026781)) (node (lf 942181) (lf 1004411579695415334) (lf 942181) (lf 942181)) (node (lf 1827007) (lf 6936804515414115024916) (lf 1827007) (lf 1827007)))) (node (node (node (lf 2617319431) (lf 3260715) (lf 114361826410556) (lf 2617319431)) (node (lf 15101075617) (lf 8855139796094808195088) (lf 15101075617) (lf 15101075617)) (node (lf 12175328513094792527882) (lf 13825065012) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040943787) (lf 101161445851192) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155211) (lf 3424599) (lf 7674692312553558081592) (lf 1155211)) (node (lf 12617859212) (lf 1008901980485435416) (lf 12617859212) (lf 12617859212)) (node (lf 12470512451469747699730) (lf 138552290541646) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846315699) (lf 127550328922204) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 3391869) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 9297942725255005323292) (lf 1515577) (lf 1515577)) (node (lf 67626206978123) (lf 9396019212) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846119099) (lf 97865930522636) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043618171440365453450) (lf 113262784528436) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559197) (lf 113260972589096) (lf 12953559197) (lf 12953559197)) (node (lf 1925315) (lf 882798991828877354) (lf 1925315) (lf 1925315)) (node (lf 17248952545) (lf 97867675353126) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 22541129293831) (lf 3424567) (lf 111063962566726) (lf 22541129293831)) (node (lf 100617059377319) (lf 981863889644191760) (lf 100617059377319) (lf 100617059377319)) (node (lf 13960298692) (lf 7084387493895012302902) (lf 13960298692) (lf 13960298692)) (node (lf 7584210991) (lf 1004418178778546244) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 3408225) (lf 9002947957855609290808) (lf 5301723147)) (node (lf 32439284441139) (lf 1008906378532012056) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 8265105228598277226574) (lf 16443400341) (lf 16443400341)) (node (lf 16980549861) (lf 6789068426640514777096) (lf 16980549861) (lf 16980549861))) (node (node (lf 10537312389) (lf 107212852920344) (lf 10537312389) (lf 10537312389)) (node (lf 66524279119897) (lf 7084387479601361141788) (lf 66524279119897) (lf 66524279119897)) (node (lf 68725987057693) (lf 1044912086343999500) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792886373586534460) (lf 7748461250260765179916) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 86322065875085) (lf 1135014320964337722) (lf 86322065875085) (lf 86322065875085)) (node (lf 96718788228421268288241696) (lf 7896026214343152943150) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892455) (lf 12819300408) (lf 1892455) (lf 1892455)) (node (lf 3211529) (lf 8560136018197622521894) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204357) (lf 3227925) (lf 7453376411968333201450) (lf 1204357)) (node (lf 1564833) (lf 981902379597906006) (lf 1564833) (lf 1564833)) (node (lf 178127595151426) (lf 963865985822670894) (lf 178127595151426) (lf 178127595151426)) (node (lf 66527500754985) (lf 15570108479) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2885787659) (lf 3227973) (lf 134154378182736) (lf 2885787659)) (node (lf 11342766217) (lf 8265123208911926280208) (lf 11342766217) (lf 11342766217)) (node (lf 113813078204559) (lf 123157785346106) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577312605488510992464) (lf 945866978798223434) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389081661512728588) (lf 3260781) (lf 7748569363040101335100) (lf 10035389081661512728588)) (node (lf 64325524299827) (lf 963883575726948376) (lf 64325524299827) (lf 64325524299827)) (node (lf 103367511432038939215151126) (lf 122606687084582) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926621122665) (lf 118756383326216) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 31337759285257) (lf 85766403686428) (lf 31337759285257) (lf 31337759285257)) (node (lf 103916399648939) (lf 7896134290838605381660) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471084095537184) (lf 122605479362580) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2105591) (lf 107762072190996) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 108863999754296) (lf 10000343173)) (node (lf 6509830173) (lf 1008885487810838544) (lf 6509830173) (lf 6509830173)) (node (lf 127007486173319) (lf 864793387331960884) (lf 127007486173319) (lf 127007486173319)) (node (lf 131957033582760) (lf 1004418177570586674) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 1155085) (lf 3440975) (lf 6936804531906789441586) (lf 1155085)) (node (lf 12550791339) (lf 1134992876326060056) (lf 12550791339) (lf 12550791339)) (node (lf 132506252353743) (lf 138551351017536) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986896979) (lf 1099000918584492112) (lf 7986896979) (lf 7986896979))) (node (node (lf 1812111379) (lf 3309941) (lf 9003056046445689634876) (lf 1812111379)) (node (lf 93696104730989123407757334) (lf 92369446043676) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526963769369) (lf 1004421473286946824) (lf 66526963769369) (lf 66526963769369)) (node (lf 8389615707) (lf 945830694713180168) (lf 8389615707) (lf 8389615707))) (node (node (lf 6107127819) (lf 13087653934) (lf 6107127819) (lf 6107127819)) (node (lf 68723570860061) (lf 819747494782468136) (lf 68723570860061) (lf 68723570860061)) (node (lf 843811) (lf 91265841201190) (lf 843811) (lf 843811)) (node (lf 8658067569) (lf 828743702544842772) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 9597689991) (lf 3440943) (lf 127555966140476) (lf 9597689991)) (node (lf 417827) (lf 92368640737296) (lf 417827) (lf 417827)) (node (lf 15772278987) (lf 16107044916) (lf 15772278987) (lf 15772278987)) (node (lf 1126030764498567338) (lf 1004411581171810364) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 10537279629) (lf 3211609) (lf 8560136028093227171896) (lf 10537279629)) (node (lf 61026049777679) (lf 100059182432280) (lf 61026049777679) (lf 61026049777679)) (node (lf 14430134419) (lf 14362280022) (lf 14430134419) (lf 14430134419)) (node (lf 68727597867123) (lf 127550597431391) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 66524279136309) (lf 10469408796) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357895706) (lf 1004403881369075724) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727732019293) (lf 108861046964236) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 51129237069845) (lf 138546787147828) (lf 51129237069845) (lf 51129237069845)) (node (lf 1135012671898730652) (lf 131952670539816) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7315726437) (lf 936842187357421610) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 108862791794726) (lf 3162371) (lf 3162371)))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 13288308806) (lf 79790579942186610048679940)) (node (lf 127005875314855) (lf 7084369458605781860368) (lf 127005875314855) (lf 127005875314855)) (node (lf 13557596300) (lf 864791192066850870) (lf 13557596300) (lf 13557596300)) (node (lf 110620845065368920025317422) (lf 1044942872669577284) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 9731956871) (lf 3514795) (lf 972878680756518968) (lf 9731956871)) (node (lf 92487031301390908245950482) (lf 12482723864) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16443285653) (lf 1008919574282502222) (lf 16443285653) (lf 16443285653)) (node (lf 8121147495) (lf 666607518889443336) (lf 8121147495) (lf 8121147495))) (node (node (lf 1677910023) (lf 13086654488) (lf 1677910023) (lf 1677910023)) (node (lf 66524279021593) (lf 8855274910680699322396) (lf 66524279021593) (lf 66524279021593)) (node (lf 1567320846489067548) (lf 9932627988) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 1153060609606975676) (lf 828739304498331660) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 720662262378037388) (lf 107215269593152) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 141300197728441) (lf 819750797746552878) (lf 141300197728441) (lf 141300197728441)) (node (lf 7047274535) (lf 13153894463) (lf 7047274535) (lf 7047274535)) (node (lf 3326217) (lf 103365502009386) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 115460130095146) (lf 90117)) (node (lf 270359) (lf 16107044899) (lf 270359) (lf 270359)) (node (lf 1153027620231119008) (lf 105564793733166) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257863) (lf 13556768842) (lf 15638257863) (lf 15638257863))) (node (node (lf 9740061028098951421956) (lf 3326269) (lf 115462277578826) (lf 9740061028098951421956)) (node (lf 1035923583082487942) (lf 8265006115321614434320) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 43435743043599) (lf 12214796342) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 1099000917779185732) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3260771) (lf 1098979471933538360) (lf 11745222791)) (node (lf 133602945163411) (lf 963875879145439256) (lf 133602945163411) (lf 133602945163411)) (node (lf 134154513055892) (lf 9298140915524447191126) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986798647) (lf 6789167505832317108232) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 548888) (lf 12282159251) (lf 12282159251)) (node (lf 12416630952) (lf 8265006121918684200988) (lf 12416630952) (lf 12416630952)) (node (lf 778319) (lf 882786897200971796) (lf 778319) (lf 778319)) (node (lf 1056887) (lf 9002857861673805905932) (lf 1056887) (lf 1056887)))) (node (node (node (lf 1204363) (lf 3424537) (lf 101167015591986) (lf 1204363)) (node (lf 1826971) (lf 123158389522528) (lf 1826971) (lf 1826971)) (node (lf 1876165) (lf 1080959576134516782) (lf 1876165) (lf 1876165)) (node (lf 108807751488355205487820840) (lf 884831) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5033385995) (lf 3211591) (lf 134154512400466) (lf 5033385995)) (node (lf 12416524425) (lf 1134986279257047056) (lf 12416524425) (lf 12416524425)) (node (lf 8781650092016033906830) (lf 9298140900131284402234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 141303419314385) (lf 122609103241290) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 114908697043081) (lf 3375473) (lf 9002947960054632546364) (lf 114908697043081)) (node (lf 64325524299797) (lf 1080981565829988376) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441649815) (lf 1004393985495842824) (lf 119311441649815) (lf 119311441649815)) (node (lf 70926621024345) (lf 6789203534629336137736) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 84628054144109948558278664) (lf 927848736091652124) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 7010609527555859234970) (lf 9298122869240100470812) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1153045214564909264) (lf 1004396186532397094) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2056431) (lf 118757188632596) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 12348784696) (lf 13221601413)) (node (lf 6509830161) (lf 702640710196887568) (lf 6509830161) (lf 6509830161)) (node (lf 1035945575395639430) (lf 1080966172666970164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 909828286174543928) (lf 7315742795) (lf 7315742795))) (node (node (lf 1206973497100812292) (lf 3211601) (lf 8560136024794692288562) (lf 1206973497100812292)) (node (lf 15771984011) (lf 1134999473395925016) (lf 15771984011) (lf 15771984011)) (node (lf 1080987069898670224) (lf 1008911877701107776) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16577896691) (lf 122609640243282) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 3449251) (lf 1098987168514932806) (lf 5570453523)) (node (lf 135802102669479) (lf 783712100559470620) (lf 135802102669479) (lf 135802102669479)) (node (lf 1549304248956297240) (lf 1099000913752653832) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16980599019) (lf 81373255860236) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550643867) (lf 100060054863924) (lf 12550643867) (lf 12550643867)) (node (lf 11658900734477227950108) (lf 1080956277062271016) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1925349) (lf 1099000915765919782) (lf 1925349) (lf 1925349)) (node (lf 8658034753) (lf 846758099980615700) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13355835527) (lf 3277107) (lf 114362363281476) (lf 13355835527)) (node (lf 30239724216359) (lf 8855220860888101011472) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314800843) (lf 1135020364117164084) (lf 129207314800843) (lf 129207314800843)) (node (lf 1639378441600868458) (lf 103361341546556) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1286285) (lf 3178845) (lf 7748542339243313807416) (lf 1286285)) (node (lf 131403384938639) (lf 119852807651352) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361344659) (lf 138553095848026) (lf 133605361344659) (lf 133605361344659)) (node (lf 13724936103172250681444) (lf 6789032397843495747592) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 66524279136297) (lf 1080949679992504348) (lf 66524279136297) (lf 66524279136297)) (node (lf 999919527894007962) (lf 936825694683004940) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366077) (lf 9395994636) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 51131384569877) (lf 1008913531129298998) (lf 51131384569877) (lf 51131384569877)) (node (lf 1581247) (lf 9298167911833444024360) (lf 1581247) (lf 1581247)) (node (lf 7852564549) (lf 122606955757610) (lf 7852564549) (lf 7852564549)) (node (lf 3260675) (lf 11140825126) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 90119) (lf 3440913) (lf 11409391658) (lf 90119)) (node (lf 221199) (lf 983107) (lf 221199) (lf 221199)) (node (lf 614467) (lf 119858445107246) (lf 614467) (lf 614467)) (node (lf 16577781959) (lf 14966980688) (lf 16577781959) (lf 16577781959))) (node (node (lf 79174032212100) (lf 3440961) (lf 13556875338) (lf 79174032212100)) (node (lf 31338833174537) (lf 117657408552976) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912858300615) (lf 1008906380142968886) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040714415) (lf 108858027245638) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 3211625) (lf 7453376421863937851452) (lf 1187857)) (node (lf 133053122240658) (lf 13825064984) (lf 133053122240658) (lf 133053122240658)) (node (lf 48934106587159) (lf 9298239996915272777818) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577781975) (lf 101164197019656) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429905047) (lf 119859854393368) (lf 14429905047) (lf 14429905047)) (node (lf 33539064487979) (lf 113260167282716) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827023) (lf 909808494965243924) (lf 1827023) (lf 1827023)) (node (lf 1007727) (lf 972854491500707852) (lf 1007727) (lf 1007727)))) (node (node (node (lf 872488965) (lf 3391773) (lf 118759201898546) (lf 872488965)) (node (lf 1564815) (lf 702640708586242064) (lf 1564815) (lf 1564815)) (node (lf 12027736550504854511682) (lf 864791188308672564) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13282196226605860028456) (lf 16375513183) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 11476770955) (lf 3162443) (lf 134154915053656) (lf 11476770955)) (node (lf 1044936279962468488) (lf 837755296490422296) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 62127843434513) (lf 1135009369001230394) (lf 62127843434513) (lf 62127843434513)) (node (lf 140753663541456) (lf 945870277333106768) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 7674566190327676371080) (lf 3506545) (lf 972880879779774524) (lf 7674566190327676371080)) (node (lf 11363716799950764785684) (lf 1080987063388209176) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9076798002144061571222) (lf 1004406080123928584) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955258445950812216) (lf 7453313342881852227592) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 84628054252200188107194376) (lf 1080971123422527516) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 9224227823600260169882) (lf 1008892086491807772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746397715736690848) (lf 1004403883113906214) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2023647) (lf 134150351650836) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1105927) (lf 3506473) (lf 107764756545596) (lf 1105927)) (node (lf 15100813469) (lf 7600761199080276983824) (lf 15100813469) (lf 15100813469)) (node (lf 50033081278475) (lf 1080969471201902644) (lf 50033081278475) (lf 50033081278475)) (node (lf 8255266859) (lf 972882535221231672) (lf 8255266859) (lf 8255266859))) (node (node (lf 86321394720907) (lf 3293523) (lf 7231970454783723536440) (lf 86321394720907)) (node (lf 1400973) (lf 864786790262095896) (lf 1400973) (lf 1400973)) (node (lf 63228026183699) (lf 123159127523406) (lf 63228026183699) (lf 63228026183699)) (node (lf 16577880275) (lf 118754504335448) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 3187075) (lf 1044953868054364248) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 8264925057125391384604) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398278219) (lf 860280996711710732) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846315707) (lf 91268860657676) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 426019) (lf 12550627467) (lf 12550627467)) (node (lf 12685107357) (lf 102265856147496) (lf 12685107357) (lf 12685107357)) (node (lf 1990887) (lf 860290894329774122) (lf 1990887) (lf 1990887)) (node (lf 17249050865) (lf 972858889547218964) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 7305658333200028598407) (lf 3424565) (lf 127556503011396) (lf 7305658333200028598407)) (node (lf 88859811084653856798556166) (lf 864770297587728400) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027415693) (lf 1080987063388209204) (lf 14027415693) (lf 14027415693)) (node (lf 7584211051) (lf 936856481008582724) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3293533) (lf 7969930289725995352120) (lf 3154255887)) (node (lf 1071961176664227982) (lf 138546787024920) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14564352149) (lf 16107110512) (lf 14564352149) (lf 14564352149)) (node (lf 13724936101522781798452) (lf 630578720796672008) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10182836931262867980292) (lf 878287698908119056) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023605) (lf 7896026204447548293148) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725987057755) (lf 1004421473555382284) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 6936804511016068513804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 85837127663781805736280084) (lf 981891933633462330) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 1008901980485484590) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 12819251250) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 6936804525309719674918) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391763) (lf 828755796099006506) (lf 77978150488493595035746308)) (node (lf 1319067) (lf 16913031292) (lf 1319067) (lf 1319067)) (node (lf 1663171) (lf 138550143057966) (lf 1663171) (lf 1663171)) (node (lf 1908841) (lf 14497079384) (lf 1908841) (lf 1908841))) (node (node (lf 1138699) (lf 3547567) (lf 13959397456) (lf 1138699)) (node (lf 1333096278779019272) (lf 9664659472) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 114912858267791) (lf 8265006138411358617658) (lf 114912858267791) (lf 114912858267791)) (node (lf 62129856913489) (lf 1099000917913403462) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 44531361882121) (lf 3178861) (lf 8560199080687033729084) (lf 44531361882121)) (node (lf 31339638579221) (lf 16107044888) (lf 31339638579221) (lf 31339638579221)) (node (lf 47834326425623) (lf 1135030259722158176) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528440393785) (lf 111059801817096) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 31337759301641) (lf 138551552344088) (lf 31337759301641) (lf 31337759301641)) (node (lf 94902964506261946789871642) (lf 131951865233436) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 53332555800609) (lf 1004418175557320724) (lf 53332555800609) (lf 53332555800609)) (node (lf 909375) (lf 97866467393556) (lf 909375) (lf 909375)))) (node (node (node (lf 4630618117) (lf 3359007) (lf 134152364916786) (lf 4630618117)) (node (lf 2214830105) (lf 864770297587499024) (lf 2214830105) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 1080963973643681844) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080992019110461608) (lf 1004410480989077554) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624369291) (lf 3293515) (lf 15570141288) (lf 13624369291)) (node (lf 10994736874783047434250) (lf 1008892084880637976) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15101206735) (lf 123158187999296) (lf 15101206735) (lf 15101206735)) (node (lf 8255348851) (lf 122609505894480) (lf 8255348851) (lf 8255348851))) (node (node (lf 936836693155217544) (lf 3195253) (lf 103361341521980) (lf 936836693155217544)) (node (lf 65424767508519) (lf 138546787581976) (lf 65424767508519) (lf 65424767508519)) (node (lf 66526963769431) (lf 909801897895477256) (lf 66526963769431) (lf 66526963769431)) (node (lf 2056315) (lf 828737105475076104) (lf 2056315) (lf 2056315))) (node (node (lf 6107144219) (lf 92363473453096) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311931) (lf 1134992876326813724) (lf 68723839311931) (lf 68723839311931)) (node (lf 876647) (lf 1004413778718703654) (lf 876647) (lf 876647)) (node (lf 9445859000902036996286) (lf 7231952420594004721684) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 4764803079) (lf 3309867) (lf 115461338054716) (lf 4764803079)) (node (lf 1008911880453062800) (lf 702640714760290320) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 12175328519691862294538) (lf 14362001460) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16846250187) (lf 101162318291000) (lf 16846250187) (lf 16846250187))) (node (node (lf 86321394720901) (lf 3490135) (lf 7748479288848530505784) (lf 86321394720901)) (node (lf 1433647) (lf 1080959575597105176) (lf 1433647) (lf 1433647)) (node (lf 12470512453668770955282) (lf 119861129461846) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16309182643) (lf 7248535644) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558581) (lf 819740897712701468) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398212635) (lf 14966423564) (lf 51133398212635) (lf 51133398212635)) (node (lf 9298289549712696230074) (lf 101164465455116) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1286173) (lf 117660831105076) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 117659019165736) (lf 16980123837) (lf 16980123837)) (node (lf 1990851) (lf 1004410480452206634) (lf 1990851) (lf 1990851)) (node (lf 17248952513) (lf 101166210285606) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 22541666164743) (lf 3506487) (lf 114362497499206) (lf 22541666164743)) (node (lf 96218610196615) (lf 1008885487811067920) (lf 96218610196615) (lf 96218610196615)) (node (lf 114362766885004) (lf 7896044233139708969014) (lf 114362766885004) (lf 114362766885004)) (node (lf 7449960527) (lf 1004421477313478724) (lf 7449960527) (lf 7449960527))) (node (node (lf 5301723143) (lf 3440993) (lf 7969939296925250109496) (lf 5301723143)) (node (lf 32439150206995) (lf 1080963973643681816) (lf 32439150206995) (lf 32439150206995)) (node (lf 16443449541) (lf 8855401038958056620110) (lf 16443449541) (lf 16443449541)) (node (lf 138554908754148) (lf 6936642379230459625480) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 85771907383428) (lf 107214061027352) (lf 85771907383428) (lf 85771907383428)) (node (lf 35737953443865) (lf 102265050841116) (lf 35737953443865) (lf 35737953443865)) (node (lf 1567320846489067610) (lf 76973062479884) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 139105067245757) (lf 7969822179145682452492) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 103914386186389) (lf 12885426211) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705601568) (lf 8043600166933097791534) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449944167) (lf 14966784056) (lf 7449944167) (lf 7449944167)) (node (lf 3227913) (lf 8560262118987189125158) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1597573) (lf 3277077) (lf 7748542331546732412970) (lf 1597573)) (node (lf 1826977) (lf 1008923977362178134) (lf 1826977) (lf 1826977)) (node (lf 178125514752004) (lf 981880384332185646) (lf 178125514752004) (lf 178125514752004)) (node (lf 66528037642341) (lf 15570108511) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3260741) (lf 118761349382226) (lf 5033271307)) (node (lf 15637749927) (lf 9298140877041540218896) (lf 15637749927) (lf 15637749927)) (node (lf 8781650092566125297862) (lf 131953878499386) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13577380161132323242064) (lf 1004418179181199434) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 10035389081661512728584) (lf 3309933) (lf 7969930291925018607676) (lf 10035389081661512728584)) (node (lf 64324987412501) (lf 1008919572671741976) (lf 64324987412501) (lf 64324987412501)) (node (lf 103367511432038939215052822) (lf 122608834625599) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 70926621122617) (lf 9127559176) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 48929945329673) (lf 107212853116956) (lf 48929945329673) (lf 48929945329673)) (node (lf 103916399648923) (lf 8265069172313467502620) (lf 103916399648923) (lf 103916399648923)) (node (lf 106390194929471084095471648) (lf 1044916484390510612) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105583) (lf 108861583835156) (lf 2105583) (lf 2105583)))) (node (node (node (lf 1122437) (lf 3522847) (lf 111063023042616) (lf 1122437)) (node (lf 2214797329) (lf 1080943082922508304) (lf 2214797329) (lf 2214797329)) (node (lf 127008023044231) (lf 12482723892) (lf 127008023044231) (lf 127008023044231)) (node (lf 131957033566376) (lf 1004421476105519154) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 15944059559947) (lf 3457359) (lf 7969822200036403380274) (lf 15944059559947)) (node (lf 11745452171) (lf 92362466721816) (lf 11745452171) (lf 11745452171)) (node (lf 123709085573265) (lf 7896134310629814681664) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986896947) (lf 1004421478253002834) (lf 7986896947) (lf 7986896947))) (node (node (lf 3422724115) (lf 3252619) (lf 1098986069003305028) (lf 3422724115)) (node (lf 101717107957927) (lf 7895963154052764991516) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297302) (lf 74773166784520) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8389615675) (lf 9002956938666584981512) (lf 8389615675) (lf 8389615675))) (node (node (lf 6107389979) (lf 1008913530592428078) (lf 6107389979) (lf 6107389979)) (node (lf 35738221977629) (lf 837761893560385576) (lf 35738221977629) (lf 35738221977629)) (node (lf 942187) (lf 122606687322150) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 7453331363877431509012) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 10134560903) (lf 3457327) (lf 12617351228) (lf 10134560903)) (node (lf 1384581) (lf 6715398548333900709904) (lf 1384581) (lf 1384581)) (node (lf 13893197963) (lf 983092) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930667) (lf 909830485197799484) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1187981) (lf 3277145) (lf 846777892263657528) (lf 1187981)) (node (lf 11142328850567594852390) (lf 102258474123288) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16309248211) (lf 138552827412566) (lf 16309248211) (lf 16309248211)) (node (lf 66528306159669) (lf 134153237332076) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 35737953558569) (lf 927827290380206108) (lf 35737953558569) (lf 35737953558569)) (node (lf 138003407855819) (lf 882782499154460684) (lf 138003407855819) (lf 138003407855819)) (node (lf 68727732019261) (lf 111060070252556) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 18143888187405) (lf 138551552344116) (lf 18143888187405) (lf 18143888187405)) (node (lf 532543) (lf 11275272232) (lf 532543) (lf 532543)) (node (lf 7852597349) (lf 1004417077522071594) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 111061815083046) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9739988966106397196292) (lf 3391803) (lf 127556637229126) (lf 9739988966106397196292)) (node (lf 100617059360903) (lf 819734305072136208) (lf 100617059360903) (lf 100617059360903)) (node (lf 13960249484) (lf 113261912113206) (lf 13960249484) (lf 13960249484)) (node (lf 16175194347) (lf 107764958199876) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 3539297) (lf 8560262128882793775160) (lf 11745239183)) (node (lf 92487031319405306755432466) (lf 1008908577555300376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134154915823812) (lf 9298167932724164952142) (lf 134154915823812) (lf 134154915823812)) (node (lf 8121147479) (lf 91268592222216) (lf 8121147479) (lf 8121147479))) (node (node (lf 3691192343) (lf 107214597963800) (lf 3691192343) (lf 3691192343)) (node (lf 94300641436780481776877592) (lf 837755300651417628) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1826911) (lf 12819005460) (lf 1826911) (lf 1826911)) (node (lf 140754468946108) (lf 7674692288364302270476) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 846764701413228692) (lf 14362894422) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 869299194305118368) (lf 9297978763947629002798) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 7986798631) (lf 13154902084) (lf 7986798631) (lf 7986798631)) (node (lf 3178765) (lf 107763548586026) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3326221) (lf 118758665027626) (lf 155653)) (node (lf 270351) (lf 16107044931) (lf 270351) (lf 270351)) (node (lf 1597507) (lf 864786794020339758) (lf 1597507) (lf 1597507)) (node (lf 15638257831) (lf 14966931530) (lf 15638257831) (lf 15638257831))) (node (node (lf 92918464454791) (lf 3350935) (lf 118760812511306) (lf 92918464454791)) (node (lf 1035927981128999046) (lf 864770301345923088) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 100949364644900102929465358) (lf 138550679928886) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 1004413780866187334) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3309923) (lf 1044936275868319800) (lf 13892706439)) (node (lf 133603213598867) (lf 1008911876090232856) (lf 133603213598867) (lf 133603213598867)) (node (lf 134154915709076) (lf 1080981566367072342) (lf 134154915709076) (lf 134154915709076)) (node (lf 7986667575) (lf 7453250292487068925960) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 1597464) (lf 14429642899) (lf 14429642899)) (node (lf 105565532897448) (lf 8855301932278463594524) (lf 105565532897448) (lf 105565532897448)) (node (lf 1843423) (lf 1004410478975811604) (lf 1843423) (lf 1843423)) (node (lf 1056879) (lf 9002920912068589207564) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1597587) (lf 3490073) (lf 103366038880306) (lf 1597587)) (node (lf 1237135) (lf 1135030264486920288) (lf 1237135) (lf 1237135)) (node (lf 1613957) (lf 9298239972726016966702) (lf 1613957) (lf 1613957)) (node (lf 13282160193960349040680) (lf 1826924) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 5033517067) (lf 3260743) (lf 14496268376) (lf 5033517067)) (node (lf 15637881001) (lf 756690501989793816) (lf 15637881001) (lf 15637881001)) (node (lf 1712209) (lf 9298167921729048674362) (lf 1712209) (lf 1712209)) (node (lf 1153054011731804368) (lf 1044946171204460618) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 114909770817677) (lf 3441009) (lf 945859282015502396) (lf 114909770817677)) (node (lf 11363464596172608782356) (lf 1008926169741606936) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 118211661586583) (lf 1004400582565707784) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 7969795155348894924808) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 84628054252200188107210772) (lf 963877533110681628) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 9224227824150620029098) (lf 8855419025868775440412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1013431976446263456) (lf 12819152934) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 2056415) (lf 9932865556) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1220741) (lf 3309863) (lf 127555697705016) (lf 1220741)) (node (lf 6510092321) (lf 6862891436130552741904) (lf 6510092321) (lf 6510092321)) (node (lf 8486466157489704943750) (lf 1135009369000722484) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7315742763) (lf 1004413779926663224) (lf 7315742763) (lf 7315742763))) (node (node (lf 1206980094371930122) (lf 3162451) (lf 8560172053591711318066) (lf 1206980094371930122)) (node (lf 129205167022219) (lf 95661001654296) (lf 129205167022219) (lf 129205167022219)) (node (lf 1728595) (lf 9298239982621621616704) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 1099000918718709842) (lf 16846332147) (lf 16846332147))) (node (node (lf 82814444134824463330082835) (lf 3473785) (lf 9002956974950468698186) (lf 82814444134824463330082835)) (node (lf 135801968418983) (lf 6715398554930970476572) (lf 135801968418983) (lf 135801968418983)) (node (lf 15101272279) (lf 666609717040283660) (lf 15101272279) (lf 15101272279)) (node (lf 16980599003) (lf 6789068428839538032652) (lf 16980599003) (lf 16980599003))) (node (node (lf 14698127515) (lf 107214597963828) (lf 14698127515) (lf 14698127515)) (node (lf 12953559227) (lf 1134999473396023336) (lf 12953559227) (lf 12953559227)) (node (lf 1990885) (lf 11409023018) (lf 1990885) (lf 1990885)) (node (lf 8657969249) (lf 8560136008302017871892) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 11208417415) (lf 3309875) (lf 115461874925636) (lf 11208417415)) (node (lf 56628003282983) (lf 783705508053106704) (lf 56628003282983) (lf 56628003282983)) (node (lf 129206509461643) (lf 1008923970718318644) (lf 129206509461643) (lf 129206509461643)) (node (lf 1639378441399517284) (lf 1004411581708681284) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171471) (lf 3195229) (lf 7969903268128231079992) (lf 1171471)) (node (lf 855780147877691534) (lf 123151745187864) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206034056095482002) (lf 131956428636256) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676557187077582389300) (lf 6936606350433440595976) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10182728842672787832836) (lf 3539327) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136281) (lf 1134992876326256668) (lf 66524279136281) (lf 66524279136281)) (node (lf 1126021967331868826) (lf 945832893937762316) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329235005) (lf 127552744914956) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 51131384569869) (lf 107214598504502) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564859) (lf 819750793317351470) (lf 1564859) (lf 1564859)) (node (lf 16443580645) (lf 93465736896554) (lf 16443580645) (lf 16443580645)) (node (lf 3285391) (lf 127554489745446) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3457297) (lf 134151828045866) (lf 155655)) (node (lf 778267) (lf 1597560) (lf 778267) (lf 778267)) (node (lf 680003) (lf 123156980039726) (lf 680003) (lf 680003)) (node (lf 16577781927) (lf 14094426194) (lf 16577781927) (lf 16577781927))) (node (node (lf 92368171745412) (lf 3473729) (lf 134153975529546) (lf 92368171745412)) (node (lf 57728185999399) (lf 119856431841296) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405666967755) (lf 9298167919530025418806) (lf 131405666967755) (lf 131405666967755)) (node (lf 8855513644349823500462) (lf 122608834805830) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9346855575561) (lf 3228009) (lf 891816086486958140) (lf 9346855575561)) (node (lf 133053390676114) (lf 14362001432) (lf 133053390676114) (lf 133053390676114)) (node (lf 65426915254343) (lf 1135026961187274842) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577781943) (lf 103363220307976) (lf 16577781943) (lf 16577781943))) (node (node (lf 963870385950048390) (lf 123158389325848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 67624059232299) (lf 117658213859356) (lf 67624059232299) (lf 67624059232299)) (node (lf 1843297) (lf 1004413777510744084) (lf 1843297) (lf 1843297)) (node (lf 1007711) (lf 91269397528596) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1409359877) (lf 3473693) (lf 11946131506) (lf 1409359877)) (node (lf 1826959) (lf 79168327057424) (lf 1826959) (lf 1826959)) (node (lf 12027664488512300269574) (lf 12214255668) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 132506789404841) (lf 16376389748) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 13624254603) (lf 3195211) (lf 15570108508) (lf 13624254603)) (node (lf 1400875) (lf 864776894657298456) (lf 1400875) (lf 1400875)) (node (lf 62128917192721) (lf 113262583201856) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731804368) (lf 1004418179583852624) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 936828446616682632) (lf 3539313) (lf 8560262131081817030716) (lf 936828446616682632)) (node (lf 11363716799950966136852) (lf 123153356161048) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 9076798002144061472918) (lf 882780300131205128) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 113643491687329514818043960) (lf 7748461248061741924360) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1269787) (lf 107212853674012) (lf 1269787) (lf 1269787)) (node (lf 1548349) (lf 9298167905236374257692) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 1004406082137194534) (lf 843877) (lf 843877)) (node (lf 2023615) (lf 7674647256766074994708) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1006706695) (lf 3162411) (lf 108864268189756) (lf 1006706695)) (node (lf 12953329809) (lf 8043483056850111528976) (lf 12953329809) (lf 12953329809)) (node (lf 12175328519692063694914) (lf 105561169854516) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7181262891) (lf 972878680957845560) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940491) (lf 3342675) (lf 7305757431078695960632) (lf 9731940491)) (node (lf 12684976269) (lf 11677319192) (lf 12684976269) (lf 12684976269)) (node (lf 12470512453668972421186) (lf 131955220676686) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880243) (lf 122610042896472) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 3219847) (lf 1099005860212736104) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 8855220867485170778140) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 67626206978131) (lf 9395757068) (lf 67626206978131) (lf 67626206978131)) (node (lf 16846250203) (lf 93467883945996) (lf 16846250203) (lf 16846250203))) (node (node (lf 14698111115) (lf 548916) (lf 14698111115) (lf 14698111115)) (node (lf 16980091067) (lf 8264979106917989695528) (lf 16980091067) (lf 16980091067)) (node (lf 1892547) (lf 1004406082405629994) (lf 1892547) (lf 1892547)) (node (lf 17249050849) (lf 972858890620960788) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1122313) (lf 3359031) (lf 13154222148) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 9664102416) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13624713357) (lf 1135030259721961524) (lf 13624713357) (lf 13624713357)) (node (lf 7584211047) (lf 1004417079266902084) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3318163) (lf 936849883737489464) (lf 5301739535)) (node (lf 8781505959233624260750) (lf 864791188308672536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16443400389) (lf 138554572243056) (lf 16443400389) (lf 16443400389)) (node (lf 13724936103172250566708) (lf 9002641686692668473352) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 10182836931263069331460) (lf 13087408144) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 31339638497305) (lf 8264961085922410414108) (lf 31339638497305) (lf 31339638497305)) (node (lf 53332555816989) (lf 76972190040076) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 7453313345080875483148) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 85837127663781805736280076) (lf 1008913531397734458) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 11806208975238779568160) (lf 1135002771930906670) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 2007269) (lf 14966734898) (lf 2007269) (lf 2007269)) (node (lf 3350935) (lf 7305739406784581795878) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3178773) (lf 8560118005998136262698) (lf 1106053)) (node (lf 1319063) (lf 1008919579315667022) (lf 1319063) (lf 1319063)) (node (lf 1728707) (lf 927837188803641390) (lf 1728707) (lf 1728707)) (node (lf 66528037642343) (lf 778332) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1006739467) (lf 3178821) (lf 127557308317776) (lf 1006739467)) (node (lf 1333122668064743462) (lf 138548129792016) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 131405666967695) (lf 8855301948771138011194) (lf 131405666967695) (lf 131405666967695)) (node (lf 70926084186217) (lf 936859779543466058) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10035172900632860393480) (lf 3195245) (lf 909830486070214716) (lf 10035172900632860393480)) (node (lf 64325255864371) (lf 983064) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038939215151174) (lf 1135039055815180400) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528440295513) (lf 114358336749576) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 48929945346057) (lf 878297595318222876) (lf 48929945346057) (lf 48929945346057)) (node (lf 94905178124558541550665754) (lf 10469965852) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537232) (lf 1004421474092253204) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 115457138689183988937637950) (lf 101165002326036) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 4630683653) (lf 3440927) (lf 103366441533496) (lf 4630683653)) (node (lf 2214830097) (lf 9663873040) (lf 2214830097) (lf 2214830097)) (node (lf 127008023109831) (lf 100063611633716) (lf 127008023109831) (lf 127008023109831)) (node (lf 1080992019110461608) (lf 1004411580500721714) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 13624500363) (lf 3342667) (lf 134155988795496) (lf 13624500363)) (node (lf 10994736881380117200906) (lf 1080949679992307736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 16174948559) (lf 131954281152576) (lf 16174948559) (lf 16174948559)) (node (lf 7852679251) (lf 114356457824336) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 3228021) (lf 1098981670956793916) (lf 1204243)) (node (lf 65424633258023) (lf 756690502795198492) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332287348761) (lf 936823495659749384) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615731) (lf 891787499184635912) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959644179) (lf 11274616867) (lf 3959644179) (lf 3959644179)) (node (lf 33539064504349) (lf 783718697629237288) (lf 33539064504349) (lf 33539064504349)) (node (lf 942183) (lf 1004418176765280294) (lf 942183) (lf 942183)) (node (lf 2105473) (lf 7674674278363839266836) (lf 2105473) (lf 2105473)))) (node (node (node (lf 4764917767) (lf 3326251) (lf 118759872987196) (lf 4764917767)) (node (lf 319523) (lf 9297861653864642740240) (lf 319523) (lf 319523)) (node (lf 99740291233317385788735498) (lf 14630469684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846250155) (lf 1099000916973879352) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731940485) (lf 3539287) (lf 7969840217733447778360) (lf 9731940485)) (node (lf 25841409253391) (lf 95665565057048) (lf 25841409253391) (lf 25841409253391)) (node (lf 14698602707) (lf 123159664394326) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056519836713138) (lf 14966161500) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 3506557) (lf 14161240211) (lf 14161240211)) (node (lf 31339772813353) (lf 837755296490618908) (lf 31339772813353) (lf 31339772813353)) (node (lf 67626072694811) (lf 1004400582834143244) (lf 67626072694811) (lf 67626072694811)) (node (lf 2072701) (lf 103363488743436) (lf 2072701) (lf 2072701))) (node (node (lf 15944730714125) (lf 119859854393396) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472861) (lf 119858042454056) (lf 139101174472861) (lf 139101174472861)) (node (lf 1089999768121016514) (lf 1004411579963850794) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17248821441) (lf 103365233573926) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 13745036271621) (lf 3522871) (lf 115462009143366) (lf 13745036271621)) (node (lf 127005338443943) (lf 1080943082922737680) (lf 127005338443943) (lf 127005338443943)) (node (lf 114362766885004) (lf 105565330604086) (lf 114362766885004) (lf 114362766885004)) (node (lf 7449927727) (lf 107758515617860) (lf 7449927727) (lf 7449927727))) (node (node (lf 5301985295) (lf 3473761) (lf 945857082992246840) (lf 5301985295)) (node (lf 63225878454323) (lf 100063611633688) (lf 63225878454323) (lf 63225878454323)) (node (lf 14564237461) (lf 963883578008715342) (lf 14564237461) (lf 14564237461)) (node (lf 2023543) (lf 7748299118475156291592) (lf 2023543) (lf 2023543))) (node (node (lf 1237015) (lf 3489947672) (lf 1237015) (lf 1237015)) (node (lf 66524816023593) (lf 8043618171436002656284) (lf 66524816023593) (lf 66524816023593)) (node (lf 1567305453124927516) (lf 747678908379611156) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 141304224719037) (lf 828739303424589836) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 103914654638229) (lf 12885450816) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705568800) (lf 8264961095818015064110) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986815079) (lf 12819333180) (lf 7986815079) (lf 7986815079)) (node (lf 3260681) (lf 97867943788586) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1138823) (lf 3293461) (lf 7969903260431649685546) (lf 1138823)) (node (lf 1269911) (lf 117660831383638) (lf 1269911) (lf 1269911)) (node (lf 1459221259480481796) (lf 8855446057362144362542) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66527500738601) (lf 15571083368) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2885804043) (lf 3293509) (lf 14093615186) (lf 2885804043)) (node (lf 101716168335497) (lf 1008885489422041104) (lf 101716168335497) (lf 101716168335497)) (node (lf 8191291231262545068174) (lf 12483231802) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577380161132323209296) (lf 972888576562495562) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10035389081661512712200) (lf 3342701) (lf 936852082760745020) (lf 10035389081661512712200)) (node (lf 33538930286613) (lf 1080977167783411736) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 860264503768612872) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528306077785) (lf 127552476479496) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 48932092846101) (lf 878301993364799516) (lf 48932092846101) (lf 48932092846101)) (node (lf 138001394393267) (lf 8855364982673246896156) (lf 138001394393267) (lf 138001394393267)) (node (lf 106390194929471083827036192) (lf 81371108990996) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105567) (lf 111060607123476) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 114361557975096) (lf 13221568645)) (node (lf 4362346521) (lf 79172890460176) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575865442498) (lf 927843783054671924) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1925227) (lf 860290895269298232) (lf 1925227) (lf 1925227))) (node (node (lf 15944059559941) (lf 3490127) (lf 8560118010396182773810) (lf 15944059559941)) (node (lf 15772016811) (lf 11274616856) (lf 15772016811) (lf 15772016811)) (node (lf 16175079633) (lf 8043744292016778559552) (lf 16175079633) (lf 16175079633)) (node (lf 8255332435) (lf 115455097012306) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570207763) (lf 3375481) (lf 1044942872938086468) (lf 5570207763)) (node (lf 101717107957911) (lf 8043537106642709839900) (lf 101717107957911) (lf 101717107957911)) (node (lf 1549291054346977304) (lf 122604674056200) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 8255332411) (lf 8560262102494514708488) (lf 8255332411) (lf 8255332411))) (node (node (lf 85232590957988797898440714) (lf 95665565057059) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 68723839311925) (lf 864783491727261736) (lf 68723839311925) (lf 68723839311925)) (node (lf 942147) (lf 1044957720237375526) (lf 942147) (lf 942147)) (node (lf 8658067521) (lf 7674692292762348781588) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 11208302727) (lf 3506479) (lf 134153036005436) (lf 11208302727)) (node (lf 1876137) (lf 7084333429808762830864) (lf 1876137) (lf 1876137)) (node (lf 15772377291) (lf 16912449588) (lf 15772377291) (lf 15772377291)) (node (lf 68727060930661) (lf 936852082962071612) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 10537246853) (lf 3359067) (lf 9002857885863061717048) (lf 10537246853)) (node (lf 11142328850567594852366) (lf 105557411659800) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 14698569875) (lf 123159932829786) (lf 14698569875) (lf 14698569875)) (node (lf 68727329415221) (lf 134155384815724) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 15944596496403) (lf 3408255) (lf 15944596496403) (lf 15944596496403)) (node (lf 35737953558553) (lf 963856087936040988) (lf 35737953558553) (lf 35737953558553)) (node (lf 120410684874907) (lf 891789698409218060) (lf 120410684874907) (lf 120410684874907)) (node (lf 70926889558125) (lf 114358605185036) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 51129505521685) (lf 878304194132918326) (lf 51129505521685) (lf 51129505521685)) (node (lf 516155) (lf 138549740404776) (lf 516155) (lf 516155)) (node (lf 7047258181) (lf 945860936517435434) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 114360350015526) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9740061023700435124228) (lf 3440955) (lf 13288439878) (lf 9740061023700435124228)) (node (lf 127005875364007) (lf 9297978747454954586128) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 117659958689846) (lf 1695823) (lf 1695823)) (node (lf 16175194343) (lf 107759388057668) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3162467) (lf 972878681830260792) (lf 13892722831)) (node (lf 92487031319406406267060242) (lf 1080966172666970136) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 118761350267028) (lf 1080977168320561230) (lf 118761350267028) (lf 118761350267028)) (node (lf 8121147447) (lf 7969741112153366380552) (lf 8121147447) (lf 8121147447))) (node (node (lf 5838675991) (lf 107214866432024) (lf 5838675991) (lf 5838675991)) (node (lf 106115288719529) (lf 9297996768450533867548) (lf 106115288719529) (lf 106115288719529)) (node (lf 794719) (lf 9932890132) (lf 794719) (lf 794719)) (node (lf 139105000128700) (lf 7969840193544191967244) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 846764701413228684) (lf 15033172003) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1153027620231151800) (lf 102266258800686) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 6912794663) (lf 13154115652) (lf 6912794663) (lf 6912794663)) (node (lf 3195149) (lf 108863060230186) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 286725) (lf 3375377) (lf 11409260586) (lf 286725)) (node (lf 778273) (lf 16107724912) (lf 778273) (lf 778273)) (node (lf 565315) (lf 113261375242286) (lf 565315) (lf 565315)) (node (lf 16040911047) (lf 13959299135) (lf 16040911047) (lf 16040911047))) (node (node (lf 92918464454789) (lf 3375425) (lf 13556744266) (lf 92918464454789)) (node (lf 1035927981531652230) (lf 9298023783451228373008) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 100949364644900102929432590) (lf 8855401025763917086774) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 1004418178912763974) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3342691) (lf 9003056044246666379320) (lf 13892968591)) (node (lf 102266796662930) (lf 105561169854488) (lf 102266796662930) (lf 102266796662930)) (node (lf 1761367) (lf 8855446081551400173658) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 7748398197666958622728) (lf 16577880279) (lf 16577880279))) (node (node (lf 12282159239) (lf 113262784528408) (lf 12282159239) (lf 12282159239)) (node (lf 12886417576) (lf 864776898415689756) (lf 12886417576) (lf 12886417576)) (node (lf 1827035) (lf 891794096455729172) (lf 1827035) (lf 1827035)) (node (lf 1056863) (lf 936825694481678348) (lf 1056863) (lf 1056863)))) (node (node (node (lf 873778601320824964) (lf 3244315) (lf 107764085456946) (lf 873778601320824964)) (node (lf 1564823) (lf 138546787581987) (lf 1564823) (lf 1564823)) (node (lf 1630279) (lf 1135002771931463726) (lf 1630279) (lf 1630279)) (node (lf 13282196222757368004648) (lf 16375513151) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9597722763) (lf 3293511) (lf 127557845188696) (lf 9597722763)) (node (lf 15637749897) (lf 783712100156669976) (lf 15637749897) (lf 15637749897)) (node (lf 62128917192783) (lf 1080966173204283450) (lf 62128917192783) (lf 62128917192783)) (node (lf 140753663541480) (lf 111057922941002) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 114909770817673) (lf 3457393) (lf 8560235109484052758588) (lf 114909770817673)) (node (lf 11363716799950966136882) (lf 119854821228568) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 9076798002144061571270) (lf 1004403881100640264) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643749955258445950943320) (lf 6936804508817045258248) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 84628054252196339615170568) (lf 981891931620196380) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 9224227824150620029082) (lf 981870488727535644) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1153045214564909216) (lf 14966636582) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056383) (lf 127553281785876) (lf 2056383) (lf 2056383)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 12348915768) (lf 13221666949)) (node (lf 10805813393) (lf 7084252365015470014480) (lf 10805813393) (lf 10805813393)) (node (lf 1663051) (lf 12885426228) (lf 1663051) (lf 1663051)) (node (lf 7449960523) (lf 1004418177973239864) (lf 7449960523) (lf 7449960523))) (node (node (lf 1206980094170578948) (lf 3227987) (lf 9002947954557074407474) (lf 1206980094170578948)) (node (lf 1053944579064422538) (lf 819750793317302296) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 63228026216531) (lf 117661569302606) (lf 63228026216531) (lf 63228026216531)) (node (lf 16443662547) (lf 118753631895640) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 3506553) (lf 1098992666073202768) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 95667980976156) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15034163414) (lf 747674510333100044) (lf 15034163414) (lf 15034163414)) (node (lf 16980598971) (lf 7674512144379207122956) (lf 16980598971) (lf 16980598971))) (node (node (lf 12550627475) (lf 107214866432052) (lf 12550627475) (lf 12550627475)) (node (lf 106115557187741) (lf 100066832859176) (lf 106115557187741) (lf 106115557187741)) (node (lf 1876163) (lf 12819185706) (lf 1876163) (lf 1876163)) (node (lf 8657969217) (lf 936830092528189460) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 13355901063) (lf 3375413) (lf 118760409858116) (lf 13355901063)) (node (lf 56628540203047) (lf 819734300642934800) (lf 56628540203047) (lf 56628540203047)) (node (lf 8634058124478159274122) (lf 1008926169741606964) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1639378441600868452) (lf 909834883244310596) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1140973579) (lf 3244381) (lf 909828287046959160) (lf 1140973579)) (node (lf 1071961176664260774) (lf 131948911951896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14564352197) (lf 15033368672) (lf 14564352197) (lf 14564352197)) (node (lf 13724936103172250681396) (lf 7748263089678137262088) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 10182836931263069331474) (lf 1597475) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 35737953542185) (lf 6863008536317934354460) (lf 35737953542185) (lf 35737953542185)) (node (lf 1126021967331803290) (lf 1004418175020449804) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68726792364093) (lf 9396125708) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 85835946946058649289785356) (lf 1135014320695902262) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1564855) (lf 864786790262145070) (lf 1564855) (lf 1564855)) (node (lf 15638241477) (lf 1099000916034355242) (lf 15638241477) (lf 15638241477)) (node (lf 3293443) (lf 11140956198) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 155659) (lf 3490065) (lf 7453313361573549899818) (lf 155659)) (node (lf 188431) (lf 16912449571) (lf 188431) (lf 188431)) (node (lf 1614019) (lf 131953073193006) (lf 1614019) (lf 1614019)) (node (lf 15503777959) (lf 14966997074) (lf 15503777959) (lf 15503777959))) (node (node (lf 92368641532038) (lf 3506497) (lf 115462680232016) (lf 92368641532038)) (node (lf 57727112241161) (lf 123154966773776) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912858300559) (lf 1080963974181027894) (lf 114912858300559) (lf 114912858300559)) (node (lf 1974385) (lf 108858899685446) (lf 1974385) (lf 1974385))) (node (node (lf 44531361898505) (lf 3260777) (lf 8560181066288524214332) (lf 44531361898505)) (node (lf 1089973376620322962) (lf 14630469656) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 48934106488855) (lf 1080987063925211232) (lf 48934106488855) (lf 48934106488855)) (node (lf 16577650871) (lf 107761266884616) (lf 16577650871) (lf 16577650871))) (node (node (lf 13745439023113) (lf 131954482479128) (lf 13745439023113) (lf 13745439023113)) (node (lf 67623924949035) (lf 119857237147676) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555800657) (lf 936830092729516052) (lf 53332555800657) (lf 53332555800657)) (node (lf 974959) (lf 93468420816916) (lf 974959) (lf 974959)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 127555295051826) (lf 4630585349)) (node (lf 8191210140627507527822) (lf 819734300642705424) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 963870381587218484) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789388457) (lf 1004406082942500914) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 11476787339) (lf 3244363) (lf 884828) (lf 11476787339)) (node (lf 58827831894059) (lf 10469212184) (lf 58827831894059) (lf 58827831894059)) (node (lf 1513271053890756686) (lf 117660629778496) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 140753663492304) (lf 1004421478118785104) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 936836693155233932) (lf 3539315) (lf 9002983988851651575868) (lf 936836693155233932)) (node (lf 1499191) (lf 1135030259721961496) (lf 1499191) (lf 1499191)) (node (lf 9076798001593970114710) (lf 1004410478170505224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 113643749955258445145505848) (lf 828737104401334280) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1946378259) (lf 1135014318951071772) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026805) (lf 1080949680529866780) (lf 35738222026805) (lf 35738222026805)) (node (lf 876645) (lf 1004410480183771174) (lf 876645) (lf 876645)) (node (lf 1958111) (lf 8560090972305744085012) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1543577607) (lf 3244331) (lf 111063291478076) (lf 1543577607)) (node (lf 15100813457) (lf 8264843985735028801552) (lf 15100813457) (lf 15100813457)) (node (lf 12175256455500754599946) (lf 1135012667535654964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943819) (lf 1004421476508172344) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246859) (lf 3359063) (lf 7453331383668640809016) (lf 10537246859)) (node (lf 1548429) (lf 981880382318559256) (lf 1548429) (lf 1548429)) (node (lf 12470404365078690807826) (lf 13825409102) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315731) (lf 1099000919121363032) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 3375485) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 783712105122873372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278171) (lf 12818939916) (lf 51133398278171) (lf 51133398278171)) (node (lf 16846250171) (lf 6789167508031340363788) (lf 16846250171) (lf 16846250171))) (node (node (lf 14698373275) (lf 1597492) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021021) (lf 105564391079976) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990891) (lf 882810541734133802) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 93469628776486) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 13745036271623) (lf 3408183) (lf 134153572876356) (lf 13745036271623)) (node (lf 88859811120685952352403462) (lf 927820693310439440) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027366541) (lf 1135039055815114804) (lf 14027366541) (lf 14027366541)) (node (lf 7584211023) (lf 945863680263340100) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154239499) (lf 3375457) (lf 936849884811231288) (lf 3154239499)) (node (lf 1466419) (lf 12214255640) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 16912449656) (lf 14161584277) (lf 14161584277)) (node (lf 16980549875) (lf 81372987424776) (lf 16980549875) (lf 16980549875))) (node (node (lf 10537312403) (lf 1008913528579162128) (lf 10537312403) (lf 10537312403)) (node (lf 66524279119913) (lf 9297978754052024352796) (lf 66524279119913) (lf 66524279119913)) (node (lf 68725718605853) (lf 1044940126306500620) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672121417788) (lf 7674674273965792755724) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 85837127663781805736230924) (lf 107214866939962) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 11806492703664705601592) (lf 100067235512366) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1876165) (lf 12348547128) (lf 1876165) (lf 1876165)) (node (lf 3178761) (lf 846767995585265702) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138821) (lf 3195157) (lf 7453331375972059414570) (lf 1138821)) (node (lf 1319055) (lf 113262784872526) (lf 1319055) (lf 1319055)) (node (lf 1613893) (lf 8265105211006091182126) (lf 1613893) (lf 1613893)) (node (lf 62129454243881) (lf 1826908) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812045835) (lf 3195205) (lf 13959528528) (lf 1812045835)) (node (lf 12416524455) (lf 927820696129224720) (lf 12416524455) (lf 12416524455)) (node (lf 131405532717255) (lf 119859250413626) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722695761) (lf 1004417079669555274) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389073414974177288) (lf 3244397) (lf 9002920938456868274236) (lf 10035389073414974177288)) (node (lf 33538661834773) (lf 16912449560) (lf 33538661834773) (lf 33538661834773)) (node (lf 103366625961301253300994070) (lf 122605479125012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 66528440164409) (lf 115457848393736) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 18143619751945) (lf 85765396914204) (lf 18143619751945) (lf 18143619751945)) (node (lf 94905178124558541550600218) (lf 138548935098396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106389051217826615441096736) (lf 81370236551188) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 2105595) (lf 103364025614356) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3473695) (lf 107764488110136) (lf 9463472261)) (node (lf 4362346525) (lf 927820693310210064) (lf 4362346525) (lf 4362346525)) (node (lf 118211393151111) (lf 1135007169977434164) (lf 118211393151111) (lf 118211393151111)) (node (lf 128108541542568) (lf 909824987639660594) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 7453250302387237781643) (lf 3359055) (lf 16375513196) (lf 7453250302387237781643)) (node (lf 90068884532267569981440010) (lf 85769960259608) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14027448465) (lf 12885884992) (lf 14027448465) (lf 14027448465)) (node (lf 7852679219) (lf 122609506025552) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 3277173) (lf 1044938474891575356) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 6862945485923151052828) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882073) (lf 1004418174752014344) (lf 66526426882073) (lf 66526426882073)) (node (lf 8389615723) (lf 909801897694150664) (lf 8389615723) (lf 8389615723))) (node (node (lf 6107127827) (lf 11274838056) (lf 6107127827) (lf 6107127827)) (node (lf 68723570860085) (lf 95668786282536) (lf 68723570860085) (lf 68723570860085)) (node (lf 843843) (lf 1004421475300212774) (lf 843843) (lf 843843)) (node (lf 8658067577) (lf 828743701471100948) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 4765048839) (lf 3359023) (lf 12617220156) (lf 4765048839)) (node (lf 352291) (lf 756683905725431824) (lf 352291) (lf 352291)) (node (lf 14698537163) (lf 15033172020) (lf 14698537163) (lf 14698537163)) (node (lf 15772246187) (lf 882808887433527356) (lf 15772246187) (lf 15772246187))) (node (node (lf 10537279629) (lf 3178841) (lf 846777891189915704) (lf 10537279629)) (node (lf 61026049810471) (lf 1135002771930857496) (lf 61026049810471) (lf 61026049810471)) (node (lf 16309215443) (lf 131955757547606) (lf 16309215443) (lf 16309215443)) (node (lf 2007157) (lf 134155384815708) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 3539325) (lf 14161436819) (lf 14161436819)) (node (lf 31339772813337) (lf 864776894657495068) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584825608357357961242) (lf 860288693293219852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727732084845) (lf 107761535320076) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 33537051025429) (lf 123158389325876) (lf 33537051025429) (lf 33537051025429)) (node (lf 16980091037) (lf 123156577386536) (lf 16980091037) (lf 16980091037)) (node (lf 1876069) (lf 909820589593149482) (lf 1876069) (lf 1876069)) (node (lf 1157563658807279808) (lf 107763280150566) (lf 1157563658807279808) (lf 1157563658807279808)))) (node (node (node (lf 22541666230281) (lf 3326265) (lf 118760544075846) (lf 22541666230281)) (node (lf 100616656707719) (lf 1134986279256490000) (lf 100616656707719) (lf 100616656707719)) (node (lf 13960298636) (lf 7896071254737473241142) (lf 13960298636) (lf 13960298636)) (node (lf 7449731119) (lf 122608700588100) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956875) (lf 3490145) (lf 945857084065988664) (lf 9731956875)) (node (lf 63225878470707) (lf 864793387331960856) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443449493) (lf 9298122896727891165262) (lf 16443449493) (lf 16443449493)) (node (lf 8121147507) (lf 666607517815701512) (lf 8121147507) (lf 8121147507))) (node (node (lf 1677910035) (lf 4496719896) (lf 1677910035) (lf 1677910035)) (node (lf 66524816023577) (lf 8264979100320919928860) (lf 66524816023577) (lf 66524816023577)) (node (lf 1567320846287716380) (lf 1004393986301149204) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 140754468946164) (lf 8560117989505461846028) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 6936696433977169445004) (lf 13087801408) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115557171361) (lf 8855256906177794457646) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 14966816828) (lf 7047274567) (lf 7047274567)) (node (lf 3293449) (lf 101166478721066) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3326229) (lf 9002920928561263624234) (lf 1204359)) (node (lf 1269903) (lf 1008926176385433690) (lf 1269903) (lf 1269903)) (node (lf 1459221259480481796) (lf 1008901982096457774) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 66528037642281) (lf 884799) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033287691) (lf 3342661) (lf 127557442535506) (lf 5033287691)) (node (lf 128105521160359) (lf 9298167898639304491024) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125297806) (lf 138550948364346) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577380161132188991568) (lf 1004421477716131914) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 114908697059469) (lf 3211631) (lf 8560226102284798001212) (lf 114908697059469)) (node (lf 64325524332597) (lf 981902372551442456) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804250415315) (lf 630578720997998600) (lf 135804250415315) (lf 135804250415315)) (node (lf 66528306077753) (lf 9127690248) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 48930482233353) (lf 878304192388087836) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816351084699) (lf 927827293198991388) (lf 102816351084699) (lf 102816351084699)) (node (lf 141302345441489) (lf 122605479493652) (lf 141302345441489) (lf 141302345441489)) (node (lf 2105535) (lf 114359142055956) (lf 2105535) (lf 2105535)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 115461069619256) (lf 10000375941)) (node (lf 6509830169) (lf 6198808649475800924176) (lf 6509830169) (lf 6509830169)) (node (lf 963883583311200390) (lf 981886979388424244) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449976939) (lf 1004406083345154104) (lf 7449976939) (lf 7449976939))) (node (node (lf 9887580933094851559428) (lf 3539279) (lf 828760195219259442) (lf 9887580933094851559428)) (node (lf 12550758539) (lf 981877083783626776) (lf 12550758539) (lf 12550758539)) (node (lf 15101206673) (lf 9298140903429819285568) (lf 15101206673) (lf 15101206673)) (node (lf 7718199347) (lf 122609640112210) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422773267) (lf 3408249) (lf 9003056050843736145988) (lf 3422773267)) (node (lf 135802102669491) (lf 8264898035527627112476) (lf 135802102669491) (lf 135802102669491)) (node (lf 12691900407449987498008) (lf 74774039224328) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 8255135803) (lf 972852293551194120) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537361555) (lf 95665565229102) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 11274715176) (lf 68723839311901) (lf 68723839311901)) (node (lf 106994141370981130044981282) (lf 91266713640998) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034801) (lf 7748479269057321205780) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13355786375) (lf 3522863) (lf 108864805060676) (lf 13355786375)) (node (lf 15302197380) (lf 95667175669776) (lf 15302197380) (lf 15302197380)) (node (lf 14698504331) (lf 1008919572671742004) (lf 14698504331) (lf 14698504331)) (node (lf 13429788193594314408036) (lf 1004421476776607804) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246853) (lf 3391835) (lf 7969876246530466807864) (lf 10537246853)) (node (lf 11142328850567594819598) (lf 426008) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16309182611) (lf 131956025983066) (lf 16309182611) (lf 16309182611)) (node (lf 68727597867109) (lf 5460866824533992112136) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 29138736029715) (lf 3441023) (lf 29138736029715) (lf 29138736029715)) (node (lf 66524816023607) (lf 981870486713958428) (lf 66524816023607) (lf 66524816023607)) (node (lf 138003407790235) (lf 1004411577950584844) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926889492573) (lf 115458116829196) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 33537050976269) (lf 13087719478) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 8265123222106065813544) (lf 516151) (lf 516151)) (node (lf 7852630117) (lf 1004418177033715754) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 115459861659686) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9740061028098481635332) (lf 3506491) (lf 134153707094086) (lf 9740061028098481635332)) (node (lf 819750800968704134) (lf 105562780467216) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 44535523139655) (lf 123157516910646) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194319) (lf 122608700719172) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3195235) (lf 9002983986652628320312) (lf 11745222795)) (node (lf 102816619585683) (lf 1135009369000722456) (lf 102816619585683) (lf 102816619585683)) (node (lf 134154915823764) (lf 8265123247394833252438) (lf 134154915823764) (lf 134154915823764)) (node (lf 7986896983) (lf 747672311108517896) (lf 7986896983) (lf 7986896983))) (node (node (lf 3691175955) (lf 107215269134360) (lf 3691175955) (lf 3691175955)) (node (lf 105565532897448) (lf 105563585773596) (lf 105565532897448) (lf 105565532897448)) (node (lf 778331) (lf 14966489108) (lf 778331) (lf 778331)) (node (lf 140754468896956) (lf 846753701934104588) (lf 140754468896956) (lf 140754468896956))) (node (node (lf 846763051944411276) (lf 15033172035) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 9445602264933595545760) (lf 8264979110216524578862) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16040927463) (lf 14966882372) (lf 16040927463) (lf 16040927463)) (node (lf 3244301) (lf 111062083518506) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p38120 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b843b65273848e035c09742eb87d20baa938c3e304920fea92ed25d24d149be2ee8626a4db0b9c342c6890d0a1752935c5090a8149a612b80990569499e29b853519cd499693281a103363d12932cf7303323d22201c7d50805498e2ee841ea4c30a5c1a58286a4bf119c246847aa4bb468c3fd4c4d9e16044c7a94c359f2a3c2c615c19b20812ba65768ae9189a30ac1bb8c34989b0d741b28c4c95d32bb45748ad906be2b7292dc04502e549663dc876ca4af3f5c147906aa4ab0f9436286c907551076019841ca4a70f9436286c90749494612b80a50569493e36384fc88431784322840704ae026401982b5109a108244ec8ed113949362f7804904bd492e2f686f2903b23b440e524986f21ba2923c40703c2470c8f89245913e207e442881e8ea717242e58752a2e7170c2e28752909f183c8b9484187c61f5412883fe901b1f5425f85a88e031f3c3bd417f895a090c3e2857d0ce20f84075838911de23d44ad89291066215c4ac880d124e490416f811902361a6c34e82ad0bf2014404c802b0c8a176415a8853109e23b449d87e71202210400985bf04da05fc38082110f2a06b439983a8a4871f541288400a48319c41f080eb05b948fe1ea923d8f9e100291dc7bd07e148e62be87c5095a166a91bc24d080148d6203841d8bc21072919cf57059e412a8f0c09923c146b62ef91aca46310442c58589088916ae3ea85aa9f6706840cd8fb2a45f066c0b44861814a0aca099c94b10c104b60998217025948b6022825e8b57161412885aaa45703f4095522982ae139219bc3df066d489e017841d00f648963f88896a4030f6c9005223805e1072910c33b22e5487e013917906060d2a90ec58922f6009c0df822ea437221c90cc95b10ad08ae10c822b025507a62be859b03d2485e478921592a620aa909c69d236a22da908c7430e821752907c64f0d1948361f184028417082c08c520b849a04ca904c6710d39127e2c58107093d481e3a484db0ac948162be82452402166c901c88f11ef23e447b5201848a0fd28ffc73f03760e528fec3e50e9e47ee33d87b28b4f16142d351f984be01240228504a3ef094420151f58da6055c18551f381f60806126812883ff07fc1098200a3bb16fc8ee8664a3e30c6c09d816aa3df17f402b8430816302c42e685c9058e071c01347f1929a1fc28f6c6810d5547ae3a387b2a3d31f2c3bb51e783a605ca8f2c8cf12b620828f1c7610cc9478601581130185477e3ed88948833101c20c51dd9226252c47e51db8ec21baa8ecc6430cc1475e2038420a3ab191433051d38ec6198a8e8c03b0115473e20e8665239b226448bc93b122d471e3b186ea909b471c42651cb922619823f2c7e5126e1baa8e4c70f03160d2a455c8ab238f252c44a51c5803a005c04551c38bc600d421051c18da21d4418651bf827a05aa8dec70f031614aa8ddc40d0d6a04f42694809823625444a988089037248440d51b983c203228d7c17d0df606a439791a1904a23e44a35199896a465633f86aaa323085c10a82eb0f520d328c4c68105d502463a28564811f024400a808e86830d04333c0650509198e33385af0cc51abe08781728d531aa43cd86ae9167190c33247e983421c8451e410f8292051c1174007821e001c3f49195005e41b2423c861129624c241ec627235e20f23f4c02b1ecd001e075810f00ea03b407280072321127e345849e85d30fa4174477f8b161a2c251477d8efa1e5c3bf4007800e22cc3f442e59212189a004c58b093d001e1728009000611b423782cb2002001c84042e5805e0b2c6fd918904c20b9456647ed8fda211a453c8ed114d46468d091992321001e32184512336001a8c8c02b005a46428ccc0ed021e468401585df0012000c7ae84691eb63d8c32184510ec246628dbc7950d3a25648dac95b124546ce49888a1929622aa3edc7db114146c645091af929624228d1c94b1099467645188ac91670b3c16591950bb2464c236846f1166400484987db0c8a1d9c8ce48b38012000c42688ab000e468c7ff4007800e000c32282b28fd300bc00480070006418c165906d1ff6191415988530fd222cc235845120c146b63b1866490ef1fb443b51ab921224c48d348c98fca23228d4c5f7085d242e31387df8fbe242a8d3c6270b6a1b8a8c4c02f231200a48358fd70536097a431c7e510c5228e3ef88a2a34b1c747b451a38c8611428d0c02f00563d5a8cfc8af1276231a8cec9130cc9466e8c58852a33319948cbc8ab1296244a8cac46f212d464e2379050a3233d0c27c8f68a31f1ee434e483f929a20fa8c6c3e905c9462e3f488b2a31317a42f7906aa30f252c41e51859276213a8c1c5f90c4d460608e917f91ea45f6494880ca2f706140c48026a2f3061c0c1802688030f8c20051778e8a07142b2517581d6046a8b9c069050945c62c384b508ae127a8b7c87912b6253a1f9c3db07e545b60a5830aa2d70214043802698f31e7c3cd82bb05d12bb68b58c7906e20d645764c79a2d631e41ab8b06a2d70dac1a9836915e945a60a591678d920c2a8b2c215043a07f28b1c5db0e3e1b8a8b0c217043e07f28afc33b070145762e58301050d456e3cf8797057e0ea28acc79f0f2e070c1d35157a0b61a5c82c5155a0621a5c817515386d20dac4c8515180c20194117441b880e106a8a7c24507e1) (ReplayFast.packedGroup 6 0x11ea970c89112594b7e12784bf0b514b7601d9246a5b74b5c2ce52d9904a223a96bc8f712554b5634082e8a5a71a2c17452d18cee0b7a408c11b10221a72967c8c911354ace3b7927b924223c2936d23924c745fc08d440387c6100a930c89d1069497e02292478bd2097a91dd0471fee40dc2108f52a45f016402d822ea44f1f9c41a5181895a460491c522384222402408c8111259487e2f192b2a40b03b408d51fb8ae216628fbc68105cd47c644088faa3c7055c369830ca3b73c7c2f08f0ea39f1db42ef876e82ff0f940bf42e387d20b8a483c257120d46e6209925ea35f498414151ab87ce487a8d4c407239d469e2ed91a6866b095419a519187d249b20f4c23903d145d62039226a29f14dc8d749658bb646aa4b1c02d245d258601891b892bf177c8ed495d8bbe478a4adc3db24092566017926292a71d0c8fd495187c249ea406c585101925361ed923a9297101c9114943806a491a430c64d10c124ee3e986aa926f08648c8492f8fa247da494c409235123e601a91f087eb0f6c1fa42dd87c20b72158c25705610ad612b82b4856f095c15b42b384ae0aca22ac40b08a923b612091748b3715f42cd442b881210aa218c40908610ce61ef833884db0954136426b84aa09aa137c25504dd0b7e1f082de88a3102c22842db87c20b6a17ec25905f90bee12c82fa91c30f6c8a743f187b60fc21f7c3db07dd0fb61ed83ec912700d420d44d1881a1342216c409085910be204842e8867102421944cd881a1332267c40d099d15662bf8558890b160c24248279126209a448c89311212206449888090eb224c43a485f9126217a408c8931021084647c8210905f23e441748bd91f222f2442c8f911c1203e47c880e904b23e44124013910a004a441c8851105201644288048ff322143fc47e791da1f9a475c8ed11d5200e4768802919723b446549279252249a45dc9291175216e494885a90d7250c43548d1928623420a2c953028924864a9895091bf254c46f487b92a621ea434c95310d123f64ad88fc8fd7256c3f548dd92b62372467c95b119d22de4ad88b690f3256c43c486d92b621b248fc921126d23a649088e891b7248446d41bd927606f2473c93b11cd22be49d88ae8fff24ec3ff4679929a19e246cc94d11b1230e4a688c2906f252c41b47d992961f62462c94b11891e564b08794920b25943ca490392ba1e52480c9630f2923fe4af879491fb25643ca46c1925e1b0233cc91f0cf116fe48185be907724042df483991fe16fa41bc8fd0b7d20d648285be842320e41084833906e0842413c83b0421204e41a82108fd720cc10841bd904e06f20a2c8130289004e3f580128fcf1f9c00947e38fc6004a3f0c7e100251f763ee80128fb31f64009482b847215f42cd88f112a620ac0d881eb12a21cec3b688ef12b621e418d8394a59b119c965c48b08f50e4e1ee8392872b0f741ca439787ba0e5a2abc57f0aad14562c085148a33160428c45178b02145a28dc5810a3512262c18488890f160c243444f8816113a229c40b08a51136205844c89a7103426945998afa16622cac57d0b29165e2be8596a54b0914952529d87ca4a72048c5870121022614c8088a50b0f8c942440384a2100a944c3e5251148863079220a473090c91c52018f924802928c64d24a148a63699228a387101c8e152078496169a8ffc3dd23fd47be20491eea313161c9034c7987d24622173c3e905cd0bb61f482ec8947162c25145618b0e1582233c41308cd12762c5849c8937162c24d44a18b1612821a4c3e706910d361f3834c869f0f9c1a743ab87ca0eaa1d2c3e507490e8e1f283a289cb105427244438822110a297c5890a5d14b62c4852c8a571624295434787ce0d1a1a5c3e7069503fe07f8c78888b104422244418822110221ec411087910fe208843e8a4f162429345298b1214a21fec3e307f90ffe1f183fe87f70f8c1fd51718cfe45c22b4c5870ad115962c385648ac7161c2b145678b0e159a2d2c5850b49168e2c285a28b5316142d452a988224aa2964c5ed245948fe124923ea37b16248de51c987ce4722963c5e50de54b160d292c391e6208e4a18822a58300d48eb52bf82d64af692291d6a577172c379484992862122469c8f911a521c64a18870a5731a0435352b780ee3c2a95ac27f050200542e0825ea5671ba48eb92b1913a24e2957c13b083d4ab61248400a557207449c42e38f660b8c11752a980d2183c22252a7820603fc01352a58afa1f242cc52a39f4a415c0ef8f62a2b7072c8ad435ba5460d6c55e835d178d0d6e1b9835aa5472c0463a8361179d4a860d881eaa53f08e447d81eb1063224c418528f848a4a3a94ec747074916762be859ca537181431b52998cfa19ec2ea529791e625064a18940a52b181431952938f321e843bb441f880e00d40b49245083d4a4658a807715254a3e2be87c90b32480c1f943a787ca0e9a044c03b00ba0222483c645013216fc159890710ab221442a528d80ba0a12945c60d0c121eca17cc25905f14a263a383a6a50f191412b91dca3f71f2c8fd52858f9e0ffa1adcaef06b62c02941c5f700a6189c940c07f24ff24443fbc8ed0fed49f62088603088146d634e8857a36a215a93dc0eb05bd0cd62fd86bb066a16fc13687ed120d0ea61f283a8a4f30f943a383a8a4ef070c0fe52758f6e)) (q (ReplayFast.packedGroup 6 0x1bbc378868484eb0ba417582bd04ea1752a39c5a728e31e64296546f842e0022a36c7d9102a05a29bbc0f526ed51ae3cc87a90d4d4fd62b587390f7608e49ab83c127e951a606c824703f9519e028802f00fe489420d5465839e1d442b253f78f764fdaa31c0f701f2009aa30c7cd0b514bf697e83f4a8bf06c439d8394a8bb0f3493c53d184a24f42a2dc7cd28b30f343bd54578e1a0d3aa2ac7bb0ad6166aa29c3d1080151462b881eca89f05f437d8518a89b21c443e49578772255aa25c87511f55126274852e905b249c4164fb99e66066c7dc4aa1954233aaa23c4a7172551161b2817b28871bf419c52679622499c66a4f4983c607947a45441831614ba99fc23f267d50fe2b58ab8a87b08fc0d4543ba872336429c8b0ca87314cc29a8b14a86f1bec395415182aa0544117543589aa149aa19c017003a0232a18c7c1047e14e499f542f847a0ef43de836907e150b61f281c3045d50ae0e183a8a8532a4c67584ab199d509e3e991989a1f037c212847a99fb4cf40df80269543129c6674a97952e343c55084a919f92a5e54b84ad095633e254bca9d094e2a5aa12c68b020e1282a10ca93284233aaa11c5e323ae4ac4371530582024c12a10c4ad19cd507e0fa810ea83b21ec44453afa75e475aa0dd21b05b94be612292f88ab31cfc2ac541982961b34186541799ce2a4c2548ccea82b070c9445413848249043e38923a432221c1fa463b91fa248a31cc6390b8218ea904c67101d620a4416921922fa249c904420b846a203c417820aa823119c23c540fa2fe0462a06c1810e0a0844439833684f7040c13d82ea906720cc08c4191848615f408d880722fa1fac47a81910b39502e26a852aa813014413653e78d164f9aa03c163046607aaa02c82510e54f4e9e981eaa80700e4045540183060d1a45dc8bb11e94ffe07183cb24ed06fe0df816f03f14ff617891fea7f7052c18353f9831614b29fbc59927eb49ec3b653f387a2490a9f8c0ed01d630529f7c4e50a054ace3dd92b2a7db0bac139827b07054fae95382eaa7c74f8c26a87a10ac94fa620a84130ac54f9e08382eaa7cb083c08d53e389aa158c295845f22f54f8600f8172a7bb115c9ee53df904e22fa9eec7970f364f6e2b393d9843e00229ebc37d241a1e643cd93c2a7ab0f1492153d3905e21fa9e8c7d50b51255e0d8873b12ae07b29e7c82310254f362ee91d6a79701442fc9226905715c441553c985760ba29e3c7df10714f0613882e7231a1ea49e053c5890e12142fb936508a54f0e13882eb278308941a653bf86120c1c0a99188a77b13548de53bb8c1e01a4221534f878a4d3a9dcc2b925a7041c96953b781864ed6402889ea7670ad402887038fce214a0b0c1610e054ec645787e0a75f189c9d6c7df112d4eae03682610c260aaa915c0d924554ea65749034a65f4cbc1fa53a78e9e0b041d4537587ca4dd29d2c039245e009a9d1d27b0b314e86411888b07e94bbe12292eea7270afc9c95397a72e4b7435445178a6a05f42ce851711a223ca9cfc3f3273b07b49cdc82f111d4e660768118a72f0a9c35453138f9a4c4a9a9c5e9054a48b29a7d353057210041098217269d4e5646788ef0b394e4e17f8026a72317a431b41c1837e07048b5521d81a648729c7c17902ee0be443187e2a69b06c49a6538d837e0704013534d87724d329c5c17b03514e26126923ca70f07140fe4833a2fa20ca491c9230d354e160df816f03f54b0e2ce92c303554e0e3cc87a10ef54e06332937f900a24729bec7cd0e8e1dea9bdc29b25914de638387b2a6ef19dc24253758e960e9c9b9c6cd0f654dc63e98400a6df19dc16e536d849249da9b5c79b05d54da6447936791ee16729b2d18b10694d8e01980c6a6c3017c04546558caa0b1a9afc74f07514d7626a85650f4214aa9adc7450ef54d661df87bd07e519d61dc8674a6af15c49aac7bb0b354d4e15c87970f360ea410f931ea6a323d4493917d11de48640758671241348244a8828f02354d3e98f87a307514d3639d8396a6971f44989534987e61dbc9a3c92111114d161128c78a68745c422b81050202158c26e8026a6831d14983c1c5260d4b6e96d869aa67f167496181a8a67b037c0b881f8a6770d3457453398fbe245299bc7cd25bd4cd63a2930ea667490490c8806a6630fc4997d2d903514cb68bc834ca65703d424353298ea215a2381c1af03d5035606a80cd004d19d639d81b107ba15c43dd82390afa23bc4788879242a24841cb839503d607b43b7876d239e026432286b70276198448991a3026620dc15982f90e0619d447e5327895a4bba975c66f25d54c961f992fd02314c8e3a581c7060a0eaa990c0fb263f0ae4174531da5c21a6a4abc76f106320c44ab531b83761cfc1cb455983761562939c0fb24e54c6602e8282a5674acc2cd420b841607b298bc60505054c560be81a8a627092c2d453118c06126a987c4d50ac14c363378484a617087c0955309836615bc39c8558a60f115c2b352f384724bca982c45b016d4c0e22b8785839e1d442b3469f81b604ba34cc69f0f0a1a62980c23725ff1f1c1f952fd901e223a97dc0fb05d14be63e483f2a5ef00ec12f52f583c23e9a979d239242e07b2978c8f710b94bbe3e483f325db480c2cd52eb81da1212974c5e50c6d4b9e493869ca5cb4ac437652e381b6) (q (ReplayFast.packedGroup 6 0x13bc27a958b1d7e3b2474686b50a12534aadac5890b1617e42fb8dbb25523a32ad7d5af1afd56ce2a58dceab631f7c31055af89f256a2ad6c6c92b57052c18655a9817211e2ad3c2a325ed569644f8805018d568ea4f93b524695686393959f928223faacec5850b1233542538cd6ab37226c20d55998ece19142f08664a557015c2fe842ea37f1ad495591beab2f152c3b08ce2ab2b152c5c747e391921f8aa55c645295624d2ac9c8d11025453e1bc914eab2322ac91a558f80be48c2ac6c6430a961132ac5c5890b16553a3f2c7e5113556262e784e4a73f4e7c44f55878eaa1bcaac2c5870b16560e05a865708cd5606364830caaff1a94a234aa19542339aabec5130a22120c2409222aaf7206c079c89b112503c607880f30fb155e69a3876aaaef16242c39554aaeb0d3c1c0543f8f4a1e743bd52aba5561baa594d43f2aea2c942b88b28aaeb15b42b78b2ea6df03d49b75573869a0c22ab8d55f0b3555be9228164aadb14f4ab5c8d9112d506e07a8677283555a609e86b5244d559e3ff87f2aacb1f1c33782410956558e97383f4aac31f1425692392abf4b5c34e555d8f8e0fba973d2e71119556e02e808caab30534272490f923e243a632c53718c9555e0a5925a9c7b1adc09d91d7112a227c44d8133103e38f2aaac4152451554e19782f8aaa316142c485469abf357c9548d48aa9f017c21f554d8f9a481aaa5c751039e0ea29a4c7bd0e724d22aa4c6432a8f1784a8c5545897a4d2aa23d447171550fe558943f156547ae3e591eaaa874eb431255418bba54fe392828d0c4d4c2e109930aaa7b14dc268553b80ae09aaa9cc6052a2d54de2dd84d2aa6b1af435f8394aa67206c4005531827a07842a5949f09a623143fd552f8f461582a96c8cb10c954ae19181df237d54a63a28560aa4f01bc05f552582260322a91c40d0282548604b87d8aa3b026ca8e551f8bee014c217551d8c8611428e3c323238e077c49c881d237d546e26994cf1251545e19d8284aa2b1d1c3bc55138bf25022a5ac5f70c4d52be41f87dca90b0cec185539f903e05a276dc70f2881398665282f1191938f648f82fb11f20ee43754e318f8638361f88dfb9a961caa6eec237273d373e0a186bf09a5372e04982c69af7066c03f4d6f801e0bea6abc6450cc9353e3e1872b07ea352e44889489947328c652856d16f934a69378911113a106268ec91f1231313e3e183f493b3152c26947ed8fda227a4acc26d296a21123d3c5b505f11b96a8b891b0cc9099ea8a8e2904ce0b3c6a74267aa26545471083e707ca0c242e783e9060e008c16389591af61ac409a8e31295e1e9c3cf877904ce373c6ee8edb1b95099e190864504ce1d8c6fa4267870a09541f383e907c62fb46278c3713b2099c1af883712621b924acd5131af60f941f383070612173c1f48023058e1ac409a94851c42545471894af1bf625641678d291c192566203838504aa355c6a582a3054a191468e89591add34a6203838504aa1e9c3cf87791db638f46e582a3054a19146948e6112b32564a6ec5f924c13b6e01a83e507c60c8c3b191c7188a313c49c83b129b939ee0cc841e9c6338c42f185df1cf538c61f283e71c621784a538edaaa33475c8e68660aa2f22748e1551587ca0f9ca5351c78d6a471a718c2ef1c61544e1f283e727f5544638f86e8aa1f19144ae550d8136152c229550b8d2e1892a84c07d24fe1892a83c09b08a14676322919caa0b026c06155038bee189299cc5d90bee1a5c8cec625267219826d2d19d08a10e16a7a8da507ce0f8c6f88297070954060d08b14a9ff00bc8eb922500f953f60cd8b10a9f7229c41a54f98fca2292a7bc291005e227c44b87f90fbe01fc1b2926ea9eb0f9c1f18ae8a9e721c440954f182fa50dca77d1a10349215ea41885712a153b6029807ea9d71c7c62d54e98b9e1bcaa73c309060e172c740c01f050d38c61f283e71d02529c71854e58132030aa71c3e507d2538632b80b5058d4f1e9e38626a9bf191441b54dd903a05aaa6dc64d08a1536614b922ca6cf4d9c43954d782760c6ca5992ab12c552ce2ed831b2965535621885b509a1534e21894d189a2533e46488a4a99b14d468454cb8bb61c7494154c98b0603d410854c791461f72a62ca2f06be28caa59c6b72965530e38e8b14a983183c0348286a97f068403f442b8bee10aaa5ec6970cc152ee02f8442a97302943268452a96f026c06354b5913a475aa59c71d0dd152c64398825034952be1f283e7295b055c369830ea957245c332524990be24121b0c6b702760d8417c886502662074498924902d10d861b08363295305a495586e8a94f1b2418454a587623112a51c95d29434dfc063549f8132031aa4ec64524d1526e1f383e3070152665ab8b5507662d92a4bc71d18b552562fb949380a610c2a48c5f724dd30e61af8c38a91f1afc0a184d095c72b8c2b58aeaa91b074c1ec548b8d6e1ba2a44c03b290f17b412f548587ca0f9c18483070b8a006412f54838ce21a6aa27c537289d52061de894ca8ff0f7439d88fca8fb51f462383b3187551f61db83bd192151ee4368886a8f31f1c992c24126492a26a3c8a89199612ac5474a89895a129c5445479952233342548ce4a8ef2d6462e83b9187513862e5844109c214ba9b9c6d126e51dbe39d876ea793009c95393c8a8eb) (ReplayFast.packedGroup 6 0x78c3b291be9c6b0a5c9264d318bee17e4698955123f1381601a91d7112a04cc09d82f9288a107a68dc5890b16346c9548d189a6317dc2fc8d311d2614c47024d319caa17dc2fc85ad0b6a17c42c485871d0a38cc20a922909e213b43638d770aa6139401a8135003e475c20f9231112a066c6d88d311c6a04cc7434e859d0a17ac72a85f70bf217c4024825f1d530a5c748cdf71b613a363f888169d0f554c6f14e85898a14c430984fd1d07056c6bf4e558c2639546bf4e779c6a4aa46d44e55aaa217dc2fc91f91bce0674720c725162938ce2c4858b1b6a4aa47434e258c2635fa707c5890b1634c49548d229c0b17dc2fc949723f137de2c4858b0879379e2c4858b1c824aa46d54d5f8b12162c6af4de3853a4a326f0ceaf1d1a3a22632c7f911512b865708c6515c92b86299853915c1377e19d83089bab161c2c580ad08cd243e374890f0c45374e2c58ec31d5a3a6c743869708fe33326e4c2432301368e12b85d929bd35fe02a87a50f3a35fc3bd82cf1aa535fe02a8d7f1aa60b3c7128e170ece37da6bfc0551c3a1ebc3ce86a71afd36860d28d99a5b20fc26bfc5850b0e354c7128e17059e0b2c2ec8df71b923664702846b01c635fc7054d998c8a22cc05289132346228492884530716152c6f695771c1d364e1b48c5a9aff1a5c323c64717610b960f280c680ab35fc71282e500a9188632d86208b7b4eb493742e59b263874ac28d9905ca374c0198de30bb216242c591d71136225c48f87df0b7a1d7c6f392c905124ebca4885f91a1737549548da28ebf1d8437145bd9ba600cc2ec85b50d624ebc76b82891bbe4b2435a8e2c85cb36646c98e1d0bb2095c3af85bd0b6a1ac476b8da11c5a4b241448de11ce2342c1724de18b6a176401993ae94530e24210475f9b32364c70e85d90f4a1e743af87771452376c74895b49453191412b85d90aa639dc7418761145247723afc64504ae176496482891bc23b5c7198645013217642bd80331caa17cc2fa85f92b6a475c8d48421112a227c3af875907ba468c40289050566539442f89509bc30a2432282570bb256143d887af045a08a43d585870b16172c2e786c70d92119c00e92311c6639542fc85f71bc13956203864504ae176441c87df24dd38ce7388553081a4f1a6f0cdb105d246ba6edc4070c8a095c6e04da18c8a095c2ec8da1080e367cada8ebf0d6a3706930841c9b43191412b85d91ce2154c6d08e769b33364caa88d989b4310343b086b523b93666ac28e1d1b321c746f08e731d92367e203950f239a10726ccd5851c5a37242f68e1d0bb2095c3228d991dae1bcc3aa86651226246c44e84191ce2154c2068d0a9b331ac46ff80330c8a095c2ec840723ae225444c8837122e18543304d9389f238b427c879d09ea1e943bb95851c3a16146c98de31bc21d8438e8d1308d2163c6ed4d9389f213d42f784ef017238746cc871d1b263aea6ccc79d0f5e1a9c234822d0b0a086c2c5812f152e382a6c9c6b5081a191412b85d90e3a395476494d90ec236dc2fc91dc9b1b0a249264d8990d20cb26c2c28904bd36062c4858b0bf217dc6e04d17913e2014a724d0b8c8a468c41b949d0d7e1ad41c48e332b5a3a0a323cd0b0ada34422a8c14b02e51456ad888968a1b17e4028828f04d5112612287c907ea480c95240558172387410d82232b5e3a146cc8d8d03f214342828da11b3236142ed803323ae2254450809b0172086c11181f90a6201546cf845280ab35dc2ed803323ae226c48f889f100a22543ed809b0816345c2c4857b0b0e152c2a88d93082a48a46c082590d6e3aa43888719106e191c224890111a6362428a851900aa10ba6c4c5850b12162c678856d173135de2c4858b0bf217dc6bb92a91b113aa635b86e30ade031a286cda11c3a16147548d950e3a1434762cb950ada339a241c4831a013aa62ed84e71b261ad47628d890bee3aa2762c5890b1610f42f88ea98022367e3218d9e9d1b161c2c5847f19913a16ad78e8d2b523aa476284f509de3a142c38ebb0a963382762ce8d2b5e56a475484ef1c3a13d476285db0e3a3aec35a8e1d299a47e42fc93dea99b17dc9efc0110c863b32762c5850b0e3b3c762854b19ba16242c3853319a5395672a871f0e3a393a72acecf0e4a3952754ce1d1d52533438e93dea99b3a149efc4f51d3d3a162c2858919ce50e466c4e658b12162c2fc85f71b664aa474248ab9156475a593c821035113269ef84848853132421487d88b2301dc06040118a96102ca8688b12316232441a801109a5154e2c4858b0bf217dc6d792a91cc914362c285890b0e340468484838a6a2c9a240c5850b1215ec2c3858b199e339c6708cd9090612042c985910aa61544287850d244547e62c4858b1b6e4aa47444e918bba16d42fc85f71d2600cc2c4858b23ae226c48f86e30ec237066e092a91d213a4e2c4858b1b864aa47494ed78b12161caac4e8dab5e38742c485871d463b5c04d85db2b6a534c7468e7723ae225c3ef94cd1d7e13ac0a68ec909ca1c7493785c5051247e2a66d5af1d46026c70e8ed729a63a34262955109f53a3670e8ed70bb613bc27a8ebf1d921c74ada840b0b0a16242c3858b2b6e142474692a92b1636ec69e825500a20a3c313890912221f643fb84c9299a01faadbc58919b1534eada8001000a00cc0158e771a7a)))) (q (q (ReplayFast.packedGroup 6 0x475a918c40b0136549c3ec522b8e1e4fe2914c5e52535486e2ff86010f6547e61249452a3031bf419b4ed58bd20aaa764c4d51d8707142b24ebf84961692759c03d01153ab63d487a30daa4a62754c067087d3a8e10e821503f1138600f818509c13a5e32784669d27181c2204e9180c608ba743c27706993a168488f1902263d8273bc3ed24362542732c24701f208ba72cc2a3011d39562fc826a9c670a9c96e4e25a6e60c32707c58b01fa08ba700c23d034937de208860f2421379ea20818b09d214b26f0c56d0b3126264c485d49ba708dc120823d145534de2998d369b9b239c4634dc3875e0ec45b0432985e20ca26ddc3d327111a0e34185d49b6f115c6dad3dd0b52084c10b85670f4600226d9c0eb095a503c91c495b8f92256a6d8c0ed095619bc2434daf84a21f542d34dad8f361e8c3bb469f896e03f4126869e9b57091c91543ff84920ffa6d4c1b31acd369e11c81ea9acf08e40f64d3d86be0d745964d378f8250da693c8fb112248022dcc6b705f112063e0823f272a513a02ac21b0446184caa88d2709da369c2dc8d6b1d7601540ad81f90c26015476481e10b0e120423495951d3d120630984811d5d16e669384ed1a6e3afc2dc85090c2635fc69b80730af6162469e819b161934de2dc8da71a4e34dc28485890436088c6b38b8d09f207e26b3c5090b0a16242c38cd30ada335269bcda71a4e13b4039821b0446184c6b3805503c2056c0fc8d3700ba00f46d5819d1b52391a6d5cda70436088c3098d2709da359c02a815b03f207845574d379a6e066c5574da79a4e13b42dc8da708da1ebc3ce85890b16184c23786a51b563acc75f8ea31daa1a5c23f850919e536ae6d587af0f3a184c35284270b12162c6e985090a96331cace8e969b5716242c38dab0a12334a6d5c7af0f3a184c35285850b0e3b0c75686970b1e341a6d3d5511a4e3b242368e9f09da3aec2a585b9084e11b474f846f1bc1276609e89d89a4f184c6938d7e89cb16242c386c709c9349e6d3955102b601cc6d584fd0b12161c36384e50032349c69c81991a46393a693c5870d8e16242728019033a066c6918d269b5755446d585dd006a475c44f881f0b0a161c5878b111b5a16145888589161a50e47644dad82b616242c3856d09fa0594363813509c936aeaa885850b1239cc7128da71a5e066c5869439162136a614e808c9b4f15ec0394d818d921bca6bbd437119f233c49e4d238bda348a6a4c5ed0082348e14b825e9a37152ca9b950c89031ebc3ce85850b1655fc5c8407380e655446db40738c2601cc6d784811afd01ce3098d7f1b76184c68c85b90bba475c44a87db02b601cc2c285890436088c2c38d1b19a63354218856d0096014c5c68d2303f2037c06c808a9a37184c68c85b90bba475c44f881f02b6105c29885890b0e14246da8415245236a4282813b0d8e139400c801f1a3635240f182cf1b59357e0b18c569a9304ec0b2819d033636ac6918d318546023268dc15b0b0a086c1118d4903f207845c8853502c9346601a8d7e8903056c2c285890436088c2c38dbb090236cc2368d4903f20784685cb8d17222e3c2998ec4890316e468c815b0b12086c1118dbb0902370c68584ed1a9207e46da81e10a122e32240c71d0901342e2368db30b12161c6dd84ed1b6a14242a58cd2954b171412f48d5864639522dcc58b0b1238049548da68aa70c84a7540738c2617c42fc85f700e6383cac78d7f0bf217dc0398e0f1a6217c46d8829925ee15ec2e28e9306420c8c18d8de70aa637322bdc299291101ce2fb85f10c2601cc298857b051216e49188e008b7335fc0ad924d0b12161c00a801f04be17142f684e50a0115ee2f885f90bee3a442fc85f70af637342dc8de700e6184c6bf829703362af22dccd310c260c4c6bf457b80e617dc2fc857b1bce068472045b7803e0c2a2bdc0730bee17e4712819b0af6530c749457b80e638942fc85f7033617c4364857b0bda16dc020825f052e369a2dbc3ad02b6086c1118d5f03ee077c7548aa48af717e42fb85f11bee154e3d7822d1b62396419d830b0612007c1cc82e9050d01ce3098d7f0bee17e46858e9323f23a142a9802f1a62346c2fa85ad0b6a16cc2bd831b23ae225444f8899118a207c3fc89171b9a55dc7198073027a13440b284d303663a1c30b86611b0101ce2fc85f71a163a4c698831b1b9a55dc71991f91d0a154c01785ad23ae225446285b502be134c0cb85f70bf247e474285531a163a4c698832302be35dc68d818f0af617d42da802f0b5a475c44a88c506363734abb8e3309a2146c46a882711a2225c3ef85f30b6e16e40dc85550fb223fc03987191b021a543154dcd8b12162c73b4d77805e16b48eb88950bee17e42db85b9009a1f6404e809f012a39946af9585059e3732685c5f70bf247e47428553005e346c2fa85ad0b6a16dc2dc85890af6162c27b8d7709d2475cada8e33112a04f446284d109a6152c2a78e652b0a46040cb818f0a362354413804d0fb2027468551818bf217dc8fc84e91c6656d42da84f71aee04f47428553005e16b48eb8895118a134c2a784d1113e1fe440f8d1b0bea16142bd81650ada3a1c30c8b2c9d0f020c03f8235009e0134ac9851a9d0b17dc2fc8e851bce3a1c2798e929d0f34c430983211afd3a162f88df70bee17e471a8db09cab) (q (ReplayFast.packedGroup 6 0x2df61d783bb077a2df2b46cb0504662e0a6d0c17d1b415a2e1bb836b15bd5a263e187c719d55a1e2998c08a737036c09641ef8776594c9cd81eead0b0b441d382c6acfb052cb3e44c181b61302b3ed67d28c55a0e1dd8b96985f1bec61756818bc253fab3fc2370776594c9cd81e6a73b08dc1dd939d2ca559f62e9830aacf72d0c1df8bec988759ec5b183b1188559ee1dd83af16f159e61dd83bd16a159de1d583d8aceb1b2492556738152029c117567180c61102b37c4fd0a0a1b1c379566d89f605340b95647842a591ab35c6e1065959a68b7876eaccf1774a7f566582c608cc3db86e12c9d598e0d982109b13478c1a541eb8e7215bc0d981ea927f362449f566186ca2f92b2fd21703cd5976469888eacb7129c58556598dae0cb2b2bc7a30f361de2aebc17b0dfa575ab2ac8bd111d594e11b83bb07e1594612184a90b3920c62e585cf0d1907ae0f5883124e9593e0bd86fd29dd59361a58349030e0a0ab25c4c511a2513ab24c6ef1b5955663dd81630ae25562635cc6b102506fe06c812d025e4e540df81f90072518ab23c225025d1306260812c9bf70ddca1786e11bf5591626b852aac731edc11c9638ac87110476d564189b6115c2b0563f807e05cab1ec0d903fd58ee94b872cac730f04b1c55598466166447988f110464854aac81a4ac7315c43708d670b31253ea3f873b0772253c3b646338bfe18ca9e9d439077206c49e956378bfe18c2b1ac37d2b751a0e3438682ac5f1514b17563386d23682b18c4db1d85368611e816307763682b17c4d72c5b14ac293818908814f5e20a84110a4d24de20a86d30ba91e0e1be93d704e224da064c35f01911cc68bd852c8e5b1cc43c1872cac57042411756298dc21f042ca8d6791e623c44a089210e561e2493a45979ace165ab13c4c10d515016a028336a58b08fc0bd92c4a66305f499853a3a7461dbab0ac94112425852ae0c3772b8158563709614ac47588c2a3562589ce14bab11c4d51db558863788daca9df53bc395561f8f821672b0ec4bd0d51586e011801f02114b16962859683d3058c1b885390f8207a4ae2561983160d3a0d1c16307824d5c2b888f311e2208c90a81a30412369ab0bc53124554a7e94f859a9acf485c6b356158ed61e24395561380be1272acfc7392b3d58461098564a3cb47940d4560f8ae20efcade560d82f64cfa0f4c20903d1582e0bd91808fbb1fc43ee52ed8f924bb447053678f824d9ab04c6fb0a354d9e11f9366ac0f1f142ce560582f606929b3d4450a724d9a0c6c10f0319580e29c8cb6ac031bf41b2872ea79f4f3c0d24d99847a058c1dd8d99034d57ce439817b2be557fe8d081a8a2071d9c3b19102abfb1d5c47e55fb89aa151aafcc5070a8d57de2fe8432abeb14e43e081a923421caaaf9c825035157c60c5834caa7717f4a9d55db82a6576aaf7c237077e253246fc8df111157b612784bf025d080e2a2920683571354a3241a78356080c0d35559841207aa635c871230120ae3dd882a82071104081918c98c35784034955894eb318453a84a918d530ce2fe8057114e09aa598ccb519020d745894a67838e45aa517cb3114ce28b41ac8a2e94cf0d941b88a66966329ec62d835714792bce5798c5b18660d945734af396620dc41ac8af29663323c1ab8b30abd712fc2a35331847a4cc2af4d1e3069d579e02d852eabcb2af40b18b38abc7073c1d555e180d20a0aaefcb1319d614e4672547b8f8608f4a3d55dd87e2352c39747e18dc250da0dec1bd0fc1576e1cd830cabb308fc29c86fd02f61f042ce88f32baf208c43889412302069418d872aabab1edc370872aaba71bf40bd922280bb017402d834eaba31f0411f85390b39573e3f694d2ab9b473491a48a7908a229c8f755cb869e0dfaae4c02f2a254c5629b9314a6d309149b4547ba88a51ec1f855c7907e190441c55c1847a5702ae2d2c50b39570e0d2820903cd570629c9368ab7f089409455bda54a480c47053698f924da447055bb849a4832adcc5f9275d56de02994feab6b0144a7f55b190065412064c6fd0e5d03160648003018956be02f927ca44b48944a555a9a52e1672acec24701b204a2acad59f0e5d564e07d918cab1f084c10f812883ef091c0fb558580be1102abfc6b702760beaaacc68b1d25554e0199541aa86475aa9bc5f90c4954ae0b5800f018d549e1238128aa2f04ec2dc45b7867616dca8b5525927a1caa9d7c5dd275d39ee2ee8e7a86c30c841b054f18a6e53c213ac68504e950362c0940ca58708fc96153ed82064fb28dcc64f237146ae2e991aaaa2717848d455118bb6544273bc2411ced1d7e2ef875e9bb717846ed550b8bb2542a8e3c5df238d53ae0159524a97b1764a5e48578ce2215aa28c23928a120ae1db882aa9bf178420c4de1847237826d9c2431b6536a62b68da8890314cc24054d38bba4b028f5c3e523d553362fc9540a99300c4a9554c38066475aa2fc5e11165516e1f094c8a64f090c9935229854248a2a29c7d324193a1e0c38e869bcf1c3c6f34dab896e36aaa20c28f2a2550e61dc945ea7f31d1ca2d5359846e4d629efc24b270d4d5e11c9356883b101c20e480d849a2032430c25710c124be1f1892e91c31f244704db7896636da8bbc58722ed36f60398dbca72b084c10f812ea5bb17744a552a981321914159528d8bc6) (ReplayFast.packedGroup 6 0xfd2b20c7492c81546e35b81430b7254b426852d182de05c49534e4f81ea4b42725ce4f1c9608ba96cc7c9048a0fd444589410df61cbc44788f70b3a05f496c83770df61f24122857d07b6129c349844907ea222c443882311a223f47009609289e1af42a6813d00a6546a96cc37725b146c6445888f11a223dcb0496512a0646c4494579786e65e5a34dc66f09561a6a97ec24125f95e6637d85370e5d4bf697e811aaf2f01dc96cd43d25b24802b04c17d0a6e5822bcad2d92dfd5e3e3e2978eaf271efc256978f11e623d44a089270e4e5e463c7869caf1f090c256859c81070ddc9004081810600040404d9986d23662bc6c01f08815e2e21e96932f13182c3d95787a43618c2bc2c1131ed15e0e151924caee351f4bb857818d6a0042bbfc66f0ce2301abbed0432ef7411c3b09048a84b12cca12577998b229b4bbbc4ab18a15dd6209840f08f15da6bb48bdcaee709041f9577199720ebc64f53778cee4ddcbac82dea493160c1f0867724920b7abb7d2fd02315db62e59670aed35da45df576b895651e2bb4cbd317b62964b648bceaecf110c0318008aecb0f5c3be576387a248dabb0c7a30f2e1a9abafc0e303fd5d768ab9050aeb71e8c3cb86aaaeb322f442e531d8c5a18bc908405580aa38720b6c7c7263a0fba0b3c16d000a059aab8c7c5047255c2babc1e103ca3e5a97ad2f51ec95d162089744aeab0ecc5d84d079a0e34442b78ba8aea72f8c2b78b3eaea333a465983bf17215d3e01691d6a38f00c48e34a478476291ab22c7072c8933063df8cc0ac170d94b05574d8cee4caa270c70709c158c6017928cabe31d24b1855e18e1e57c2a0ac60f2bc10f3e1e79414a46300ac918557d8b0655f2264c583099110a62048428a7c74fa49f1538f82f64e3a9a1d3e92685579e02f95e6ae7f5cfc2585703ae06581a630c60918c15d2e6728cdf0ada2e4aba4c52f0a8d5d1e2ec9380ae8b181c2ea57438f821662ba0d1cd08315cfe4618914ae7b093c2d44d178066345c8eb573badf21c8439290b4ae73006400f808cae6f08742b257358ae65cce4738898a5cb178c01a92e4ae6341048228f0b1fa60a3cb84572f900a2474331572dab7e0d32b95c7bf29e15ca607d8128ae4f18241405725979e2f6c1bb8abca5c34b84b7f57239e1641141478fd2ae434aa4806571f8c0e1244346571d97a22f5c2538bd8ae3703ec09556fba5c24bfab2dd65b16254b8697096faa9b70294a6d52e5a5ca475a913c057244d5c6609e841eae2f182414157158d2e3c7ab89c00d083d5c460cd8fa4ae1f247cb86c6b50dd55c2e78c90a7051e3f822cbc2390b2d5c265ed8bd70a722af2b83c6431ffd483e24b920eae0b00d490f568d80a601447ec53818c8a02649c080c295672accb4657038f8a557a973c7c725ce4c0245dc8bb26ed5896b128546992f06cc0d88c96ae030d94b27568dad3a5a32b6fc7c32dbe0fd2aeec23d06ee1becaee56e58f52181cb1696929a7b34f4b72837715e1369e0d9856d1b4d5bde65996f719695bfe3e383f4adfb14b463e56fb8f8e1a6a96bd2d70d315be682090a70e3e42aab7bc4a719594b6e3e292daadeb14e465952f9848a1f242ce920325f15bce97092feade30854112812aaddf2e4429c8aae95675a7411e8237156511d606d8474addb13642a356eb82ae1402b74c2b903860f2c1d445578e7206cc2b78556abdb036caf656e7829a1b528f8d35723e24d32b72cd3d19155b3e29896ceab535b2460448818f8214ccad48d3690eb0f7437e835905e2241443a88812dc746041048394adc31b84b6f942ea4f749ec93a56df9a961cb2b6ecd4b2ba95b6e8f18edaadb3015c13655ff82fa57fca1b5277849649da8fdc7b70a7247ea6d0c5371b415b5e2a293bcadab0dc429c9558acd359a49a656d3842a169ab68c3b5076e2e22b67c73118f907ae1e081ea994b0f0465241ef82c607bab24d6212c924a62b66c4bd151d5b2e1679242ad931b843db824106d65204b63cd4b286d291e11e8233148d5b1625993d0ad8715ac5c056c1848a1672b5fc4ad16255af61b28c2c94d7311c1b88b00947b29ac51e8a8506e228ca51ec36906d628f2535cc5b14d60ddc51656bbace214baafbc6fd06be5772a62c0572bed29ee01b808a94f329eca62837706ca29e253dca85147a0d7453d56b987a61c02b5bc43700d5570e11981632b855ad6b1c8cec983314d460c4c178a7214dc60b56b3876e2dcab58d20d153b08541a64a53953a2a8c2b88a52ad5f1b1c92556ada6d22c02b55c62f0d51596eb2d8b10ad530ed464853a38ae24e8ab53c2bf016d299e0e58a66ad4b093c07e84bb025d0fc63e383f0abeb0a8c14c834c853b0d2c14e834e992b08fcafa4c4b82a645aa621c7c307e12e166218c4b192a0ed45c24cc18f821f0c66055dd8f865772b51c0f900d55a860179548ad3f555c1e595aaab6f1784adb4c878df61bf4643569d848a08e411f8aacad37317462b856b18a9194632882c6ad3348ac63e56978bca58dab4ac5e72c6d5a4e303843cad23093c2d355bf842a56fab47c01d002a09dc8bc806a998b33145c283b9192959fe3e1823d29e1499e0b1967ea3571e8c3cd86ef0ef132fe5c4856d197d31f6a1d926693f305f40bd8c7c93933a1c8d54731a7ae1cc24bfc97f22a6316c1bb897892ff27244fc837112fd))) (q (ReplayFast.packedGroup 6 0x48aa96bc4ad25ae48e2436c3b710d95f0e338955f8f8a5e3c256955eaf6b069cbcbc23d27415d5e0a197c2831b063411756e3a76a03028a6c5e10bba178c8a65615a4565054af055afa5321a9aabcc311185151b612a8051033251b29fbc48b2b5d4f7601881df018d499e011801702e5489e11e8241147146c629c888b128223444118377048a1e343e0960902fa5e6469b9797287a176c02991b0a2b35d5c7a181e31ea9383620c92b12a2136d612b80990fb1340e0b48e8d00fd340628491ee99f709549134cf3a76e252a65dc50929292c7e3d7879d0d4d25363de836b129a222cb0a888896331ad4269486d86b20bc439d86e110da219c19348c38fa61a9a436c86d10f25b8a455d415020e5eb23c8c57104724fda3c6d78f24065bfa3c3c0eb10651a2610a920c87d30fa434487b2841b08346da8b1e8b57180c21e420d841a160c2bf8cc9094a2c7c3c3878d042633ec26a85aa8f1b12942d28b1e8f0f12941068583163e3afc5c545ab894a2c7c99a85ab041a230c36b878d0b06081c3c38581197633dc58c83bf0b4622ac3e883770f2233ca67dc5650f2e168a65ec1cd2ff92c961e89370963f5f2c106c4a519f64f7410647918f2255e4621420d99f615fc58f820d164a1f54587837719612c962be857f163e0834bf68b24893309341fd420d8afe15f466e857f0b02334c2a28cfb0faa230c2bf820d0f0e12946588cbd09311e4646186d70f22081c3c386972ffd32f62f58c551d7e11ec5c78b0f0172499a24cc4a519f61e649eb84990f365ed42d28459042e4f642ea4ca1849e169258fc57f19c1126667d98030f9a230c8ac86d70d9212643ea85310a8a1e442bf82070f0e16046818cbd1a02328458f8e0ca2b31264bf997ea994315fc2c083ad077e0ecc5d0915919415fce67d980311861b1c3cc84a52fe5600ebf8849991861b1c67d879b0f2e129422b84989abf2e446af8b10afdf4d1c1f94499893612640045329a652128267dd8032fe25fbc252845709aa33ea9edc45727b55fbec0197ee88c75fec2ea84630acd601610b9452b0071294c0185450b45600e6db97ea963f15fc2c08cbd06ee2c7ac00c6c50d8e3b0a0e7c1cf0ea20e9a0f7c36903dd5ffe1fa97e99a961ca29ecc687086a128262fd19f1ac9230e2528c5f27b2168c2528c5f11864f64bff87992fd2502abffc5830b02331c9ec8db711855ff60e48026a7b3160c2be93d919955fde22e8560a7b3230c9ec84d52fdf16042be8cd4a7b3230c22b84a519f6230a2b4c4570011126610f84990ad1230e2be97ef0b0215fc66993d918be129446197f38a565fa610a85a4a7b3317c25287990b454cd63e685a291875fc462f88c3094a4f642d185a50f321e6c10a84150b0615fc2c08cd31992135c2968009086a4cd29eccc5f094a085c2d2533588b21752994c2250a5d4c3e3a2856899f715842b187a327b133e60e7932898bf36d4bfb85830b0215f462f8cf9261e33c499a8cfaa61f5fa425288c32fee4c3c67ccdb52fe1317e6da8e2b0afe15f462f97f31a11317e6da8e2b0b0615f4bfe8c5f19f15ff625288c32fee5fa4987d30f09361044bfe530fafee5fa43d1930eafd316042be8cd51b6b1514bf597f7094a36d42a297e8affb126c004851d086a087c2b497fb8e921d342ea57f98cfe0022bfbc5810b065fdc22b8cc70a8a160c2be97f708ae332a62fc6e118bd5fdebf585452fe15fd62f194c2afe71b8463352cf8bc64b3abf8c57f0afa3372bf7c57f19b95fb61b88c66892f1ea424b852eafcb180438385d4afa300f49b04cf58ec2198a455c5830b0233d2326c0331156359222ac5830afe02943268454af9f02641594e79801e02fa698c03b1a61395e19095109ad31134be897e0918717bc6b48e7d1c56160c2be85e91cf21a5c25788c3122a5f3c8e98e56af9f39e42c1857d1cfa1a5c25788c3122a175c8ea82c91ba135a671585d72fca35a420c88952f9e2314bf157cf894a225444b87db118610acbe78ec11d1e3b2c28e97eb08e2115cbf457cf8b0615f4be757eb8afe160466957e98b06160466357e791361062becc00323ad35a62c0857d0e3a1064ab5853a9acb160c2bf97d89a8b35946a284eb1ad15f962f48e1aa59f475c96797e38afe160435a84cc9b9b15fc2c086b52fc2373426657e18afe15f4bef57dd8afe160435a97dd24695f7e3b08572afbb4b3c26640a7814e02b4004444d8b0615fc321844cafb7066c29e442b8b06160421557d98136113abebd19f2fa55f560f08574afa715fc2c0813d099d5f4645088e2af9f1a5c25757cd8fb65252be5c5832f9315f466557c7842a14a2216c05308595f1644a894a836b468c05082b5036a1f62be1c6bf05f15f06392862aaf7f1f3c1fe57bd8c86114a03ec02b00f953de2fc8051112a53dc8c39408af7715c41df9326af731f142cd465f8ec6177c32f537781ea4ddabdbd2f70b824c62976c4ad0956317a635c24525d904e609c8137027631aa8a7c23b00ee453abd6c0692f595ed6a3785a4af671e6c2505151a2a20a1abd8c1e1237d5ebe56f807714d95eb63078440af571c2c29657a98dc22efabd3c5c90b8618dabd2d37306115e8e59c8077155d1b3e36786cb0f655e8625e86aaace349f4301967100d231e2bcfc4bd0d595e7636286c30f655e6e14f929aad8f09043e19651ad8e) (q (ReplayFast.packedGroup 6 0x41c4dd51d983d225ca8a5c9fb0a6a261267cc9ef19f22882708c7390f7a1db2228d2450835008620790670826421420280210bc21774719914a804342a43218021013600cc2e3801b23ae544c44a889f11321f6c4508805122e1144bde80c3018e476439c81b3046a1ee412f84050822105414c9077213638447f0957d23dd5146b878918a7d3070c1d140218b8e006c12f8021080a0a8c4e793e90932036c4fb91531ee54fa61678f6096fb1fec450950c804300842024b7196e22df2987c40f082a13ea8e0d1c10ac105fe0bf84ad26a126e60f489b8a5e70a6c1424967af9a2252202c5d3004a101420784110826105478c9067213641dc8428053005e259cc2d828925e6277c4e7830b2056050c178930f0fde2254a76835720820a9496e90a6a61f468c3ec9251013640141658f60a5e7103c20a92f30dae13ea979c9cf30b64c3c0ad92f320822614012836924b660f44fb530f881e105427e52f386a2104420a8edb06fa27ec50689f72cfe2612942c5e10cc247344a55225a44a01fa6d4cda9143d3eee2a594b89bc717f4b6c47798f421de26d4c413082a4c3a50bc4110826612a4eec411082619fc25c849a83d307a44ee85d30b8e1bcc4f8c01b004a05cc20784150a0507a60f48dbb13ed27760f489f70b8e006c4ee85cd01f65d8cace983d0f36378c17549eb870660f24f4c23b00ee046a408c7bf01da12ac337861f1021279e1a1828493bb1e0c12f49db8a72285a4eac7a905cd27464c58cf912f9271e208841502f605f44e2c9e31db6286a4d2c3d3248507a64b689f703d22c9408383d12486103c20980e3308d26862e985c7081e105437984fa87ab09241ea92848ceb130c238430f87a61df20f4c9f72eea26840f4830f020e19d4261899b881e104c2384993804a103c00d8415309d19d62e385cd0fa66022187d6cb2ee907a62e980250b8e103c20a81e924860f4cb1f985083d31e0c11a934f0172041c4d28fbb061e27a44ee80ed0cea27c4c2a81e90ada27aa33ac57d26ae23c447d92150cea0eb49f4897d13d606cc3b44675a8a236a4c2941e9938e25f40f489ee861f26949a780250ba61e0c18782350cea266c1da89930ada36a4414921510f223c49fe859b0f8227924c9c9c51326279a4e2d8552fda27844c583512bb228824cdc99b0ada276cc2a89d4933706c42be8783046a041c4cd859b11f627144e8897901da1da24cdc7c118b519d60d8840513360ee49ab91f110564bcc12b86749f771e0c11a934f017227b44f18fbb144a266c0f6882910f250e417889d69f770094209841530aa0f4cb1f89d7143e26340b183b51f75269620784131f7d26764ce8edb1349616e2e3801b04bd4fa6209841527d2158410998598f2e1002c2bc7bf0c3e453ac2ac413082a54a2c29c9eb035a4fa24d7c21725a9267e9ab882b0ce9264e4ed82f1135e009400d899302e6058c7c9499ba69e1e0cc29899b133e267443689acb0a715c44f689e313ae21b451158518de6140ac27c17309f91a2e1dc876e820f1a2c2088413020e128a010c0210036022ac26c0e308f1612e33f849a9f8707149f4477f820e1dfa7dfc4a508e13eee7dd8fc30a963efac24d58123c6054c04848cf8df60ddca2788cf0e55512e11f91fb2896582ab01d6031601529645582e896e30efc5b84b7d96e22df4a5255efa83a57bac23c4c308e53a4e9f38e9305d5611662b853915bd59a61dc9668ad4f072cb535843967220ac5e5529f847215b494f56738ae208e4959543d8a7205ec1b2943cac5759ccb1556d587825b52c17d82f08015d562b695bc998b3314baa8b79077e32a2baac3b12ea953a62e194e8b08358640ab91bcb07f085c3cd82e8b06360c444c583d87a249c2584c4ad10552bde58483b715ed60ee22c8008b073116432c583786ae2fe2c1ac797075154563e79514aa8710642fc9542b0670a8ca4453b7883a00cc9db5831922e198ac10d7410cc5173e2e79820b05f085c17551078bc61774883582d8bba17e4aa0557baaf605a26b7c38b1ade0ad295fc035257d2c762548b1cb057478c8e451e58a6e05f48f29608b05303ec1755827847215b42cd561f8486587ac12c7cb25714af695e8166ac331c3cb0c45bd8b7a4b72c11c2c10e9e0eaac10c2bd2321607e3e685a6aa7f17e4a9f581d834253b2a5fc051051652fac0dc48b2f59319663294ecb033172c2e28630b02f122c22058158fb6547ac09c00d02c9598e13882ea890b03b411b83db0b065bfcab2888f2cc62234493888f117a203c3e382410d3619bc07685d9090a046432180bb0cca465cbde54f382f653ccb0551b5a36a49023b8c3c10dc21dc2c08c3b1260107b60d883b903d95b6e33f843709415b46b6d91c8a7170d749c5524fa49e1bcaa4cc1e316e352645be96d116e1603e2fc93c685cb026c17242698266095435b813b106e1f6413485b8b01b0f4c200580b85e242e29bcc58926f1602631b92b8b00f172c2e28636b0074dcc18757a18fa25e82bffc4ab2df552a64158c5a872706c41c94b2584922c9226ec6b5027a52a2102c1c909ba158a08ecff720460e2c81a4117822e081408e57918f7e222c4468941124e5e44397476987be05ec41346df8dbe19743b44ddd8f7a06cc2b78ddcaed703b4bb557fd870e0d32bf9c7d307f91c063a38700afdb0f4cbdf57ebaf5a) (ReplayFast.packedGroup 6 0x83475549d180364a9a4e7c2ab2e6127261ef95d2938f1edc6b349c58f764e8a4e0c3592bad068e11c81a2937709649c749b986a25cea4d6c3771b4107be11e81ee93571c244e449a986b259924d3c3c12ab1268e2e596429343172cb17499d87be50324cdc23323f50d761ae947a81931f0c064499586e257624c8c0fd0011263e90c8950931b01dc08a498b8f9a4d6a4c4c215069d261e9c1834e930b15bca034353875e0d4a157c395055e0e5a1a9c353301525fe32d883692f7083472e4979a81e166a4b9c5450b490cd61249386855f0abc19a49718c3e1a724b7c0ed25f925b61ba861f0b9925ae1208a1492d3058c0d3c077034d259e2b78e108d130d241a387990d110a761d1821330b20e92054c01b01fa0f9c0c5870f053a383c62580a9025d24f628e93ba86c300d42f1836091c319bc2e6487399d22e442b78cdc8c4309542fc8621106d21be01a956f23ad20968ac92a28fbb3dec88e81e11f79174e11c8237046a2a0a2e8c199033a3c622e6c7c72ac5171e11e97951c0111d63e484748b3317f409e8cfa8b2b0f1c1ff454f805e489220ac7370e6a20e2209c6fd06be1caa208c3510805103e3ee807e86530ddc010c23d2dfd006e50680211402006c4cd8985094a574447989410822105476d87c10652103c4ef817b06ca10140ad86fd08261caa23acd272d81101611f95c48037008419484050ba2173400d85c70ba626240108a010652103c20a806d13361294ae888f31046151c27e815b034e0dc44e943378bba534c2fb92608043006c01087cd13f6104420a85452f8e169a103c5db29f224a20f4c7cf2b75006e00d89ce820f13dc0ff4025848e035cb94401b930a006c4fb823d0f8605f41b88329081e105401286d70a06056c9d08e00804b27dc3e18371047a0ca4b28401b804248fc00d802502e600843e78dbb040e041c0b1896b066e058c0f48481094a12b42548979135507a61f581e902c6265407583e102fa0dc42c08329081e105428198550dae269c69b894711ee08442a79742820f36ec103801b004a05cc0be83710b020ca42078415034a20944a389a5020e34dc209c6d70a05041e6dd82070652104c4dd896f020e4f3c0d681b31b51104e3e7833793520944c064207846608ec4b54021942611d41f089cf065200842e985c70ba217344b48207132225ec3db95d5127a0cdc4c685451312160420988fd28fe21ba209c6710cee263c4ee8986866f0ca44bd95d5128e23dc49e87b707c21044209857d2c7225c47e1898b0e7215ac47e85950cd219dc25296d8840f273c4b485d30b8e1bcc194840f082210544b988e10f6e1b84103823f13e23f0c281815b066e53c42b58599228644ec47988231282069c39683cf92ce4b72103c5d30b8e1bcc012840f003610544d089cf08ea25cc1e789f711c21edc4b483e106523f0c4ce867112fe081c11d896d10e6287cacf95d492db1f54bb1896c933b09241e89371140d25fe4e7897311c21b843db8969065200842e985c70de60ca420784150a06056ca78897f10e6271ca77497f8a8a27ea470c9ad081e104cc2643cf92e6273c4b485d30b8e1bcc19483bd285e222c41183cf11c226b24b9c5d30b8e1bcc4d149698652104c20a835112fe25a44c88403307a288c4d687bb047e0f042b881630b3223c490a8da710d233e24b4c35106521b841b88403131a60f44b883c10f221cec437c73910dd11d64e7847522a607a44b98371138111d64e785d30b8e1bcc1948475132227044e281e891c33f0c4ce8a21144615acade4475939e0ca42e985c70de61edc37089b9077a274437d96c9286e37ec4b489491122238423a898c93a30ca401085d30b8e17442e683cf131215144e8898c879f1edc194840f082637ec4d1984d079d27461de8329081e104c7df9368938b50bc445888f104623dc4d189ad133a3f0c5118a210ad64a924d1c025081e006c20a81d3134305cc281499d8652103c20a930f0a0615140ad8a1d02fa38024bdc5d30b8e17442e68411082a1bec37e89891db625ea4c9c36d06f2316a4bec24324c525e650b89a290e7104420a86fb0dfa271223ac4bf081e104c23a410781da03ac083486f882610544e8486987724a82202c54708090f3e20884150df61bf44ce43378652104420a94f12c9e286476d89e086530094207801b082a14c427e815b02e614c44d085311326104420a8edb0ba60094207830b09f60f3c36b832906a20f54574432993ae14c42088415132614a410a93d70f32169c3d48413044a128c4ed87a10ac205d437a8edb12f226444f28a2118b627bc11f81bb05e20cdc439886f28b621a44e08329075e07a24bcc9d70a62104420a89930a5208549eb87990b4e1ea420982250946276c2c187a10ac205d437a8edb0a721f044bd898b12f225f41ef873f05e24604437887110d223fc1948677075e47624ebc531082210544c98529042a4f5c3cc85a702ea3b6c012840f0036263451189e306ca13ec27e86d702b645a450d8a2502e6275c1e789ed05e24604437886906520ebc91f89f694371054207853109f6174c2e39586942b19bcbff49938a62452c50a8a1b2d9614c44c94a158a6228544c956d98936261a50ac531142a5b2eaa689a0942b263429b8a2293b728544ed8986acff1ef497e49bb87b60f840f489baaafb1f1c34e4107942a))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab43d58229069a1e946bf8e1d0bba475c44f881f09ca074c0f081e30b0e1e7471782cf1aa9161e2f686ad0f5608a41a687a50f5e16142c482230b0e162c364830b0612007c21f86110baa0b04a2e8b2889cb059409a813b027a13948b38e388f3b1e946bf8e1d0bba475c44f881f0d5a04ec20f816506260c5c0f08e3f059e3562352c31b255d08b63d28d7f02b61a943ce9577043608a4356802d0f4a387411685850b12088c2a38c7d1c76392c09d831302d239ec40e8e73127213b476786b72a211e7635687a50b0a162476e8e47268e39c42798c7d1d751a96036815b0f4a38742628edd00aa0a3c55f854b1c8a1e9470e87af0f3a16142c4854718fa13f42348ecd0d4a3abc34b8b129c8b1e9435685850b1239149a38e6909e631f49964abf8d5a1e9402a82610b0e0aac55f4edd8b0a16242a384fe9a3722844628d1a98cf319c2b8856b16bd3b5e2f4829b245937ce3568df29d7301dc06247a5aaa21e9275bc60525e53a7e01a957a9d37067420f4e7f8a123404a67948e9cdb2c3c588856b162d1e96356822904361e7490687ab0f4a0d3411682290b0a162410d822318fa2ba472547a585361e9494d4dd59baa0db472fc3671601375655e8369179d365611682290436088c6ca47a58bca1e923d8c03902e51e962e285e71dad1ab635682610f621e943ce8dd50d5a38d4aa8850526a63a0a705d58908cd37b619d83829bab460402a829f25d136f603f8d539d1a05926a1cec519c12cf62b58b3c9a8300d495e4d2f913a534a228c03508a205aa695c11319e511fe2c285891a5611fc74f8e9b0b1e142466a4d2b8b0a161c2c58ccb1992163c9964d25af7a003c58c4b1f8dd616ec8d646ada71a0a941518d2b163e1ab46bf8e830a0655dc6ff8e2d1bda250c6a946ada71a0a941518dbd1a562c7c69280511c3a0a24356810b1a5e1764a7f8dfe9a5f3b7473f85db29fd1ab63ce938d054a1ebc1518d2b1afe2c7c692802d0d5a1a9c99846ad8f5e1e74356822d043604c42c2858b08e2375431e8a891d7239b475b87612a25349674185032aee35fc6a18d2f1a4a00d418d86b724da350258fcb1f045a161410d858b1cbe11bc0988e0a9cbf08b42c2821b0b1604a42618e0a949b2954526856b149d34ae3ce938d054a1ebc69586a704360a8c11682cf025216142c58e5f09e6130c23d4e5f8f3a4e3415287af1a561a9c10d82a3045a0b3c09485850b12162c63e8a8909863aba695d43f271a0a8c10d82a51d0655443ce8401044607ec6bf87a50b0a161c5948d2b293259d41d34d2b9a56066c72f538d8f4a08a43ce87ab271a4e3c2f6825f00320dfc1a7967528b256029c7d38d0f5608a49c78e832b9616242c39555249a140a705ca891c154e4e8e18035273d4e369c6938f8bd2161c2c5924d04be005c02097a728214e363d282290b121eac2c38e8307060d3c92695552d7259d4281538781b608026cace4b1a7206646ca535b80a235ea9a3ce1d00aa4d0e50a92dca66316142c584c2a65b3a7c2a58ebaa63b05f4202530f847e0dc44404ed78a0a3b5c27d46d58daa175229ec0530a794b461b896e0a54f5aac952cd370d554a8e3e586aaa5431a1400d40df838a4d0c21280de91af331c6678537161514f6284819b027a14f446b87db118a53526b7c6b70bbe1d8c32286eb1262468c0998d6e89bb0c840cc84dca53304f4268526d8bc61d843f292348e0f1c1c0c28528a4c717946c0523f8e3a106444d8897123e1f7c8d34c6796c215bc63352278ff6527a90ed18728820cbc1c0498583662612908c537266147ee1218118a3b303ac8ac4445ac3211128cbcd57232e52e2748c4d50a51019e0338e908ed71ee4370836b0ed64d1caae4d639ac607e28c8ce5d03f14606130928b0c0a01528bdc105004d45e610781a8a2d715ac5ea5159895a090c93647078a4e48ac383830aa2a700040068168885f53ec217514b8c0a180c03580269197232c48d514382f6101289dd6d12f5a57827e1c5450b4e0854a0548a787ae07fa315c8a71bc518a631585ad0c5135ee0168d7a9f7f181cbc44dcba30e39543ec82d31b95037e0e2934308ae037c2394eb586d65b74a40401b80364faa2e7c01b0b9d118e00d84629d63006cbfd4ead80365f92755c01b2b5d32f600d8cbc9d2b006c9684e6b8036487272ec01b2719382600d931c9bf7006c9964ddd803659226ecc01b2725299e00d8a668383006c0e04da980365a3a341c01b0d0506fe00d81be9b4f006c7564da1803651d26c7c01b2791359e00d946284eb006c13a4cfd803633f2342c01b0d09358e00d93a481ab006c06a4d3780364a6269ac01b2321349e00d92109a3b006c8bc4cfb803645ea67cc01b22d5009e00d80268bab006c2ea4c4b876e4ff2570cae118b525864b087611002201448f891d0dd62dc62dd895c944b1ad4511d50f1a3a1d7a510c6f7106d287e3d186ac938b08e44e24967877e259a50ec6712af9286e1f58b70943300cc20d4a17877e377250ac28b29ed284e3a287768f1b09143c649ad8f8626b24d1c4d71345268638389a0941b0414b6d4a078d02598a500c7450acd27ee3e991ec93ef091491349f184825bfa4f7c2992f6d08361068d8e93db083470449e5841a39aa4f1c20d1a6927861068eb093bf08346ec49dd841a358a4edc20d1d69275e1068e9493a7) (ReplayFast.packedGroup 6 0x5b6e26c8528adb347d4af156d195a2305c60f472f8f7e1cba688c7c10f6e344270bc5e50ee6385a3a7c3ab0e961d3ab65c5e51bfe1bca67ec0f719f92e9632385710ad62e92650c4bf194156f630197aa908f0f943d988472b795b2632c8eacad571e84b5556c3adda0562b60c5712d8539ae0658e6aad7b0d6456356ab8cb21c22af1c7512bc534c60428d30aaf755ec2a356998f961a9a7f6c5f90bee3fb20f5c16303d55a3e8e493baacfb116c00456659972311c3708cb6aaef326463f957718ad590eb218d54943f1e5c50f5663b05646f2b30cdff2495594602a8442ac9f019413f5649848e07e2b21c345067e0aaab1ac7a1073a0d3ab17c0452cf958ae0cd8f32ac27049408f822eabb31c243d955d78f420e741a555d380aa10faae7cbcf26d22f5aae5c26106b9571629896988e0f47d438355bd8e961752ac4cce92b1233ba9bcd3790e161752ad7cae506ca30c2acfcc3706ca2baaac5cc5d162e0d5c642558998ba2c5c4ca8c84aac7558c536557d803e4742abdc51f0a0555de4368ce6aadf2be44368aeeaac7292454a8a352daa2a4aaaecc5b15d6511461b5559847e28caa52c7d12f3d499697d879b2b751d3e3a785d49df3529477c819d1e7d3ba69328edf033a3ba2aa9d2651dc5554671c84408e131c3438485d4aa833ac4a9cccbd0acd194e32987b2aa631094013552b8f7e1f04672551ba6d231d2a8bc15913a15446704877aaa130cc4a8d4523abc2151a058c43f2b0a148c058822ea9ef33e46b380b6a25f53dc89791390e4244b2897c71f0e4a44baa7dca67075153e6b769748a6d70fec1fe821726d553de86e90d90e3a4352a6ad58f03ed442e204840b2215279e30689e6a99f0c7c62d545da8ba3e02a52c1a103323f320f7c7c903dd528e0cd974f10de227c00687f91af5526602f97ad1d250c1618285d4a9031f3cc17547b8bee1774aa054758bba554aa38c24d025d518e02885f92a11517638f8f82a8b3300c5668377182129ae5358cb6a8a32674143543f8296009aa17c7610ece4172a16c645281d507e2849064a81f1784ba08660a81b0164b09525da4ba5392a03d5810612060c9b953fd9a4e1dda9f5ceb1245d4f86af08ae8a7af316cb308ac4858b0bfc1628026a793611462d53a5997a15929d1ceb10ac13abe02d8eaf01154e863cc87a90d554e7e1c491e2a71f078c3b38b64a71b00c440e88032a551e76205879ca6eb37ec5745373869a180431851478ece1d948a353478a8a3a22998d0f503c23dc2996d04303c23d4a979c0310136190ca51479d8136190c2ef879ca5b30a9c926519f8b7618f4269854908cd16be2a585af0b6254348cf84cc899f228446297bd001e133a95eccfb0a514abe46d853aa0eb10242069074a30740e47e9904704aa17f4824918320854a7e852876121554a661bb8b0a9a7b34f4659467b8cf61aaa945d18908cd4916a728db50ff535566aa830a8abf157c917c65308cd486e52c84a917a1480e54a8cd1095233a28feceb10acd47ae2ef876128a233d28dfc0312a61460e81d85bf207d16662048598a30304f40f080311a3620540b551518d6a2762692c031237d20ee8f187852aa916fe2ef86430816152c35a883b0b7e22bc4648d248b331ad42ef809b0062190c2cc4fbf8f661ddc1f283d888bf117c2b14edd98b231442538c569d9f04bc9ca81591acd3b362b8856b171d3aee0e581c7004d3abe06d96469d1316942d1821528e122ee45d93569d0758d41be84990f320b3cb964e73aba2480c0414e719d5a1cc2734c4d52fed39961cc91e285db2744176406580ca01841174e4b894e28e2723c1570da65212722c6b5253134ae0178d2a9c7f176c8c14e3b8636545a47cc8f9248a4a32630cc61294a50523c8c0390d5d019e39d83b90f21015602a80669c7301547df4d6380aa358a717c0552f4938b602a962a831b01540c64e2580aa600a1f4c05507d1387602a8e249c2f0154bc346cf80aa1b3a6ffc0552f3937ce02a978a9b2b01548a84d7f80aa39926b5c0552435356602a91ea9aab01549b94d3980aa507a68cc0552859054602a81509a0701549ba4abf80aa48ba171c05505c5254e02a8952933b0154945484780aa47f2357c0550d5d043e02a810e8f6701543d9422f80aa08ba0dfc247037d07c602a81f10d5d1ebe02a806708810016007800501851eae34b91d48f4b0ddc96c479d8d6a1662263c4c70dfe1462356c3bf18d51a960d9929e8b17178c35245898d6e0cc4a8b88471cad161609e8d0289cb1ad46d1447f87a20e1a0dcc1b913390be6ae78de2853f0a7ca9c422985564932111c01527c1015602a8e168437142458640738e4a4eba02ac7a51d06086c3d28e1d0d5a35fc6f9819d00aa3b74abb95510a0a3b3c6ca8e3b084a0c8409d86b71cae24c409982f9066201cc14c955a80ab1e9410d8df30d5a1eac114805504c20d34111822d86ae0dc4641422398b61ab43d582290f4a0154130834d2d7a086e11685850b12086c2a385850b1231f469c421b8f4a3a0c6bf847f03c2088c10d80b903f22aba23fc58b0b0a1624272958b09da13cc63e8d6b1d1211bc236847f1d5d13962728dfe8b1737cc71687a51afe154c70e45878642316a272c7a51a321e9420b85850b123a0c27280550b0d13963d28e83082e16142c4826109ca161e2a3850489cb)) (q (ReplayFast.packedGroup 6 0x1842a38cc5d187647c45ac436386f20d8a883cbbf06e22af220dc3d103fd0176a19805c83a312dc23c808dab060b4202ec1d10072023402f9739011e0174a38979f09d641d427b84f50f62074caad810b2dd6568c31c8e5f1ea6411481c8fd3206e40fc82485f704aa441c019841b24921ad444a800f013612dc4628837233e40eabcfc05d03a25ce43d896eb011e04840938039011a016c68c805f094a397c6f89041157e07cc81a947d097e5714bcf93832b1101760e897390f625bac0478121024e00e4046805b1a320e1c1f18abf03e610043cc8383154a0172af5cc5708ea311aa44c745245e11e2a08cfa7216a0c6c8174ac18f0a478a0e8d48903a10d868b386c906af054c0a797a50611074692696eb2b4618e4047812728220e0c1ab803b03a2397caf541d187c6100c24c95bb307a0f143cc81d086af0e0c28089b923ea316cc41803b06ae556c1b08ac0a8235bac047850500764bdc04685c300be12fc25b96232821621662d8bbf0c3e31625e4d2f521592bd623c864f08cd0d561aa8af486af264c1ab8bc8b1073e54824831b20456206a5b8f9cb0ff39a47fb547187c61ec4124947124e161f630298288ca720c46ff464f8c9e194ac3dc3d1066951c60f98d62978703f4a384a5794ae2f0c2568bc0b0e70c8c85a430386060d3ab75d24d08f557667cd907f06464132976d873006a00cc7a14e4b9eae41b47fd864524b929d60b18fa494df1a5c85443e994ea4bb453784a714e50b8e1f4834105c5364e1bb8d929477052cb754a379476392c51b436386c62b627e5c21709453f1e1f395d89f0f44747c381df1f8d3e2e7c581df1f950d86c3d906b216a3e9c1b0902eabd7411c81b85e11ea600cc04791d700762254046955b0fb6017c7e9903923de141caf5587b851a3f447eb8f8d06c23fa231ac5c90b8618d2a23d44729c1325637e817b192961e66b39470adf3477c9555447839e560a26dc4db27452ea6a238b90937326e4b7c90450e3a41225cecb9d14a212a45d458778d061282c3ac68505d561ce7ab80311f31397e72f9724b0e309ec6c7586f8ea62672908c7c32421264625b8990b0171c246fd55a38982023a8cdd05521560c8c7d1486190c2466ca5c4ba58b1a2e923d5c5d90f5516261908588a63b14d498e521186ee484206fc4b501bd35be18c8d6e91f300d447c44138f86104a467c7c3119d173e2e185ce9cd300ccad14aa5808a2a92688c6d130151d363df8d1088bf1d3473441cd839a117a975c4ab25d52676130899c8c431764310448589561212a36c02d28d938362f18e0c99e700bc67952858c8a4a12a79c3df29e506d612b81b482730f7c09c49c78dc2271a467c537119d1b7e3df86de8ee31edc3b857c185225f023d2c5370f490c1601381c7838e0c12c36d54b2aa907ae11981eab0cf0dcc56f5317a62e00549234a1b9436619aa96cdcf2a5a5d5ac35cd1d069561a6af183d8b0cf51f465c58658fb222548eb58639602058c5bf4aa5954a56aa4d1c9a30a8d61862a396ed1db5617e1e691e309f959de1b48b14965f0b24b3b4af195ca2cb457d8af1165d0eae15f83aaadfb14c4b7e4305860a0ea2c2ec6010c06151c67d852f09b2452ac2dc153045d589ebdb8bd718d62f3a260c4c11c66589a6e1c1c72c25324e59c8bdd077e2f3a0e8d4332e7202342a38abf2bce57ec0e84c49b0b6370c62483b51925370e6e183bb1881616e5c18dc316ed613e5ac984f172957be18384e106112ffe6748b91196657bc5c8934d19312fae6108bf5183e2fac4368bfeaaef55dc674585997822f8c1e08b3eb0ab1bc469b4b9f969e5d345cf430585820c141d3585399f614aac28cd372db9613e5b98b9710da2da2c26cb9519de20ac64e54a999de2e54a548c9cb0972d6462383bf18b9611e67d851d00d560de0938121045d4de69bc87b2938b0ee44e2494d847a0ef44a65541aa8221cac15c7cb0ef560363409726b0170e74184528b80ca0a0a069d28b0ba9032e06580d3004d60262a384eb1db5600e11b83f4afff1e8c3bd532f82fa4cbab64c7a12d915fee2a3870f2c4926761c2899cafd73aa4bf557f7ac32505476d57eba82a515c21e57e58bb6518a861d67521853b3682b887390e63b345cb856d19c55ede5ee8bd70ae22ce2095c24f02555bc60fe81ff0072397265eccbd0ac55b8e10e80b71a39492601996e3143103d637d80f524913b3eb238ece934f2ce455e8bdd177e269c5eb422b81b2091c11596f1261604ac67ecd7f19f914562ee85150831397e4c98e5f2f6e316abe6d2df0a8d5f1e3858610adb70614b6d57b786f20dd456e57a587ca08baa31c28f28c55e7ea1996ce89bb00b426e5681ad023feabcec19b16515c46b8890a4adb35b64a32579580d632f2adecc7d2b7a18dabc5cbcf08ea2f5a291c3870a455e26bf59618af0f31f4ae297ad2c315dd682c8f0d051e3f52bb1c54720a95d3e4ca8b68ae935eac1434af190da2bc2ba0c5dd0bb241b2b9dcd672a4d5bd62f885f90bee11047ec4cc3960a5bd46615711ae223c6ab98cb1716022abc50b8b0eae5b5cb418a83211f595cb67e48313218d554e384834aa96305eca5894449dd33ba4aa95563aac62a3ab94c709069d5c3e1ab8c8aadff0d941b88c30adc30924a2956bd8e1e31f29ebd3d72d7a0dc4c1b56bdad7a2b52b6ec6590ba9) (q (ReplayFast.packedGroup 6 0x56b427d481197ba2a5458b8cd1102233b2a3bd4772cba5acc5cb565d87820ed464f4b3787822cda57fccb519da0efc5c94af795ee0ebc1de8afe84ff33b467484a719a10186a0a827f2e4e018425156278ae22cd259bc3b7166d573652c8bd9095a2f5aa16d87715112cae21a922a9637151c27584370a5d28de51b8b1b09562caa480c67112011d363a687bb0f8a34528bdd42d0f653416080917a96e70ebc5b94c8fb0da478a525c4a71495321e6438c8f0e0a3412ac5c4352f8d538e338816ca86b29b42568c56a85b267434640b7816e33ea368d3fb22da1b44a1553eb9a3a0d3a9bcd79100414d7e54a8ced09563342418d86f050512561838e2f0612053c24a8830a68b5974b0452d58f324b5256ecadb15d60ecc56e531f838a158a96ac7a10f524de2940c0152e2d1e1e1f08786975b0c244188e2e97372eb41db8b76949f2e7452784ab173548966368b6107723102884c7a10f521eb49bc435786ae0c2a80bc02f00a24892312c0510bf21892649cc932c4d340e3228643202d137668197a709b9440e7eb8de320bd3bce01a802f1de53bc600c830c9d5b573433144dd9a064d7a116c71f0bb61372069c0d32c3a08b2704ce0923d1034e11687d1317612f423d84710a8a02b4756862f0c5a038435591952d26034a756c22d097a1f44c5d85450a623bc475684c10d563774bb44ef1845a12f4144822d300e1f4435585e91a6d3ab6201822c8213007c084814e9d2b440c88487652201342682e905b0ec2415a45dc18925a908b611688bb14d729ac51dd68b2cee316a45dd453042e31e4bf983d3078a1f4c8fc83e3045a0b3c45d95e12d621a242a387a91c3a59d451d48bba7ae55dcc27958b284e11ec2528d091176111c23c4d09999e2c2c1b88c508ccf3d0c0898f9e845b199c15586a92e4608b468484a52f15199e333868f1d2a0b3c333d31f045a3bc482085470d421a8c2f482d1096a4a0405a94e30cae119c3338ead2bf606ac30182c7268a14ba940c68f25014c7e778847aa5ab0414b5b5281a06e3c2c82396a120753ca6b41984a9de31a3c165942c81a71aac33d8e9701a63b5610e821f2f293426bf98d090d1e3a561649037208e3d4c5e38ff69a130b3cbf94c358066551a5e3c033167b1914aa34a9d8e122a72515c2252dc522ae10b8e9503f12136426925086c7090c11c8a2a86ab2f1c1aa83628dcf15bc68446678cae02d49f59378851b15c459e422d98fa57841168ae9051a0b24347942c851b1a3c1168cc3279231f4af08ae9206e3c2c82390350bc200bc1de983123ad08b6298828d18fa578476a97f328a61f4cb7082152c8a34dc35584a50dce0f4c1e293c9045a199c57846e78fa614c41468ed5055631f4a2982152c8a34dc35584a50c5a175431e96e12fe657841e983c50a6231f434791990dce496c111927d2db51b9e29888ab15e23ca43738ef12a8d22ae61a8667a7922abcac4882b15f1149610e821f00d50a36146899320810a3645598bf115650d4a35828d18fa0a0433392b90fa61494c5348aba86a1aa425e943528d60a3463e82810cce4ae434087d30f961494296822525aa4c7c164947d2069149634088ab109e149498f8d888c4b4a04312428da86a5874a1a946b318a60141468bc7069a0854a298e5eb00b31f4c02989ab18b50d44e758c38dde1bc42ea58c181ba033c6fd58bf8806397ac5ecbdb157a14dc5e95435a86a62ee3e884bd0b4550b68239037285a3fdabd3c2c10ba956f65e08bc5166a47c45dd5435932650d2aa4c5e9253550d682085e90c6e180c30092470052005cc038d37249a5e9c3478c7d2b7a411c81b9435044a552481d8467096a1282161c2c30cb15d9e0209246a55f05bc6c74fb9aece16aa61acf29281e3ee22e8cc35255e1742c5cca59179e2f444b58bd8b16f2674945571b849e5c6ac5ac4c10c713bf6bd68efcb16713e423c521ba4362f5ac58c603094562be78c828b1fc1174682085d11f4562b6626903c9fe71c241a64efdabc210f4754860b06990a361468ff31df90a36146828b1e793fce148828b1fe52f1e55e8bc706ca2f6a9afd35f0ba96016af08c79300a0d6ac55c709069162a62f49294a55f06840ce8eee9f6700bc03d4ef1805e00d47784ef99626187c58a481180ee08ec40846ed91361c7495746e79df23ee22d8c6ed0b621b9a794cfb31e513a367468166b14f48ac1ad58a58dba20dac4fc5f90b792a662b78a98af57199c9dd5107898229b2333d1bd109e149c294860d0ccd0a06b0a827f282a0a040c497aa9327264c88352db8ce24b6a4c9c993313e2b7a883d10717b5628e3b08b16b1435fcc261589f93260dbc58a589d829e0c32661d6031985626e63e9709279258541aac99306de0d52655c3b5078232aab41d68319720f045bf5899996e187c65a589787662f2ab41c3bd2d0532c665c8cb30ad632c2bb8d65b02c62ea2a3ed47d2ee23172c4ac5090c55248e491936ea83b507498d579faf3e411202ec08f01b60172c49c7452d712c7651b84ad163962467588564b11f1a5c857588d8d2e3ea2537d09114de429a1f3c3e7029e5002b55c7a92d552ee62e092ba86c7316c1b18c5b17720d9455d588b9bf662263cc83fcb10f0c344188e1cb0b73e5c82e831b20495e967cf8323213132a61e083b51951053e0a7985aaf3f1a5c823555b8cfa) (ReplayFast.packedGroup 6 0x5c8c5b9d6a907762dcac92c05122e94a5e94b872eb24733b430f8ceeb243338430f8cdeb1bb3e9cc6e8eeeb23f026cbde591d96722e5430f8b92b2371d8cc8cc6450dc9645e2e49684b2272e4497c8b7eb207442429755338d92054a8a0d53302c910de21b922aa27f640c78f513da29a450489f85df227945062ec85db228160567868fd500a26052b54d6a916fd60568258f0d2cce4162372c5df0dc95ad6c898bd69c17256c6734c8db02a4b723f2c5e30fc932266758b932d6a33922aed63930990556be38bbe81670554059855d1c152db66468b6d0ade3222762c5db1d89593e1f1958f23e6593ac8ad91308ea6262c89cce70c3e3392b60c0d52b7d25862ef8960abfb07842bc4ec58e3a1b8a669cc550ada2d62241c4830a66334a241cec50905334e5c6856d19a5355634895fc93ef27dc6aa4a8393ee5b0411d8a82b22341b485b903111f23ea2c87d06f1ff6409c6b7906cb21b08940ac8d04b2173f447f38fe91ade3f3ac84d057216242bc8168d6f200d641e020825eb20b0a3c85a56c193ee35545824a878f761672540ca81150615ac5434ba3901e04625d0cba30ad62e8265fd6c1197d640e7808f0d1e4235bc78459018bf249bac7fc02309b2614a383d22b0e0d63f613893e6b1f7177420c58f9ad1a53fac7bcf431ed20c6c7a85559846207e45594d55848655621f2c3e51aa963d67f48f8d06363f42c79cfa5205a0c6c85858f1a11a42c42a590a2b1df07cc0b958478e3a1b9ac1fc28f1fbd5b26770828f1e95374e6e98aacac872ca41b886e699e315f42c0858319e1495692a83d8ab4b569482a55ffa04640d418b8f94ab4b3e8c18b902aaaf30cc4abc558ba08641042c7903caa2b008c0e382c696af2d5c62d54c3b1a6424a6bbd5a529852ef65dd8bc507662ef2110c2ff1aed07c611081f08837038c20d536d878e4db2343c6872b151d362c6874ca9ef0f24a8a455f8166157a058c05f0161372e12a8dca855f1e24157417f8f8a05faa37c7992c85501e364940684d30c6c1344f87802a611a70bc08729ed243e2ed890e885f10242174d138f525b225d5c7751c2d07c610981f0974f14dcaff476b877a1daa19bc409066d2e76335866d106d1b9e3738bab176615ac5d34b799a2634542568aa296ef0ff4c1f83fa949f1e6ca3741a786f2069a522ca4516f212b45bb40b7843a089405b4a4b973a293c2568a4a9e8b3ec40f281e31e89292e5ce8a4b149d397672e81fc9a1b05c40b780268dcf1b9c2b8856d1a191f763ee8f869f633ec486b81e11ed563b6515834aa47f176c91f4363847e0d8a0a9c30b0612054c93c58eb93a21a141745815b02a2252884c7992211569601995a4b1cb05cc011986aa177435487f83192175638ec7298e2ada71e64b6958e9a06a412418c9022b1cf09e41a658e5b1ca3eac18e905cb1cb0c7c1908f9696af2d5c1bb8aa8b1c740d482483231f2963860a78306b1bf1e2c0b6449d90e2582a004c009093a1a1c2215435a86a31628add15b1ec163761478f8c8eff3d547cb904f20ae46048294061909e1dfc03058db9a0a63663418008b1af29245c984ab1715456e0cd8ee09aef456c013451b8a6e1bec0be8d770a353d1e0cd8e8c8fbb3d1c3ee58d59fc2429ca208f18b1a73c6c0898f62a34b46947b258d18702363e8de8c7c84e709cc6c7449faf5a127cb7358cf9e425e16bc29098b19b416438e905c85530aa402e58cb8bee34a20fac1f503e62afac64c59f0fad2dd65cd83b7078215ac5ba4d298bba34a2c63c33f073a1ecac62cd0509410f961f28306b17f0aec65558a7ac8a110ab3ec0271a0a59f2c4fc2a300b9574e7ab81e120d1370e70795d296cf0f946e14ab9ae4e286a555cab9076e2aac4ca8b66b137040ca604c2f8dfa30babf5d6192fd561be28185451075040e9698102b09734d49918caaa4433c8418c8f0882074884bd685c102053b5676a8564a7df15149f756d1842e16a2b43c2170b4d3066a6d8f00938b29cc53b8a43138a29a260bd6d1182e5a1c56a4c17ada2305c60c55e9abd2140ac21c2a50c71137e26f89d49e8f078c0f28f46860b538405a83049d1b3a3403f4445844656ac22257c797ba610c5eb4ab995722dbe4ca8b6eae9f5f1c62b50c1ae9e2e527e2cb61148612b45b14fbd83c207947e244df9a6a137c6554fad96a62aa49b38b60995727448c64ca59f5a3ef4891831b21812dee6558bb3076e2dea5cdcb9b076a3292373c6e71a2560c64e088f2b00b08e42ce57c795be316c9b38c2caf4f30a456d936718815e963e0872aad8f5b1c5c656e39e1a41647ea828f2dc55e56794947d2f23092c9ff53b5a76a4b72bb6c50509f6053492d52779e5249dca3e5693852e0e1a0fbd58f2d2607dab9dc00b19e54abe0b892ae81bb033c06e8026a9cf0ceca7352fb8f464beab93c03f2c7e15440a483a298df31bc2b88b62ae4730ec62383b116b15b9e9dd91bd2981488696997ad1a6a5db48c650c7808a5364b454fc9852e48827d6cfc91f5a0c8c8634fc9862e0c647e456e3a0b23c34825989f1fa95ade38496a0ad675e9482847ed8fda5102b50d55724b6051c1a75517a9d25ca41c049d5a31a087c112951686072754181569382de05c4b9d568b85ce34d48c687a90f4627440a596e6acef3f54786946720950c0e69a918d044a0c0c4e8565da3c6)))) (q (q (ReplayFast.packedGroup 6 0x5cfe1eb80e32eca4b240ff47298f861ca208ac241022954463e583d701c65d940ff951125915cce92f957b854a55eab61c4c12536023c069554d870236a41c353138966560a2afd6c3262611acb6193132a9a16843e683d703fa1dec259855eadef5ccc8eb56f3a08e3d4cc3f9036ad870f5caa680e32d855bbe77e8edaad871df42798478ad6f527c9bf8d56a36346c404152b98fa64ae2b2fc66f0ce23052b1acb290dce14e45b6c36516d954660e0805c8b6f17142e085b6a77f4f24af553798d2e546298ed1f528ca4efa272c40d09c9445688a8761222d12e625c91948d1b34643464e6ba0863e547a990372046250c8244d4f86e60fd21c8c3912481330611e85370df60ddc6a7455580ee017478c41bd86ee1efc37d85370ce203ac11d83e102fa160419494131116223c443882311a2084447e81a9289e02842aa8141072201bc03a81bc97530ddc9bc44a789825bdcb2d8aa117523b746608d9887c7017409641f1847e4c74202859d16760824b2f4131ac6a01140ad824d07c60d442608abd17b21f1409884a5263a2f4c25381f1023e062473586ae894f129c4e3c05d23e5129e55e963509822f643e2815b06a204c4252931d17a6011425381730aa20534bfb8382894f271c098d63509822f643e28abd008a056c1a8813101ee03e407e8d67287e2f440a684a7263a0e0c5e980fb2fed04c61268130ac6b20345eb413180ba04c2905c05d241507c608f81f12c25271e02e8045049a0f8c0b78d67138e04a20c6c10f31de0632b17c64505695846b798a1cabd31e6cbff548187a65202ad8c603302d55fe35186389f8713547e185a70f425842abdc29b054e034aabac7670cc9518e18d957ea8a310d42964e8d805a3a3291bc21f321931d61ef83db18e9019603289e6a2875bbc5ca4f7d94563df26bfd4152fd533f6ba6975926dd271e01f80d928a11576adf958f048e33f4a9341f781b6518c09684bf094a093409480fd2b7e563c8f9837d03ee056c1a88dbb1afe0114b17925b138e48dc16887990f2e511c1d394bd31fe31f48a1984f2aee1574ac449c783ee518c06d958f2b7e35fc126812906fa36ec09684bf094a03f40ad8351075a0f148a1984f2aee56249ab984d0ae255bc29c89c6a97b13d423c546383ee0e0414b80db025a12dc25f95bf2b1e35fc12e95572d425adcb0c97873046151cc93877d143641528a1c4c118b64f246168edd18ae2b7c3e09142a8a3047c09286aea897093ca304d7f9afe567407b8d0c9f835a841c04f8b8f660d0ca284f7dad560d3a7a4cf7d1e923e2a7becfc11efa078489541f7854a07daa0ed41d07e112ee12780fd097604c2907cc5716b2311cbaa8c54a1831304bb84fbfa97a1a5cb9f46078c0e483a5d6ccb51726337c50b8cec97131a5ca31435786760d5a57acb95171a14dc55749f9805a5f920fbc0db03ed1a36c4e834e83ef1a340fb95bf2b1e04b45d6877d104a3efc57a84ff13f209341be840123ea1e5c86049f989fe0a5c4fc4af583ee1df4412812d08d23efc25f8049094a56fcac783510a62139c2b18b89049a0df40948d6715ea056265fc765285e42da5c4d75108ea32fc5c4925da15e1d8c8584fbfa0ae416ca178b9693f317bc0248a1b05a211a416084e713f247d441d8dd9126e10ec9154bad8d1a07dcac782970512042c3be9815175a09341be84010f2e3efc28091f521813efe3468bad049a04a41be810b05120a5cc0a877d03ee3efa860c3a728ed3efe09684bf094a56fcac7825b1ace5b0c57ac2ef15e92eb6346877d03ee042c14482971e52605257ad58915ea2d6455790c117212bd61e08c5b18ae2b7ca258c2c93f30e9c3d095748d1b563cb2495bf2b1e0a5c260810b13f2012416495930d1a09341be83f904020f1470795e91ace2eb427384d90b4e31f47b0902b214a42ac7d190a912c30c6c4b0468d852e27e416495932b7e563c09684c102160e0425f84b708d2649c1a78af509fe20ec8f193bd24560e241e696350fae38e47df868d0c7a55ec92e8f691ec63d94c238f60a4bb64b492e557ba00a3e3c803979d1e012bd64fc812d08d20a5c16484c10216139cbc098c90eaa64ccc96957b32522bd42d985ad0cca4e0448d95b11ffd5e0609689f9097e151c28395bf2b1e0e04c93962509ce0a5c1a784690592564c2f784c1021664bc1c498c72e3e18f4c99992d2f0164ce7b38f691ec63d6c7a68f5f31f21d84c98c54b232d5e0692e8fff1f9e401c8019009201a16bc2fc9780b25f0b2408583d90eaa1ddc69385f1325264b47a1802d1dc164b601580311ddd64a6abd99291ece3da47a58f5b1ebe09542df592995ea63e49c08fff200640343219780b1f3177c2ec90b495eb42848058fa9216e2bd4845557ba15a3d8c8579747200d2bd635a91be93f314144fc824d07f204b428184bf025203dcac795bf1c1e57ecabd8af4abd3093470784c104b60f146b38bad02b1392ec94847893f31414adf958f052e27e412781290702140c07b80f9324e096c0138157069d27e614b8289021657a41ec82c90712140c9768e4b229a042c2a395fb0a3a63e44398f1a830327e4586818115dd09b62fc826cb257378c78855e9879a56fcac782970702649caf457078c8a5c1ac94ca13245e1ddac93c7a1067e4a4c5974e93909e3a4ac8ad9152f155c8e3c48728ad53) (q (ReplayFast.packedGroup 6 0xd0a1a0c2cf0596033c12e81f106c64c5c1a04363a18e2dda1a1c37d311261aa1a0c2cf059664240ad80b9059e0b2c36a80cf03e2490c27d8531053a038c1b1925b0efa19d41a0905b209640942f083a326a60a5c1a143418efa0a24c878b7b1bd61bd49a9829705464534c85913f06820144a33821929fd1bd65d2820508ae32a45258aaa8ceb2e6c82d9025285e39821b1c77d32120d8c5b08c4118da50bc1dc905a86c70d8c6378675095a5e3c47988f5104645f408c820f01d64f5c0d28ac48ceb29dc53489c514861d840334647a0ae40b41c59006850b487444a41f1850a033c0f88381052e0b2c16780e32d424e0c55c4285819e07c415182cf1e1a4d4c14b828907020b3c82c8fd50bf2416c05c832f288221148c3889d12124b74a859193246507c6067825d059e00fc14280e32aae499c0f8903515d226acc3593830de507c627c9267059e0b2cb939557007e286c9c1986b15d207c47fb811d206e410cacc85e11226246c8d1889d2fb258ba0f8c1f12061175e2f0854e850b0b3c142879f204a0e8e167905d0d6e40d418a905b0bbe0b2c7fc83a309ea415c825942f295643a21d1d05d206a0c5482a872118b50a163cf82cb059e0a149f49726850b0b3c3be8df483e3411c80583110716316c61c8c28819f4b2416582cf320e1714067916d03e20e8c3be828506fe0d6c74a98e9023a3112142c38324e107c6c8385c5019e45b42eb85c1249a497c96482cb059e496c111814d050a07c41a1d05920b641747fc904b20a63f5420c85f91c2507c63be972700ba02e455c924303e244fcc87990b068235bc0178051051e17e4b33982d15862f145f185bd043312b44ca41f1a27e643cc85802f00a2475c44a91871ade0a3cb33982d0a1a616459b96271b65033ec8385d7249a497c02e92c905960b3c19787790432033caab81f1068344fcc87990b005e475c44a9187288235ba0f8c2cf0ef2086406796a10f421bd416599070b8238a4964877d24b60534aab961904460d44921924d24be017436a803f0172056cbb693a532120d0429886470dce2ca43df91572eea07c21a0d76d274a642429886e718ce5754370893e819f0b2c167803f019e4ab468e87990f2e0d3ca158aa48433038c1658219059e1de4c8385c11c5237b41a18341044646bc7168401042e0ba43d192d324b6053493392430b86493436a803f0ce938b61658219059e1de4c8385c11c5237b41a18341044646bc969925b029a499c92185c3249a1b5401f87970ce907c60f88be28ceb4e9423386749c5360f41fe8b772aae1e64b264779a5920b2c167803f070e397c3bc80e32aae63923bcc77901c62ae481a4e1389ca22526b7d02f216640246b790b49beb038c50d4debb1d20c4418f90328dab038c1678deb2fe61e7c165821924b6088c0a3814d029237d48fb940115d2384c71682530fa212f4c5d97a127425d6c354867b09ee19f42f486d49c27496c0a682cf2fe60b2c01f867f096a4a8c9d086a9157238cc92f80d30c5a13d423698ff1f72089a6fad25b028e0b3cbf982cb1dae1aa4bb0946b097a0d2cc4d982b15d25bf4a7c8ab921a937ae3cf82cb059e4d4c3549761074a12f4071846b24b660ac10294771d99371e4d5830c8f3f052c1c2c0e324b5099eb7382aa844f435485c8feb21a639fc8664219859e02e410c82670596089c6f58df51b8e35bc7104227870a38a210cc4f50f3e08642d38e13044e1eb42779362870b4b241c282a51be10e161c298331be353d46f84385870a0984964949b055559b632295749d2b3a5486e90d70ec2436a41ec28f107a5102170c2bb05c21ea412d8dfaab9f078c95f5599859e0b2c81a8ff72b32411aab3cfe71f9e3d2c7348fd6a943409c7cc831b20dd1b4604d94a08747070c36883a2a1e30524c7750ef83ee0e1a874c5e30dd53ed6b3685049edf43bc7b790d121e23ed48e390e8a4f33aec93c5523a49a17a471990e4a91b1e6419f83e4a8bf0f4412481711a1a033c72e52d5a5aa149a515ca2b2d560d3298bc6d12aad4a5606d82d0a33b0eb4168518585364a5287dc60321d7179431850e58c724a6c06948d386424e4a150c2a100b9146646982112a461462870c3892919437e14d9316a037559c03c4b8982262e22808c2a5248d3dce0cd8d409c9b17a415286030c6d392604c91850ffe245ca4e80c70772355a646c5d9233919ae15181f68af3478cb0c457797ba625cae7454d8e760ee4b3945118c8a190c80d43d5a15a3c6c64690788443038c110976507ae041a110d76504425d540b783d70eaa074ca2f8e4d21fa392486f90fb0bc2038c7b9803307aa439487c81ff09e245dc879841d1cd25e0444a889f1136226480890eb118a201447489172b06031c06285770af21994331848b001e5e3c2a687c50b7619ac87088ef09a2144447e57818bc21a5cc10545f81c65d941eb855f270645940ff84f126c714ac63e43d58136517c9bf936284430f541108ae8acbb0c44816422187aa0f5c3be86f12706397c743977104f2349c3bd80e307ae4e0c3be9755114e45940b884f706960884b2e5771b18245941a65759a5e24902baac0e3114e13e4bb2573facae5a620b7c16f2ec958eeae885392c755446693877a82df1794a8886312e7e0f5c07188a722c245940b7817109f20a9c8a582d1016a11e23bcc7990ef1) (ReplayFast.packedGroup 6 0x57a46ac863890f70a94bb38f6710f60b2485b85e312c6402c04c8d7690f7416c15297671392258c85b85e306464afc0078d771ecd1fce3f98963054a5d9c43d810b1c423d9c08990970c72240c0b7915c90f70a9431c92e9098221ec5dc47f3854a258c9269353322102fe3f9807b001600348a080be8fe71fd43f9881b0ffe39e40b249c9a6a63ea24b1d3531f520a94bb38f6703c242ba481c6a30d425b2a43ed581079a498a43dc16f149119e62f18e3c8673101c029986484d30a3c71f409d8bbe1adc01687e523865c143ae8757112a227c44b881f0139075601a84070d6e04ec895841d27264afc3ae8757112a226c11981d50266247c71d9463291605ec9a686fd10fa21fc43d88710422240c19c80950c7e09a216cc5e12b9d03c601a87e4813b23e42c582330266518c0d88e3b0d6e04ec12c8035080e258c07883970c8a20dc04e91d50be6272204ec04d013a1f62078c6fd07be05ec09d8259006a101c43e887f10f621c44a0821112063814b0080f10be61a4431f82d90cf1255e0d8876f12ae59a44aa8db5009a0842956c5f30c7e4772951c11321314a0e34b972f29d549c6147982ca4bf02ec0378012a4bb4e3448d521d88f611e425a9582a3ef12f423d51d58ed22524b0051939e1a066c82a5185846e313a58fc7630bbe2c7a8bac71d1fc91f963f2928ca2bb5e8c524514d8bba550a895c5df0dd64ac420e5107854a4e42874d92117a9434e33882de92e31efc4b850cd8f025c8a863c6051a690f3e785903720720f3c82250c1a49a13cc7d592d91f4e139c7d08fa505120a641518f8d1f2a09542fc871f1f52176c35a85bf0ebe3e7449984690fbe3e7c34b862299e702642f08d2b080e19140ed81d50056544caa3894b19e61ee444a810d23464aa4338869d1256084409b804f1b694096383883a9f0f00747c34d4f805e52fa3d6c23d1a9d01963d680649f870064c7f44db8b96136a541c7cd142512e63e884b88e031ea4a4643c987921c02385c70b28a10eae2a28fc28397072c1d549f7950616344fb4feb9b02545a0bfc24302fd3ee629898d09f6f1ea4a3749698bca501a1b6c36d12d1136e2e284da9eeb0d94a5845698bc25c4c8ba4517838a4d0498384571b6e037c67687a3263e081467285690f76264426284d51eea2a4466b84a30486109c28b8b128ad307142528c3915124c1c22b87a3040a15a47bac217267a3412766c0e330f5264622b89908603096c12e82c11bb20c043848ecc9e8b3bf49154edd8382563a766c25d2bea175421c8da89cc3315c6288edd0952441a716d7610f961ddc3778eaa978f0a3cb648fcf178e3f5a714d27f1af5384ea3895769beb36dc5ea4d1d8f7e1ee46774d098a8a5552683d8ab15d128ce1198235046e28ca1bfc1f706fd33eec8a9044997f45742ea82790615324e7a28fb11eea077c7db4c6fa212151a620d46529c232f25d2ce5f19252a8607d9874894f2e9426084a500da036c02e9647010a31bcc4f8edd037e2a8462087992b76129a620c05d09823b7455084a5313e31bc0df8c41010e021406d9647272a2e940368ca30882172c253987909320f1426c98ff061213d40ac44a789823b7486084a70a6231b42778f94995303ec13a4ca3ac4a14b2637c0db094a11ea636c52b0a52182c2204c4180ba036c2529647174a1c3cafa4ba5974a130476e8aa18982596c1b88aa0987312940df4ba580ba0a8c5bdc54718fa41025bbcf1d022642525bacb112d7e28d25b6cb6d0f821f0c6594b6d99ce1f2465b4b37a3a20aaa57bc7612d6d2b7601891d7113e207c56e8d7695e300c49ee81df15bb003c0b245bd80a200bc2f092dd051e17e444a982d29fe153c2de91870d2a08ecb809440957317a48c24aab89165612534c5dd14d12a9600594fe95330a4439281a1250529a6b9d94fe938b4dfc8ea49ab85a65b9a49fc5ef25ed1e7e14c805c8ef3014ca6394948eb72bdc56e46f582265f9236ac6e716da2ca235fc21f042e07e233accfb320513ee5d28d06874715c454c438b90e6410a1c2d637316218c21b1d4c12e910d066848cbf24b90ac60c38346853b0a8c938428795e25bfcb8741f1a04a417418a90348007038c143800309ea033c16781f124860974165803f24b611b408e8c7c850f0b3c16581f1000613e43be84f52486038c92d972708da0814a3b88732255000e001814d07090476c7f87a10f521964884400381c60b3c0f882cb007e033c1b1834122d213dc12e828924b604d40a38149023a4d4c14b82a3050e0ac400190311fea40b4813829d1e110ac677d8fe71f9e3f8c7eb829d805e19143b395128007000c850906d215242cc78f86bf31f617e4a33802f0539000e0018f01200a400c7fd900928ce00bc35f85e1083217e414ec895275e2314a9e400384b219141c5800320d6419483485d90bf2103435f876723b9000e32285e10832503c44a889f112e22648d191870ff21f7c48b82b12c5e55d46ab867105aa000c00580a11c2a42948568f1b0f721d6c03f819f0bf251044e4926e850f416c7fc9053209640947ea905904ae191420686bf0bc2537420c411d844645a414e84f724862ddcbdf8bb90de662441439645023a415482b90352c862b8208ec11d208640b47f186472af10476373811d16ea319a08ecb29194604741b8959e86c70df493892672aae))) (q (ReplayFast.packedGroup 6 0x358c5e583dd0e760ee43b7876d0e2235526b1c9b7136a4d3c1e2817f176d271e5ed8bdd2d6a2af44e3991d2daa2efa4e3c57707a2035c75c457797ba5ad45e789c72e12397cb07991d0aee070c23a8df1048e5c7406c8dab2e7250cc6b14577979e30e42bb49c7979e2f6cb5a95cd1ce62af21d9cbdb17ba5ad44e38bcf0766570455e49c7ad6a2f747d9991d17b2271c5db83d11d9a038c874856b1b66296475cc49900ba04c4a6a49c7ad6a2f747d9991d1d7203644e34eb9ad6a2f747d9991d0e7629641218eb909863b3496990e9055a06eca2a88ef310a21e41db83969d7318e49a78eb92d6a3e245ee8fd117953e269a799231f123f467d9991d01c63d727d9c57104724d5c90b81ec9f13327430f8c9a9d733e240719477059e447a70dc0530a9d35be4c98d6e821337c4c438023021135be5df8b3917b629645ec8bd3157a579411a972a9a830ed47cb4c35844a5aea0a9c15325392f9e11e938a978f3c7c0cc8fa8963f0c5c18c8faa95e362645e74569833615a2397c6fd0466468439742338466581256ec0170046006a139c01704e528a61bb8c4292ff0a5c12e825b262d0b869e0827105c260a2139c023317d006e139801a8d5b15c435647ab843e158a35dc37d2fd9197e6da92268b2305f43e485352c65145600c82ff30d511463e5862d08de19ecc61426f9be235ac4ce82aa84cb59ec5f340cf851201741448515249a495c22882651eca0b3c165804121665dd480494870c8a4e4c6b78763019e1b94c6e426588a242cc13297750a2a11447f280510512493492b802f0bc2107444a889f113622648c3881f100a247c48b8e490b226374022922d259217149c98763163e46b433183190b6616ec31f902f0dc645b40a587bf065e09bc32f81132369197e40291e70189164657881df1d7109962288fe50a2a0a2492692572166107444c8917113e201444a91a30bc2014412a8e191c3600bc20382c920124784210864525522cf46ab8db507121cec16b82650f7204d48db88370d761ac4186902e88a31454144924d24ae0a3c2ee92dd112a227c44d88992346201448f891708a263749648fe727261644b64865f2eea0b2456e8fcf2ace2f1c0028d9f23c210849548d570d2a044490488688cbf1d8c8d686630b76187c371459185121144c6e92c90a2a0a3c16782cb019e642cbba44518a2a0a24926925725ba226448b828f12fe4e4c2288f4b059e0b2c7f397751f9e1d8c191864525ca187c32f445192fe4e4c28a8289249a495c96e889f100a1fe444a828f08a25dd47f3859100ee162c7e88add027a1eac73291e314523f3a2c8cadd005e003c00680c102ba3eca228d2dd113e20142ee802f0646077c2288d41001e16424bfc5150512493492b92dd113e201444a85dd051e17b4c8396c912fe3f7c09e8add2eea077c75c886e95bb00bc20382c91f9e36d403894e492ff145414485ed320e5b2492692570bba0a3c274970b03363f8c404c1e115b91eaec1f909e8a2b3c7c78e82891df61454790948700825b2401492c931ba493478785dd083a225444f88992346201448b897f2eea0b247808e6908422cf495494e51aae1eac11a81e10e764964075880892ff0a249268f0f083a227c402881f112a461c44c9487005200642ee85f903be392457893dd018a08ec005800f012a4afc18b8f090d92459c197826f12fe18fc16e885d101e046cbc08755249525fe2ee8c3526f24ccc4f445158dae1454c6e8289249a3c3c78f897f1dc20b2c1678f0132365dd24bfc2891df63c7478f924d1e1e101c2fc841d112a226c44c891f122e25fc6d18f0105925dd41918b1e92ff0a2478f924d1e1e107444a889b123e226448b897f1e2e16ec35b91ad1e125dd48f182c907121084780451585123c749268f0f27263c7c9e596c9083a225444d8899123e245c4bf8f1709d614542dd895d1e3525fe78e85db1df617e435a84e51e020b24bba87630dc6187c331451585123bec78e924d1e1e00cc20385db0bf20954b85871d14321454a11897f11294f2e16582cf019e44fa9c9cf21320a3fa215fc2bf004d4e4614b85b704bd4e366ec8277260d4dfe38e8faa8e971754163874b2a2901ce2fb8072a6c75254a76853729694d060238550a62f0ae4c2549919322115ca9747e186e21f82983c2c1057e602a480c3e1120120f62fc883c9bd712cc2d441f19bd607c297bd095207a42642a98f9ea56342542fb9072a4ff3c7c85990b7214208b47d452639be219ac15551d581d647ea8a0c09b0c864f2a6e9d7971c011bd601586970de9059e0cc81e102cd2a8e20491dc94fb11a42514a4794fa57dc5514a339466291c6e9512b83c25ada6f8d49b1be13d1e0168f469cf35344a494e3d8f8e600a71dc3152915234e0cc88d2991f1c1c6474d5381ae3b74b2449c989e617bcad38e3509da13e4854924d05123ea478f8fe7215e27248508051059e04f46a981e11ecd38867b38113212d381688498529b7b31f48544d53805a066c6de47f386461fca43dc0511af61c7443d49c99e3e3ea482d8fe7215e42a4850802d00a2078c0cd8d7b027a354a4b1d48700325602481caa9166a01dc52140cf819e035caab487d81b6000a03ec0510e3a01f443dd27f04d11fce3b28b648e031c04152924d20d91c067198f1f2022006415287f30e0221ecac0926310fa) (q (ReplayFast.packedGroup 6 0x36ac75292d91a66066c29f87212022390a6d5c71d296616c471b83231cca396a6cac53b192e11a467b84ef1b1533de29d80b31c5633dc74c97e3118e239cbf08ea099ef11a464bce2b0166325c29d8e67016638ac2c185811cea1d84bf088e91232543c6e88d9526262a0c22b84d519ed3656bf8845709aa33c264bce6f1b9a39d229dce2b0166160ca8e88b111d25f8470a443d8b061604a6240b3816639f42348ea7013602cc73e8e2b0b0615fc22788b1119223a4bf18ec109de367464b8ed2816738ac2f1803301663b2c376864d1db23a9c29d8e8f087a4b3c760453b9c561bb476c85810afa4a3444a889b0fb6236c216853b1a7e1c841548e52887b160c2bf8603091610f426a8cc8816738ac2f18d951d1e36ac76080550c9a3a9a02ac51d091610fc67880b30b4201526d5ce2b2fc6232444d97f49b2b365476c8e2b2fea22543ed842d1c6634fa6cac033143e38aa688c5810afa1c7429d956b31f51bb62c0857d0dd9325e2bf857d2fa931d62bf857d2e6a5fd2621c4ef0419242e2f1928d243e225c2da890a95471c8429d4a1fa51a10ae8ef842a905307946bb46ed8dda4a323a9c1d32aad10b62c1858108590ac634a93d310d21adc41488370bea35520e1c2b1087a35ac0e18752942727c4b2a8db08e7f0904bb742b180aa10fa133c05524f9061630980ce81ab061406a4227a4ca0b2424c421b898238cc0fb863881eb0a2431c80ce801303d40048aa3266a12f4c214009801203d42f7821b09e61f3499a85a7097a085455c937284372a8c2af89a5001203d49fc85ef266a12f4a5384ed0c622eac57486050c065aa411340f5943e4fe400485ef266e26943e684ed142612cc2348aa30b4e085410b821b1b2a109407a8381070e46f413a826704f214443b982c90cb23f1a13cc43f087a007cac0945684cf09e413b8d271f1503d66ca84f909da493413a80f52fa2099a07ad5290a520ac407a4511a7061844a8840f5855609842e88b1315f22c545858b0f161a2b343df873f01e90ac62bd808b2afa5604158865084371f3455185a7042a002450984f908d212cc2768a1f27f24cdc4d287a90cd257a4b7283ad0dde3684926821b0a2215ecafa957d061619465749023208240fc81c8e7f1fa5144615585d104c229ac5808a351cee2b3210dd24d05125b9427c858d0eaa38d472c838113920cbc10d85111e323c5c78898951df51446b468511213e41ec853853d1f4d14462ec86651226246c8c387f7288263546bd8f8c84373684b7287a90a4e1e8c3e6863d0c861914c6190e928ae5604011957d0ca23c14288901d1f2240640cd821a954713cc0044a1380121f345094a1f80121f3425e8a1389e6168a3bbc27d28ad1bd625996d130ed0d762ef970c80131bd400489a515d21f343bb877d1a22157c3a383ad14264cdc1c0988315d231d45198a6d16b231546238adf185a316c64b857f188605ec1ae888f04c2084407680eb18a24f9c5f446f58f9a1ddc3be80091a2226942af85ef27fa17c43a18755008e499c11184ef09ea38145749335096610fc1c082c9154500263e685ef252636b43bb87430e8e00249fe86050092493415291ae80131f343bb8a1f065e26943be855f0e8e17bc99b93fd0be21d0c6d69293142616343aa84251c7a4d048f18dab09fe04d4011801f030655f42a291e70c225ff421f8289096637ac9f38217058e002423686f523d246d432290991e423da485a92a31f7d47a612b8fa91e3e42cc7b390a11fce00c4a20805101321034a5751e784f2493271eca6b1c7a008cc3593eb04f20e1a71ec3ad146605ccc388e3d3106493416782c9052e479a71eca6d16b2315461d8c4718b22fa464b8e3d0afe0f7433880eb110e39dc3f5826102ea5ca28f3c6111efa515cb0c93eb030e116c21f51b5b1f2355c489891b230e200c8f39409236a3f728f3cf1d09ca3c5a8dad40923c23d2a37acf011f9e402c80690091e9a1bd480051afb0160d240118daa954741248238ff72072408c2ef86b704ae19145514a1f897a287a8d0c1631f2d37c636b877c86ff37c41bf50ef9be243ba0facdf103e919ae6f8866a831b37c40c6468d9be21a328bdcdf125a907de6f881f69f1737c47c5455d9be215728b3cdf131c1451e6f8928a9b8737c46e150e99be245ea24acdf109293f466f898b69f6f37c4c4e414f9be2053a327cdf10c9d194e6f886529f1337c4c1b4bab9be22eaa75ccdf12ca138e66f896609c5f37c47db4e259be2584a70ecdf12aa102c66f880b08f2337c43c847af9be21eba02acdf100a9383e6f88e389bff37c47174df39be238926d5cdf11c391b3e6f886ce9b2b37c46ff4d6b9be237ca6b1cdf11b2934e66f88e0e957f37c46b54a879be234e20a8cdf102a1271e6f88abe92a737c48d746af9be21aba087cdf1021d1ece6f887b2845f37c41174785895a4be23b7d40b09aa5cda3a6cdf123d2254cc61457780ee2c021d9d6b517ba2f642bb89c714b25734121874d07662f2c3b78d632f711dbe1e381c3049215ac3b781fb17aa1e14a32846b09d613c4b84914722350ece3a696b5138e296412195cd0aee2f741d980b91b565c245434dab97b65ad447889210e762f641e897a90ede49641db8bbe8edf15ac19a8bd48e9b271cae68a590aee2f6c5ec8bdd2d6a1d342be991d2f6e4d5c47788f11242) (ReplayFast.packedGroup 6 0x49630186a10d461a3c2f384f508de4b648cc927d0b565eb4b388015003a007c283851d0a4213cc3d988470caa049415082cd041a026c321842b0ff62014450891d08a610b4a8798f0885b2574810442ba00600aca4f81e11f410b363478f5f0a96133c4898cf51ed10a86770820d1e763bd478385df0ec200c4895420d8c86152c2d784cf23950496290851d0a0e39346fd8df3213a40b485898f31fc65424821403f8c061a8c8cc95852f5a0494237803e824b1a8435191990b5614843d9851d24fa007402596710c0612f408f84a508f2179c27a84f3108e349c32a81251c9a3bf4ac44125a10e1d847d591451f0a407c018840d027a078432f411f8c0611a49fb981b007f441c0694037807e00da02ad68f313500fe02a89ed1c4600fc2358d7d1c0600d429f40f3a2a635ea01bcdfd01e60154237805513c2160c236803713b6275cbeb958c81e703cc6be403f80aa00fc0018125023e035c35740f390fa015201bc03700aa11bc150408985364a6a02ac58100aa083422684550b0101566a880890afe15f421e82cd085607842ba88e311d2231444d97d3083a03cc2268e8f00aa3b02215c581089a14c40798463011200dc36b8d870916606c3268d751b3a34842de8d9b0a8a16aa166cd510112118c01b842b059a366c6ce841d085a2252166cd51011200cc2bf857d05991936226858101e6122c2a2954e887b118c6cb80891aa200dc2748ebd2fa6232444d841d1da510b63ed842d087a34849148d74885702242ee8d51006610ac8eb40f39aa203cc6b288a1112a286404440f388c602246a8857f0afa3a846c581e10aea23a407945818afe15f466e85810b06113425a97c88b03160422685830afa12dc66545818112105c22684c308ae11e2106c0b30419118e01b98b3089a00dc2bf857d09e213dc23185810c9a122c29385290f4208742b28cdc8c9b113401b84f109ee118cbe585818b0615fc2b9848b199202ce1d58799016515ce29396d30a51118e231820d889a160c2c0820c88c715fc2c0857d19e2115c67f444d8112105c23d42cd83c215d4474959a81671e5c3b740898166160c2c0857d01123354106c4b3198d0226044820d1b063544166844d1ce90b3610680b30b0615f41668463199614ee245847888c702cc044853a859b02cc04485830afe118c12581f9038a0b32231c0891d4600dc2c1857f0afa33746659801038a17b423185c90e1613a4c81420d8166022401b85830afe16042be85eb041a11a42b98cdd19963354c0081c508c61a0c0fc84351f9515ce106853b849607e40e284558b0615fc166c4b3199108366a88469006e17ac2bf85810afa08346cb8d8b09da35946c888b1119223a426685730d62561a106c469006e13b416681e11d7a3a8462f97d2816702246a889e5041a02cc4f0844d83c20b362c1857f0afa2e2c5c88db7171d02ce4f081d3041a0b3447180b2859b00dc46297d3054313b44e940b38afe15f42ba40899bfa13e401bc0b3011235b405980891ae600dc29d8e2b1ad211a46b04089806e11bc29d4037811200dc01789190a7611ac1508ed30a7e3a82150ce2b0bc6475c44d88e9112a22842bf857d0dda15cc753876508aa398c1668de4811314ec05980891c5500de29d80b31c5600dc044cd5b1cfa39d46b4846b1ccd00de044864d006e0a840018d9685433b4c29d80350a7e23aa01bc0891c56113401a86ed1a7e38ac01a86ed0c9a236476c82a11b7e00dc4728e8f13be10f2472c64d26c1236601b8e2b006a1bb450f93611d1d1136044864d089a000c6ce444d9c56178cbf088e92fcd0226715864d0a7602cc6b98d6d1a3e3734bf0891911c600d43ed88a1089a35840448d47087a35146ae8d1127ee35c2326c8e50c9a23644bd80db016635cc7158dcd1a8a02cc7158d1f1c6634446b8497b8a7602cc6b681231a751936472853b016601b43268d5b1b06049408f803f2b3a1aba326c64d005e14ec71589190a7e1bb4475c46b1d411bb62f188ea8c9b00bc7158d9d12f63b2c32686ed03423b643808e5292f725ec2758ec092f738ac01792ce91cb25ec47289dd1bf9277e8ef91c293bb00b471585e30afe475c44a87db118a10b48dd8e231c56178c8eb889b11d214ec29f97e11d7a3a8474580551d8d25ee29d88d9006a24640918d3f0a7e11ac69949199c56178c0598d731ada23aeb7b97e091cb056c298850491b314ec0598d5b024634b2326c5810afa55b4b18453fab22113229dce2b13b6177c05989dd13c214ec4f28dcd2fc2274c47188e91142226c22691d72386275c017820d015a278c001814d19f2017229dc0b313ba27844ed8e2b08da35a44eb40b3816638ac4ed853b13a627843b08c7513ca310c3b0857d2bfa23a448c950f13be14fc19182c912f514fe3b0857d2bfa23a448c88eb12722dc44af453b9b9a2782059ce2b0166177c29d80332fba475c44d88e92fc23af429d8e2b0166236401985df23ae226c47497e111b622543ed864d1d42365c2c0857d0a7e3b1c6888ed126a62a8c72848d99c5602cc29d80330bbe475c44d88e92fc2236c44a87db0c9a3a8429f85810afa3b1c6888ed11c665f6c69d453f80aa3a2c50f842d087a3b4469d82a11b7114ee0598e2b0b0215f429d8c9719ee11a475087612fc2239447488eb11b2246449c950f1bae365402484e71d3a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd8629893d12696151465c8b97162e336c0f195dc86bb139c1cf836106ba138471083a3054e1a3c32a91eb06420a94c56465586ba0d842708f5f0226423a270c39f07460d7436b8e090c5e18b423484bd096a139c9d184e1054a40fc0cc854716525bbcb708ae889c312f4afc83a3027a0e7c35a835d097a18b431784e708d24e8c25a84a50dae382427a84d1119a207c1528873005a14c40e981ff02ca0eb40cc85472dc25bbc1e58cb126d255da1d1c4e7073e1b5c70484f50c5e18b4270846d074513861cf86d71c120d741b084f50c5e18b4333846907474e8c7d08fa92b2e3e721cfc4f5073e13cc7d5439f86c20d74279839f0c5a18bc27393a331e20a948248199161d0e7e23684692f090d7615384f509e60e7c1ae8eee873f0a9c790435d854e0d7423684e71e3e0a943478f1719ea244c46286b523d627641908f2a86bb0a9c78f84f309ea0a9c347839f06ba0a942738f3b1dea3cb467a81e1064249721aec4f51dde0a941ae83a31e4112e668d87fb296d0e8e01881e10ec2177c8e383212d6e3c9c1648f0286bb04f401881e102d6207449c8f210ec20d721cfc4f51dbe3bb415284e71dc63b9c19091ea86c30e7c2798e0905360a94273862f0c5a0e8c32a8361274212e43e994272fe624ec95396b10a8e0f146d384e1060d0d8626084f31c12139c27a862f0c5a11bc234803f27460d8452681ff1d460b24b128d130a8d12e626084b88cab130425e93d1097328f4bbd43a389820e8c25c8a73097a4f4432a44b98ae215ac52184b914e10e8e1d183eb0cab130451e904689733ac476143a3898242dc3708a85125e2c94529439f898213cc7048a9483eb11dc22d81f486c30e8c54d856d153d0d5e69e98ac83eb139c15384f303ea46543e587d3097219fcbad93a10a62130430982a5053601249ed8dfb05a20eb44fb8ae9315a410c540977b148d07d68ca87cb0fa64e8427a82a709820a9414d80491bf60b24baf81f51e522ba46268fb11d2a29520facae91edd00e601c940303ea05ca19ec52f092630d2186c4b52ff1082615384f305521794b614191895a090c3e080770a720de4b81943125861e4c107820903210c0662d8b610a662d72160c5ed05810b167c48121024e299c7db42c181221b2419e8213042a0b043a3830d1bbe008c5508655058a389416842c185820b16ad3939a858302441ab83610ef61b24048938922be2a841c082ff070e1e6c3cc87b5067a084c10a8f891c4a12941278217046205bc152839f057e0b1418082c10baa10ec2a3439f81224e2412d838686030e1c152955707020bfc8af83510d921b5c15f82c5084e0b0418085d5087631f47a48b910b3a23cc4778941116e2e7c44097a517322d243c7932a86c30d5c19e8213042a3894252824f01224e240b783510d92478c18683091bbe008c00f8aa1058e53842e4847909e60d84c20844286c33b6c4234357867a084c10a8e2501220b4219ec6c901220d5c1b08fb7067a1d1c117839f0e12036cac74709a9f601721abc0db01f202449c482d106ae0e041c3825b1bb10d5e04882d10e121b241ab94e108f10d5e55080fb06ad1c26384816f01224e241a882cb249a569c12d8129025a13cc2768d67094a0e048de981f05fe211e63e905516e64efa384d295012323fc423870901220f34ad6985e908f211c04886c90eea1d542609691175631f4167810b2d3e0b247b090a9214e40147d180312e8d211e04891bd079a478a048c2cf09e611e43ba809111fe1b24be6870f1bce1bc41eb864f2e890cfe2d08252812317b436482cf0e1211e4aed84e901220cfc4238023079a560219fc6c9059e1c2423c87730eea23fc43a88a708f60f5c7e3833f079a240426185a111c924061868efd23ee618247fc3cd294d23962e7810891b312cc2d147098d920f3418488d907ae23942f582c90e125aaa472c6c9079a0c2446c83d7068a17ac3ba87731f8e23940b785cf02120f4c47f48d991ca1b241e6830d0046612446c48ff8012094a47ecab7155a0dac55448eba65a3e52472c6c9079a17ac3ba87731a6e0f5c184870d1a6e1a9c31b92a708d20b24c2848d98bd60b3c3418e9711b211da471c1e11f3d236600484c2914f1dd43b9899d068a193cc6148758d0611647e3470988b21c22423c6c923723a5c2f58682858b553430882c50ba920ce8bf978e904f03ac39f42b19cbe33ea01bc0370561204e01b89008fd700dcaca409d806e02723cac03712ad1e1e01b8cf283ab00dc0ea4519806e14623b4c0371aa91c2e01b87868ddb00dc911463b806e18ea368c037279d193601b94f28b5f00dc8db45ab806e1da22c1c0372b4104e601b81388b0300dc43a457f806e253a2bec03728fd14fe01b88328a3b00dc47f4463806e204a108c0370421117e01b87ea88ab00dc4134453806e1e52226c037120910f601b88fc87af1dd43b987b2860b5d54abd42a18a0e0f3a0b7c43d04425d94c1985ed089a05bcbaa83d70542011400194d909e20b448bb80b50cae119c8dc92cd270645948b093e70c2201ac6938304889b5d94150843d000662ca21ec0e3114d10b6a1f986a8857017c15542cd8da222ca150c0d90542549c1eb916085430174042824707ae5bc2097c12d025e03f4253420d8bee3f62092c45f2211047e636843e807f047c01f81251c663934abd85e921c9) (ReplayFast.packedGroup 6 0xcc451b8f15005a066402887a70fde01fa51bc2a706a209841558865854640f4153909505323f748148865146d28e6279847a90cb3f7481e902906620c4c62d8725212213cc83184e9211e5d5c6978864946f162484c4a198546286481e4a1fa12640f42f68d8102de0244828831d03c62d6250cc2a70546424c0ad92f72cea05bc04897bf20a20c740f18b5693ef1d8484b49edaa7e4eb49e649e593ca27b486c8313218527b618b831d2cea42f24f2cf951f2e0c44b3a8fae8ba75a742e98b8293c70c7c18e8faa93c3035c76e946893bf00ac2ec8b8893bb1bdc39a86d90f6e10f4a9249db963a28da4ebc7871cd1238e4718f5c837f038c4eb81ff21223e7c0df8f5d0062074c687847b09da0b248479001081a04f4a4f865f1002012c40d808b02ca066c78a49d79f3e3d7401881ff2126074c84c82c9212e40042ef8af693a717242e18630933b61f4318497b957e18c24abc7c30f7a34524a7cf23033a3c9208fc493023d24be98585648b531e5c2d44919975a2436c4790ac920b3e7c81e90951e2a4264116908e8fc704f4206809b0fc62762480c2472321060e0c196c08c6f00c40168ee48c6318dc01f863091ff5aac1a448e58bce5a5498886308f4f461c09987a7281101c60388db4916f00fca9143978362084443f839691570f7c1ed83dd18e120ee10f88aa8da70b340ff8c93207a4b643549047208a1a5c5c942cd859a412423784691ea640ec7ca84ed20860c2e01881e1207e04f425c42cd8dae11a423790491f2a0b347bc90e7006222dc88081e1296e200448f92d909ce441487e94b3217e055c369924d10760c2c14c95e0859b41242ef846f1f2a3d4c821903b0062078416648b79f2a22dc7b890f721ea4cc497990e2859b1d8416648b79f2a04f445b91011ef2439c465c03103c212e245bcf952086177c35a8761116e3db445988cb13b122de3b085df027a00c40f096b7238e22dc68d90cf0592403a45bc7fb296e40ea453c1032dcd00de11a803690f7217c22648759b4a547a423d0eb007e4ba2413c28f32011ebe22f8b268f3b1adc18d97048f274f44544474dab76100c261474786a2096c14c93748e1342dc38f90b28d4331f4bb140cb848e4e1406581ff02e2397233dc3c72855195601f96992c4238b2317c03f0d5118b6299978e8c472f4c03b8a8a8b330a3c43d45618bbe188c486891719e9138630f845180ba3c7221dd09505223c52215d2c70bca1f2c952418981b2157206ad5bf031203521d1c0e1290d0e7e3e1873e86bb182c21d8fc3004d0d5e02c84a2868f30344138a8e860b00fc260842b166d0b0e2e88b1483eb20948a1403f807e18b418283472af6012427798bb18fa07d4234835683eb00fc182829b0c5e0d1cabd82a5098213e4161862d09de62ec63e95e1000611dc0fa86a30d4212d42958d1305924f241ae81f0858762ec63e84ef0092149c95e917b0f421ea423082c286af4e842284347873e0d5c01f8305053618bc316957b25b2012415284ef09f238241d182c920820d1c57482730b9e602a1d1c4c120822ba451e83a314550d1e024868f05a213848b2834720822ba4bb8930728310d1e1a38ae921fa43cc87c90ff217647aa270d55724ce05cc0a494010e96608c5748a1b21a90e7e01f87d3060a0a6c317862d1fc242a4abd82a52dc213e4820920d2aae429485593fd042a40ac1a38761062a0cc461b4357860a13040014305873e00fcc5d8c7d09c255ec96c8049054a0a6c2e895e106ae1a8c25a8469060a13b426a8e090ac22ba482490473146410a2b0d6e11652410c858872116290c161cf8c7d05360a94af0862f0c5a00fcb1684ff1a2644241828ae905920ff2182c2a509c20e7c7a990431f2a07848a1830529d10d5e01f98bb18fa18b49d0835708a358b4c29845b08a10d5e01f98bb18fa18bc31684c109ae175433d87d306ae2ba4ac5435786ae28e2270c39f0c5a00fcabd92d9054a11bc23698bb0ba25d6c9d0874d18fa114427682cf06822c5a228d62d0a560894bfc439f807e0a247d1957b25b20a9414d8f190ba241047f08051073e13b4852909b09c211bc167845127425fccb3a834915d1138609e8f19005a3d840f08165102a205c68d87f1210a01e41d1c4691d090e7e01f8fa32af64b6415290410ba242a48558321214a38243b08aea86c312d4b3e435d8e0e5e341f2430d812236020fac21d042a089418687ae814f0674b15403f807e55ea021d3290a8d00fe01f91990f9612d4bad93a1284e19fc1ae862f0c5a07d4021846d014e5fe468282a5053637ec07182cb059e2ba4c2893231436435a0fac03f096a07d201fc35d054e0d841cf846f08d200fc27384f5053613cc1d18fa5210e3d8c7f1909d216241e4016879c87473bdc7758f371e823ce477f85991e690e7e1ae84f5054e0e7c27984e71e360a6c152846d1f4a421c7f1909d2162410c205813d064251b405282cb200d0e7e153835d298618bc26082a509ce0a6c821839f0fa24f442d4867b153a29e21cfd3a12986410c1cf854709823b6c2978a79042a514a1cfc4c11dfa28ba1b0d0af06bb18bc1ae846f06c20a9414d839f0fa24f442d4867b042a411c7f98ae8873f0e7c1ae84e70dae3824071846d08de5d6c2b0887286c30e7c3b0835d09ce11b4237975b0ac20e8c36b8e090c2633bc1b080e310e5)) (q (ReplayFast.packedGroup 6 0x8d474d81d7158a04dc38540378dae00047cf8337212200dc024924d05323c5414f9011052e42542cc8fdc853f0cdc84880011f3e1b5c01b82991e2a066c81e832115bd0a660008e332f064bda01bc0011f3e0cdc8489063006e38cc84a871d0f3a28648144037a0c6178c0008f9f066e424436b8e071e2a00dc0cd96310b16425444a889f2052468c3fc82991fba353cc92903d202201047ae829f2d660b2480089d7212d0a7e19b909100023e7c0cd8f732e32077c05d908f20a2478c7328389200258bc84b4299866e424478a96311136236c48f889f10ee17a40008f9f0336162c81485e30536641c923812d002a0a7c75b903d116e0cbc3908321145a2b9c1bd85b10a865eec7b94001800217bc9168289089610ec7ee90970532426419b909109de423c84986b50ebe24c449987db0fbe34048398e3f147a4252225c29921320cdc84887210e3a40f49a99094887700042f782992132425c19b909129b240f43908c5b063e15448284001853242640008f15066e42448319631006e227c84a87f926a640f46a7851a8533000478a9097066e42449648289053242549a9937b207a3f740d0805109f2175c83142998532112a20bc02b0bb2450214cc001082e00da000c337212238cc84a989f207a10ec964828905323f742c49063299a24248c387e5000209b4197833122d240a23f2c3372122627c81e843b25920a647ee8e33212a162483194cd1222227491a90968b1313e421dd89f207a38cc84a9097066e424484c871d08760c7c8288a790aa30b2480084ef211e2894849443b866e42447199095292e426219bc58908763e7c2a88289066e3c548318037212a0a6c1528fdd207a0664a3345518aa23e7c21dc4eb0875154619b815b0b1200dc84a85e921ca5d9c2a8458989ce10ee19b8589213213cc2f68037212a10ec87283371e2a162484c84f71f3e10ec81e819909e600dc84a90630f4f0a2414d8a9e88770cdc2c4909909e600dc84a82a50875162636b83370b1200dc84a8a4d1f3e21f423d4589a11e1ad419b8f1509ea01247cf9093005a04f42c49011207a0c840cc8169103a24e44af90968b130cdc78a84f51f3e00b484986d7211e425448285db0aa2235454d4551a1263e7c4718a708a373b5c7ee444b89f2418a21dc5ed320e28e2214c03721290cdec4f903d066e3e7c7199095085240a421d90990b121e7c7ee443ba07a0cdc7cf84290bda00ec12f857b0f4d10a619b8a191f3d0cde719909509ee426427a989f14f106e644f87f91a9d00de78a90630c264b7444a91a303723e7c02280372052052c19b903d087628547ee842921324b242f686c922d256b49c68e2f31d609dc2168389197e4004049863d056910a696e88970fbe226c48f8a84866f011483192dd0c264e447ee80cf0fda0144142832f2cce4fec085855100064db201bc1b91f3e418c78a8337207a112c01b8429213100de12c8f9f20c64b7444d891f113e201444a85dd005e101c70386b70632414484b851b21221c74762875f059e0b247ae90011cd24a142108645006e539228dc895118a13ac847948f0a0e151c9e88387052e0a147ee444b805e10a484c86b715021f92214d03d008a4b7444b87df113e1fe444a88c50fb6177401786d709ee4b2469184f121220a247ee908f26c60a14a9b8051104e523c6d7868f00fe54ac28d433783723e7c8318f1525ba225446285dd0c2600bc21d8a151fba0cdc539909909ee13c4848908f1532523c51b9072866f418c96e8a1504b222548d1802f080e381c188905105920b3c84b90011eba29a4734928508424aa405d8111021a434c17981b10fb22174027821083733c54831815b037240a44fb813b207a0c4c73d41b982b6418c78a92dd113e1fe440f85dd0c2600bc0dc903d0876066403f800d22a621bc18e9051059e294a0dcd06325ba226448b889f0ff2177430981b914aa424419b90731f923f74067935a866f4b7444a87db153a32ec84741b982b64b7444a88c50fb6184c0179099037241cc9588053292624a454e908f23761ad419b82571396400416496b2866f04f423e88c508520cdc049844b233e420254ec61323ea391c1978fdd019e0be24fbcf9f20c63c5496e8899122e27dc556819b153a4242556c9f71f3e40a409d825920c63c5496e8899122e22542ee8407083e21bc18b9051059e3d74471909705924004942842105ea355c34a8da3173a2a8e2fa857e953f519c7ee41b9a5ba227c3fc8895118a461c1a8802f0c26101c1778fc9153e3f74067908f04aa1fb4028850d027a46ec72296670fb201fc075823b037127de8498f9f20c640a435b831b13ee03c254fd1f51f920cbca208fdc953b418c2ee909914ab2a7482882cf14aa29c254ed09314720b2c84b966d20012a6e1679050950b1c7c8d38a8193ee424a53cc05d0f3e3f742fc903d05121c7c69490629433286402e47a78f4e3f72539c71f12151fb63f692dc94e328e484c815b212629c482881ff0efa1fca538d09321323d74018847b249a0a944fb82c9212a425c2ec96b7200129560ad8a5391c6424a526d08f1c664264526813d1c663c548318035080e17a41528e4d320e41cc7ae91c300a6225444f8db5103e4004a6482c920a12936831908f027a3c54469903c948f17a451ec6030c6128de28393ba8f4f40a4189813b0512) (q (ReplayFast.packedGroup 6 0x20d625691d4906300bc93840ab802e02aa413c7c712ad14560118514903f08f451447ad8f8e1eb2225c4c1089502ce2a280b2823b194c2ea4019803204723f2d3ef0a091de620487788907163424147698d2a1da23eec24d2c9d0b8e1718fd088e71294544845708e6108c238447388ae0814b2098db084a038423947a789aa24ba3cac215044a3eda030c06127cd188eb2b86ef30a915a6957841a867312cc00042f397b60ce407a808f0f2a15a417983d317ba0ecc37085451add15a61fc91f886730d441e983d11b5e15a2179c63908a218e419c80cf07060cec17982c918c10ce655e8bdb0c461e9c11d83388f4f03d452c462381ea573402e879506a22f5cb1d86e107a62f7219cc0f517b22f6c3df805d0f2a0d441e983d117ba57942a286e129e2188a179c63900ba1e5416782c9249a42cc8178f65201241ac83d82590056026421085e105e60ce23cac0f5310a1e543ced7af177d1e5631c8f1c8eff1bdc21e470b81ea56ea369c6852e2d0bb68d28f608157008c05582ec8d93253c6158199129d18d65d783771569172655b8369170d162e261858a8b7f0f54834458b9512000210dd84f2aee5d3c10d83008b1306842c3c0530bad15a6b8489a68ac312dcac1451b88b2128a0dfc1bf098513ee6748449197112e61e283d3309d112e340867f2c35076e4ee8836813b0c6c04e40f18d6e00cc203831b128604ec07891c311f21e742c5889503b61edc0c781330f2a518a219cbb9108d0ffe3de97ef1c210e5639d82f1076e0e52100c0f5093107d6329924a82630bc432640f5849a036c34f83ff097e10a4100958f23e603e407b843301ea10043cb957f070604c406782830676645a098c0db0d3e0ffc214958f23e6080407b8433097e03d41268dbb06a204c4b8481fb134d03d6214958f23e6080407b843301f20ffc2528dbb09820f141e8844b03ea539c07a81548897172431a8283097107d61e883f9078a10a410080f923e656fc1ff84a51b7649340fa83831afe112c92584b9050620c42e09623245a141225cc0cf02a9112e2e585c505065ca2219cdbb098219acb3a94e924961b1432983f92d0910a6698805c87ff482c151812c8467058c0bd86fd05e25014119433789823392180caf9193e5b5464e429d894a036c097421b8b1a20acac441f58982606410d92c717564e22046d819258d00f601e8bd722d62f7201ec0771cd900debc1803709ea3e5c27384f325b207d401e868f0d520b34046945d053a1c7c1909137224e47ac898429d806244d489481e1027a12e42349116811b4b6401b84f309ea07d401e86a903fe3e5c3be84e7011a44d48948f83027a00c40f08bb3097211a488a408d806e13d496c803d0d520b342c38f96807b07d401e803709ce13d4279830125b2112c234808c83eb00dc279803d06024b6423786a9011b0cdc82c903520ba1c7ca14403d81b600f425f81f5060200dc01e84e72e7a1e5c9ca8565011907d623b84bf007b00dc27384f509e60c04253803d08d2112a01ecf9722463dec3ee912121a2446488e87610bbe0c846924037a5b200dc27c912f09de00f402e82890f3e1df418092d920b241741a0905b20ae414cb7a8a270ac216fcbae8469209d00f601e803700be13bc00e92bd127e415400f925b053a31f490387990e8e40d201bc03708de07fc1ff8ca103ea41521ffc03706020ffc42098a087ff00dc53582cc86f70dec82a40379f2e4b641ff911b21a200dc0ce8b1487ff1e7c18092d9007a1aa4bae842b27a232842d191c50f3237ec5989034806f00dc88d4301860210a401e8469096e0a640454301885211f43d4879b09221234885842308de1a0c25986b109b646ac96c879f2f060c041ff887322663dfc88691111fde17642fb86432a3a09549b243ffa2ca07fc1ff834d09ea5bf4574904086031ac488591371f02444c898910f1fe2190ca8e82550bfa015c456918b114620d421985df0a0e44e427984f913ca44b40ff8fbd060110a6214846d007a503406d808a88535e0c2f7803d085211dc22d879f08b2602c27c86d325b21aa4bae8af2885300f496c85ef0d525e0c3cf851b09ea11dc0ff86d308b6116422b980b08524f44bae8b30885313d47cb84e70efa00f496c85ef0d521e7c12f92d905125d7427d9131226a3fbc89283210e3e10a228dd2d90d52146a2a8c2172f65146ebc192d9225e5d74675444bb1c61dfa21dcca11d6510ae2538a8888531ad42fc890e86f740d4392905886af5aacc76429f838251a2104c2090c7106e60dc96308533017c1ab41d78986116c25141bf9a0a29f209bc205238100de8688725223d000609b924d066e424401b8f1500023e7c0cd9093037e2abc0f18a9b11c500de09b8037213217ac0008f9f2b4e287c432413783ae38cc09b41d7826e00047cf9063006a0cdc01b9099212242542ee85ed2b4e40f44f6857b1fb904de2148337212200047cf8f150336418c3d38037213204dc81486c903ae179487241d7854a10ac31c4137a0c60cdc09b8f5d0c2642440008f9f1e2a066c703813b212e178474f886f062e1e1c82882c9200104de78a80011f3e0cdc8488041059e4044828903d063a04dc814813b1d36178484b41378082404481e80011f3e00dc84c82cf20a20c7405c85e5066e42440cd86c905965d9c84b8289053615a42f094a31a6a) (ReplayFast.packedGroup 6 0xfc4ce84f308f211ec26190fb091e1794b1b81d7108e096cc2e40438946211c30084e9041200fc87d899d0bca58dc25280431511128e51c84e9041200fc87d899d0bca58dc4e984f308e2130c2518a3d844a640c2a34a39908e082401f90fb09ee1814279800108d63d9c7ab92ed1e963d64b7c9234945b19bc909930c945348dcc3b420984121794279863921ca17fc1d04a27896e119a4ced8b501b6130487d8e330bca4e6c42396370bfe267425b95bf0c0a0b4427984e908f2096cb518c412b0518d631a83b1194e0ddc57e4a2582c63e52494c23b125128863388a1f8f7e1a72465c93b1d11208609e88ca8f5f181436cc5e90c61192606d84c28c3b397c5bd46198bbe5ada217c5d92789079e08681e686f306c41ee837900ee1edc11a86fb02fa14dc98a914f23ca2e9c3d788210c32187436c80e901da21e42be842f0c924d3250cc82311a22504339c0fd262a014c3394979848625e24c6c6fd06ca5e92494c0eb131920de3c0878b0d3919ce3de83db2f32582466086fb0bb6540c2fb86d912121f7c3ed8837082a24a4339844c8aaf237c2ab854b2691040608286bf0202343250ac051081d283650d803693f7300c23a8c0c93231f6c45089912a3e30647894991a0e2536c7fe429fb19a5b8a06cc0d9010a021ca8c8121053e24045438e1693130f048d0493b8bce28f2424c9ad037907be1b481ef0b1e570a3d5c4ab24091e9613081848f0b2f4452c84ab17b102be05780b509451a8e4128aae8d030804126830d1d9d192ec268ce68c5f0a3c03f4555a86a00022a6d59327ce0b9c8c684c30f365a1a291d1f523c65784c36451598ca340227dc3512675126e236846f093512a6250846b0945112e2258dfe86c31f0c1b5939c84ff084443f40fd847a4d1462740cbae2a3c72041cce90a72020c54a864b01062a546748cb91ce633a42608ced19720ddc29c84fb0f4a336c054887309aa032a041cce90a7203f465c83770f1a33b423a808301522e5a07ecce90a7209fc67680fd0a9909fe674853904fe0d84ac4837d0a990d8625284a9127619fc668427f99d214e42aa8bdc81fb33a4256819117ba0df4ac4408389822a5467485390f8212942548cd10cfe03f46718de111f62244041827e81fb33a42608a950952334433f84a522e2087c11280fd04ff24ec65c40fd99d246c49ae8cda81bf33a42a395fb0356286c0658a950f0a12a466884570f5645c2065c4c1132209fa054ccb919d2020c44388791116212429c83771ce6129411f87c10d02151c62e89c1190a1c3c35182ef01960eb405484c1152a12a46688a0d01be262467191ff193e1454687836081530eb42a384a504fe1e14123822b01fa02a49ec852324e64c62065c5470e1e062c674862f19da09fc2568a952c7a2c6c065462f99d232e422484a509822a542548cd101be2624af082610c5e2f7401e8292931318bc1c346a39972020c4458539047e1f0462e89c1190a1c3c0c5834b2d260d3a340cce90a7232e41bb80831116208c73984a50f821a8c0ad97b500da08ac3408a948d4733a429c8cb906ee41041c383812ebe0eb46a98ce9197214e473984a5152a1e148d884a919b633448de867f141a1364687967c8d03069c2568bdd0c5e33b2325c0f50a9b41041b88c5c856b4acc2a6864b0569112e183844b22cd0e8601f83870d020e842f4803f300e34dc49d43a1a20e18044e99011002e00fcbb390df0bd21a8c168897b058e0e841c3840113120e0a340c03f0d0227ec35185e92f3628524fdc9fb007e0e1a50ad82f070d1bb63b9897a8bf706c439d86ec807355f401c4067986e019c6184333afa2589216bc03b0f3e0174151983d08065fb4199820107f60ff404591c5042608543cc879700be622cb7e90ab0a8e579c8fa83a705ad15fe22c858a8667017415182cf05920f14bf6983d04ba0a8c201879f007641247f482d7049a04bc00081210f223eac19986892bc228ac8f1854708d21402199d16706650b5e7f490490806022c8e2957d04460b5c7d58307066740cc1988313186e4f244a7806796a6019c61442d79b8e1a2216ac6450bc2101c0188255083a39a42109547112a227c44c81e12346201448b92a929ca199416b82d522b215fc19985fb1442322a305c69719d5148630592930de2211c29084b72b0a1104bd680150556097a290d2930c16630c3d4852101fa60ea290c7992d2227b430595852f5a273a25dd29309e612ec50a92e289771e843cc85211c1e52ec6b584bb0a8d28564f69293270613cc27b84c117561bc43aa93370a8e141c1e7812318de18f4823903725da544a4fccceb06ee32d24fbc6712df527b63cc870b14d5279626095de930b44247028fc309ae4a824b6c721299d257e9f2943088270ddc0bd80c908262f9ca2289f91c01255e8f19788929f56bc62d437586ea187c4b683f50f1e5fa219acda107ad07ee12481c5066a24140fd494397ae62f40598bd491bf4d6446f9308927f25449d982dc8bff211c5dc86010bfe0f5a497cae5155215c4575490f8a8a51ca482c0d9000523e647c85e10bb2431247cd06d0bba4322471c3231f2522de58f985a915b34648b3478599722a54674878519d9059e49c881d02cd21de3b097b085c72eac046406580ca0b8a437c365192921961e089848323187c0c843618cfe0d82097c4a5025d)))) (q (q (ReplayFast.packedGroup 6 0xb3cbf684f325b253a48bd86810d52000463e80e12081048ec1e84992fe60fec1fe97d1042e1e6c25080ab0001048627993d10b46169475f93350f2e084cb3a86ed165e0e9a06cd23731b102c62d185510b49021e56183bd1575019e0d1806702460174058866b097e31f425b818b27920b440438121024e0364c1e83c505ae1abcaf7816db1060c8418a8f9281b3068c29880671c66048c02e80b10cd612fc4f281210f3e463425b89b92cbe31f40c593c905a20eb409384a50216330c576816d1ea63fdc04c93b7206e0b3423480d90f21062e77e805d010a48ac8e4818b13460b120d1c4bf03462db403681c103a232cc5888b911b32315a0e8c4bf0346070455981d114d62dec5b6805d096e1294036859d11f622441f3933f2c1a05d47c48a672d5244eca8d43e796022b7cb298aae838312fc0e881a314d62dec5b6805d096e02140438123024e12940b781c127fe46447c4947d2276056c0ba9577080a5ab20d1c1d1097e02c4252806d03d24994c1e83e717d22b346068c1303462d1a1f3c4b703a202c493284bf03d260f4252812707f60f1416a83e72efe1c2c3da80671c660f844dc85472276613cac49577300a08e4477970325b60b5c388876887cf13045898c5906e2322216ad4a919cd074602e80670cd502c6033805d0cd6019c71980b113720b243be834119dd053e97a91428163053c3cf8469096e019c02e8085010e048c090812709ce02c4a5e8cbd2306240486081d100ce048c8588f69211a428c16b98f103c2460455883691701074619082c90efa06361a0882516c902c6a4c80b0829f049c090812300ba021c042814e82a32ba45bd414f896e11e40a795830e92156c620825d1951019e3cf8066829f12dc23c80b52b06009c0a893a480cf053c033805d010a021c091924b0d8e1b149d281d1097e048402e8087059202140a7924b0d8e1b142f686c3054659d4a7498ab1772019c0918127031a110427b890107ce56ec3da85ed00ba0a8c0a7967529d262ac03386d7024601b423082d5215d1186091814f00ba021492586c7010e1b149d2890110e50b568218fa51ec641a47f182d5200d1106293852b155602da0c6c547031a493a1f3c3d914ce2cba113d037208a632c81c414fb13e049c090812300ba021c04286ef0de2053c13a84b71b761e7c11382c908822ba41f398ab11fe118467c4441896e017404286ef0de2048413a81270246021c0a7879f044e0b240b78791059a0d267ca82e19ea6410c0f096f2844f36ec090812702de1e4409182d12706511c1a4847915d20b320a7c30d1f6e053c15f82d080cf17acad384410bd613b4279806729d245ea033c05d09f20b3403382e1044e2ba2033c5eb177201740438123010a049c27c91910e4e13b42348cbd059a12dc2798ca10dae13043798c7d0ca61f5c1e2806d0f3e0b2451590a516521b54373886f00cd1c9e02e808708d202140918121093200dc50d82d1057e299c9d396a70e95110602e84b7010a2ee422046ed87b2283231ac47310e516a62e88aae811b16a402181d7208202340b78bab2fda18d42e4cf4916ae23f41b885c88c6b17944e9808d03ae5fb45d586310c0a43ec2d48043208211bc27e82cb191e341a2d4c6350bca18c4302804303ae410404697ed0b522ba231ac4f92e6516a62d48d8102de555a2d4c6892802160c0b7925a866362bc83b90a91fc23c64815906700ae17f42f0802f066225621f4cb7f172a0fa45b445839b0253a46834565808617944e984ed22f5128e5cd922487d31bf414342e38de6286c36283a6850f1ca46a58c4e841308ec9cc41d783ae0e84c2141d785c6179401f838707f21bb421940e1945e2bcc2568287129d019e1b8806681572a5c1f48a4b13b6058c1b88f94808713a42798209007e43ec2f2884713a66064b1b86050086075ca1280e108f611c4055846704ea087e10f82170b521592070c4a30bca010c2cf897b041200fc87d81d7284a211c3029637303213a42798add04ea34d410f822505724b1c27b94a72912056407089d089471794104803f03ae211c3009637054a4f0a0ebc209007e02340eb8c5b0086211c104803f09ee2eac9be84a30c0a274c2f282a512d2341caff41d780861514104803f09e6075c252847b08e202b402189d30b06119c50f8bab1315160e104803f0086606487d85e50dea1f3404641d78086160c19c81d68b07010c104803f0abe02320ebc4a3133a14c436b861303ae28cc65692992dbd075e2c186350946082401f899d0a621b5c3098a3315d21cb4b6f8945196a249c0eb4635908e1814104803f303218d4a2b82e3043a4a2496346358086082401f98190bca0c349be92c68b07128c423860513a6082401f899d0a62179436b86130b0628cc31a81d7124a2504396835112d262aa31accb50f865b7c31a83770df62c8a31ac727129222441fa863507e5160e2518043108e18042f28209007e58dc4ce85310dae184c51c85830f021e2439987270f6625143e68927106e33122c1c8ab149a1efc33781d70b0624b437e86fb112231cc63b981116d529366438cb50f8629342c196df0cee0d7c5fb4a4d848208dc5284a39841200fc2518a1f17560e049d44a1f841200fc04644a38086082401f89a50119075e3378a1e8087082401f899d008611f42c540438412010c05c82a70412) (q (ReplayFast.packedGroup 6 0x2de2a49753051a15b45a0407d851e01f2053c64316fa541200cc01901ea0e1c033846f003202dc07b80a7084603d40fb86d709f2563cadf818901f20a5c11782c11fd508be1d6898705c503e6033846908de006407a84bf2b1e55642b180f7237a0d442528231045e03e2118c23116422c1459686fb1c6108c69b48b0311022c1a117cfa302c6483a07cd20f17222e349878b9481ef03d41c040b78032029c07a84bf1f71029e07a806709da43ba00cc46f096e12fc03384c1014e410400c824d0e9a04a43cc8c7d01ee03e47e195308033029c82084b7097e006477e95c4803302dc25f8019162107ce8ce83f0803312fc21184250462029c820846900ce31f400c8d672b3a496c2e840b78462029c820807908de11a425f8067094a042c12782c50a7210942118c7d05ae320c00c80b719de359cb2286ad2286091c9ff88ad045e4f243798263193a0d4c0f984fe858b093c11882c505af1d543e480a7208201e42378469097e129463e89e5084a108c00c8221279205cc8a183bb2ca63e54635888d0ada07844938f6d1e9e21848cb85d914390b161278231014e410423484bf00ce12942128423058a00646b38b170d5a56748a142c5814e12fc5bd424f814e410425f8cc28463029c82084bf198608c415680a7096e09143e4824f058a2c2c4918acc858b12fc033846f2b7e029c25b842508460af415d8b7b22122614bd6852c849f029c03c846f097e019c085824f084a108c15e82b90576098c7028b7a84c7410427784ed295a41247ca8ee903361b244b08f2e849f029c82082310a721f2412282ad07ea221c4469219124e304425b8067094a13049b78ccd18f65dfc34e82db0c26098413182ab17a108c615680a7096e12fc12784bf066e32cc033846f01f604a4118958f097e567415680a708d22e4415c8bff193228041d8941d19b9093e2608b11196630346728ccb283600820e0cc932285029e0538ae90382019c12781890556098405384bf094a08040f483c50435093e033804908de56fc23484b7097e13040c4893b0346048cb5186012dfa13ec3a681e90f2e54e40eac873214907061aa80a7896e3d14237846900ce1304535824d0e9a07a4ac795bf02521e643cb80f701f20d2c2b39555009259d421684fe80f301e453581c1014e01e41a8846f096e019c260824d0e9a47ccadf81290f3203e40ea852d1dfa0d441b182ab06a9075623780672b1e11a425b807906a213043a687970ace07a40e081d1097e31f4439914883a3019c0c441c1814e01e403384f50183139c279927e814f01e41a8846f096e12fc03384c1014e09343a6958f2b7e030413387991945029e05380c1897e151c6de40a780f20d440d193e080f34934237846900ce07044e484f90512042c79990e71ef244047ca809b0056078406088010ffa206c3f884f32082029cc0980788383019c0fb90468347179c044418d9d624e92091c5e70c6103868c7882d10d1037e389871b0e3e16ba058c0990e064aa2055c045287d02a618d81d4810b0ddc0418ce90a62112423a80a901be21ca02cd2d90d52048c04282d1010a048c01b80ab25b2016427a975f01c21df450d954b017202c44f1800121820d0448c81e3271e1c245d940b18bde016496c84e702460384ad380b108da3a5481f904720863fdc81d98f9326102c609182d0810b02ac96c80590f3e033c2f784e72b4e01241678477010a151402e8eaf016257b49ca92df049e5a9407b821f0f32370c23387470c7a00048239045267240e2058c2cf01563acc0258a6b00b217bc27a84e70246569c7ca903f081a04f47a980310162197c7fb40b19f2a07848214085810a02ac02c879f0bde13d407095a700923abc2a383332afa57843cc87a915d215541f29882810b17bc02c8049059e11dc055879f09ea139c09195a725b2042c1f196470a8e021428395e115d23e54000842b08b21a1c24b85d52cfa1ac409a903f09a223344028f5300620314a7281e1202502ae02c879f0bde13d427395a700924f4405580db2c8e4e5424c98790d3e151c0ac83c52bc257ba055c5ef2b4e01649e8804901560b3c23b8059238a01242f793d109ce151cbe8857f0ce902ae1fe8eaf0f320cca02cc5ef2b4e016482080010156328406d84a7178629aa055c5ef2b4e016482092d901c2048c05880ab215502c6001803905a102ae85385531f45016600080ab0bde569c96c91d100b2012475797d1031a03840d18c7d137202c4a1441a38bde4d1cb22942c815701743cf818d01564b642f795a701c2021421d8c7d2bc22ba400089b9208e182c822418da5b21aa2055d2d90d52068c9e885ef2b4e03840248eaf18fa5fb4c1e96fd0a523a4438396db27921e643d484ef10e656ecc6280ab0319068e9e8804900be5f447578c7d0d3e036c63684d930f10636b9690ec824f42d41908fa682474b642f795a701c2048c02e86a9059200044dc8c5b31c607c4aab877d06823afc4f08b7882470b2416580e10bde569c27a81ff0efa0486c71818c81c3038409084ed09e6048c2f795a700923abc093818b94d62dea093c5290a561484be8412381c215ec09084ed09e617bcad380490b061bcc3618eaf0a562dea070c5ef2b4e5fb427c84ed0242048cb3a82cf0092038434097d081c317bcad3857b0d1217bcad3804909f213b40908123078a) (ReplayFast.packedGroup 6 0x1b341a28e2f19523a0204ec067002e1e843cc815503ee09bc12e87a9011a03d404e83ad143613741d282cb2b1d027600b815500ce07dc0c381211f2a070416790dd21b63c9c04e90b88383005c3d0808d01ea019cac78b2f2069048600b825b04ba055403387a10f3207dc1378187011a03d4aab817302922cbc0e38120830f03d425f806703ee062c57440fb81b6005c36587a900ce061c07d802526420ba4c1482bd0c1a17542f6825d014f03d40468a1b07b2019c87780a6830f005c07a84bf00ce05540c390ef0382397c0f4851f0502273a0f4c1c1097e03d40aa806721de18720e0c15500ce03d487781872b1e005c36587a10f3212fc155826f04ba17540e0818b8e1e062a0e0c261011a12fc25291f51ac6608c123821a830f005c30086d882ab023400b87a90f3238e2094c5cb0c0a55ca092c3d914363e5a06ad67904c903360b18fa2802f036c00c847901b6019c2ae80db011a03d400c801704ba049416883d90712055403380db019a005c2e080d504ba17a409282d101ea02341ec837f096e04a400e818706760a0c97d81ca830f023407a84bf094a061a094c0f5011a0b441ec84bf094a119caf185b7030d049600b80d504ba17142e0806701b656fc07a8019097e1584877861d09aa140ca32852f067a088ca70981b1d26122c22240d58bda005e06a81c1002d048650d9034814f397c81a4017802e158405a80d50b96033403380db2b1e56fc04680f5014e32a409482c7263a0492053c06701ea035400b80b50ac243bc2e580cd00ce036cac7808d01ea048498e80a715420b1c092c751165e073a053c01901ea0d6c04680670216181430492b526420f6450d922d1926029a090c0cd00ce036cadf808d2aa60d34aab827d058e0e64090401781aa172c03380db2b7e023407a801905a20f641c4801728ca578c98e8125025205540ab806701b656fc07a94852ff907062e5808d0de5061e0678ba482ab397c91d412983ee639a00bc0d501b60334513801704be049403381f701ea023416883d9097e56fc26087d704de575c574838a824b023495d80d5819a036c033958f011a03d42ea80d50d8e62442b0925505a1035606680db0baa019cac7808d01ea00648c4856105a20f643a789372aae140a066c0db003211e404684bf098203d43eb864e811b03d40468387019a036c9c180f5011a0e04386806702aa075c1c398c30c7a1c3c00c80d502de0a243aa84bf02160eb4164824f024a088c92d813518fa110c1334125a5da544c7fd906b1f3241a491997412255035604680f5070212fc06a870f0a8d035604680f501a9033614b80cc81ab5a4c066c08d01ea0e040aa82c100ce04a41a7408d819a023407a8e5f097e088455981550dae129426086f1270618745d584bb2082330c4f29709024a0354b5a904481ab256c3e483751a850336066808d01ea397c1108155066a368481a93212d5103360aa80cd07ae0554378808d01ea397c25f82211566055436b84a5098248b425b80db01aa18746499041322a13a4b7783e881ab023407a8e5f044212fc06d81c0819b055437884c1011a18cc0aa86ef0d06023407a8e5f003212fc03384c10c3a192428384790c0e0f3a046c18702aa12fc26080cd21f60234b7e80d518f903360c3806702aa03d400c84bf055617b412d818b019a606cbd68491086a37dc23c98c305961962066c0d52892033206ac06701a90336033852d019a1cc20c3c0db096e061c3cc80670f4209bc0aa86c3003217b42ea847908ba560c4f68348830f08840aa84bf09ee13c4111804502e6051c25b89ed18da2dea0aac06702aa03d472f8351030e04a40b780190efa07a49498503079a36220c3c15501ea2ba20aac4b702a9060ec318c4682ab05543aa80f50032019c25284c10216061c06d97650efa0eb4877863903062bc49b485312ed9061e3be83cd00ce07dc25f84c10c922dec89d95ef00ce07dc110801903d239aa0aac755097e05bc0aa80db0efa061c0f48d5f1f2907a603380db2b7e4a4c00c8479096e12fc111804502e63ed4a7c981b24fa0aaa0c3c4bf0032019c260810b0c725ad40c1d13d1e623ddc882802b27020b2480a415580ce03d48774129830e060a07cc76b077a637a066c0cd2b7d03d610083c501ea60f40f4824d00ce036cadf958f1a7208bc07c84bf094a04a4bd682ab02a904a60858067003203e411780db049e0f1407a983d2b761e640f4824d025256fc25f84a52dfa0554164825b1ace04d4a7c82679e32099c147905f14d241ea147c02b0812014c922968084cf3d5cadb8f5884c73bf4a60424fa0da3c7c8598a691ecd08c618b8678845f03e40678289049a019c07a82010e161e6416795bf2b1e47cc3ee834b228e17042e583c51de2097a07cc4c10c7217a42608201303218c43018605059e12fc385879900ce56fcb7e824d02523a0c10080f5078a096c1848d6729f2410400c8067066103deae58c7e814f43647938f6b219601e69da80c4803311bc00c8469297a006423784b7097e019c26084f301ee01e43a680f92b7e1e64b1297ad24c6493203cc46f01ee0064273807908d2042c0538ae9003211bc03395bf01ee12dc25f8efd2ff5029e7ca903f1ea640ec8218031014d03e623780672b1e006427385ef096e12fc126938704ce274c51e40f7a49a006403384f303ed))) (q (ReplayFast.packedGroup 6 0x12940909205051d04865028a0319d6005c65a855f19da2c4c535810b19ae151475f84a5047a313c445886b111e092cb4483db0242066c0ca84b3199a03b439f8211017206b40fe8c59075a59aa090cb13140a280c6758017196a157c6768a6b0216335c2a28ebf09662c4c5028a0319d6005c65a855f19da29ac0858cd70a8a3afc25282030f3208f4627888f117a092cb4483db199a2684076873f0172072c6e9817502f6243c64084272f5a5d34346883b181d042e11e8c4f11162504468882311224c5403b8672802f07a4001c121021633b40018aff002d042e0f7898b021507be08580b319ae0eb40f78ced134a0024589817d196a33ac53596890a6e330440f8dd30dae222c0ad964b0a0507be1d68017802e0484001810b016607bc66b40038006042a090c017021636dc66680ed0166335c2af824b19da2c4c675823b0f6e14dc09083ad03de4f441e384a518b2326c37087e106e20f74a788ba7128e072c5d141ef99d61edc589823b1406281465a8a6b2ee64844445889100ee2862090c0e327bd042e00b810b0b160484676801719ca0a745018a050a2e4c0c5c9899f193504860909893196904ae1de8c588243005c672829d19d639cc58940179522005c0908cb5025633b4a2581ee8243062400181208313036c0c4412b95222c4c01280db002e08ac09541ef804a36ec65a81ef187231641dd8b9283df36ec65a802519ca30e462c8b93162608fc3e483f3111e20bc44588230e8a009406d801703de164405c87a719ad0a7608584728007000c5c9428f89663332095c23d0f7a1d541f58aff07e6223c417888b10462e4c095828f19ca07bc62c428f972604ac50b83eb0eaa2eb411e87bd15fe0fcc44388791116250443888d1104622445018a050166335c67589f9242219cc4d6944f0a6e01dc262841328ca54b4a1c8c9a8257129411e87bd0eaa0fac57f83f3111e22145c980b90256337c984821f888e11da095c28f017208f43de875507d62bfc1f9829d199a04ac548811319d61d541f58aff242202cc66b412b8a92163425288872432223c45e888b11a2042c06d812b2e3612c4072821f181e33ac46084c50cee4dbc72787db1142513ca5c91ef09110a3e11e87bd0eaa0fac57f83f3111e23dc5c9828f19c90a7614e823d0f7a1d541f58aff07e6223c4178b93175a36dc672857103da4c0c64d429d88fa08f43de875507d62bfc1f9888f110a2e4c14e8ce5095e36dc4608cdf11424c24a8e8556853b08f43de875507d62bfc1f9888f11ee2e4c147c99b19d5072e0ad818f03950a0e3b0906885033f9c7f487611fc5099e85990b50ec242b2097c691025d09962828503127a21cc2c5906908fa0f520edc6b90d7a10f2097c65b03b5036e06d80251c6610a4133805d051209942148025025e29aa132d037208a3d4c019879f1fa609948234267802e0162132c6973059093681b90451fa6411c34b914c825f0934201812e84bf29242568b9284a3026c09e93b12a19093e0d085d680b7406c8f0404b859a0162018c4c1011e00fca3597610d52093c01d879f01160c14aad803104ba0b3c165846b2fe60944c288b7b09ae579a018c4c1011e00fca3591c50076093c3cf83052d9e37ec04586a9051255f4347825f28a65b843e988c324b6084c02580310599012e976804b0a8e579c23c95fb2371012e83b906728f6429a018c4c1011e00fca3591c500765b3c045805b00961e7caad86a9094a0ccc23485ef23fa1cc47d18f61210a3f846ee90a51d5600c412a86d51652078437386b117421f8c240425f94d61304047803f28d6471401d824f0f3e0c14b67808b00b62dec82095e7066657ec275921d06910946260808f007e51ac8e28746849f12f49cb424780824042117c5eb0619080614b8dec81e7066c19087210b6224e440e87f701e507e611f8243146907de9f182152679000e00181e983d2269467641e999be1f540f491f9172507a66758c5903d62c4a001c9a519da33ac12887d50b4e14c40018b13080631644d4837d1901000e4068a911b6e333407687d504a2269467682350802100c1d683c519360f7439d8003055a02cc1cb8cd702fa2c4a0e8c403196d072e05c810d03f206b410841c78cda241a0e0d3e70b15062e01f961c830f12d4667417991be33820aac03f304905262a28cda825b05dc0bc87e68243093414e802481f72af45928b390fa6490c9b883a104265d840908bdd01f62624aab83a682431f4c1d086230d4d03eebe384a5232a486a07ac0f52fe6514c16489ae81eb4ae4c0383a1220e17a416490c681af0174053d24d01a50276b0c91e30a8a46f2046c2c91f2d000e6758bd90c72033c5488a0300060f4462c8b9310da320458983792daa07ac66b8ce52dae337a001d24305a2130c54480410006348c6f68ca518b1019e0d88210804b005c000401981b604b400bc0170f32006401287a104ba25ea012d8b50033005c3d487a1011a03d401281d100ce055405380192642072c0228173245a05240a38b670b862cbcb424067802e1ea43cc808d1c720744aab8019804a03ec07a8019097e129426083870a0214c41584025802e1e843cc80f5097e019c0aa81f724c609bc04e824701ae0094ac7818b1ac502760908067002e05540fb8019030e027481b412180ce005c3d0879902aa07dc137926304ba) (q (ReplayFast.packedGroup 6 0x425e8017000e264a00bc0e5164a005c580801701ca2c94659802514fe00dc0038bcf00ee045c65b408399de020c58b40e5800e00940728bd7151e2e446738235011e2c4403b80f71016208c98a8cd50e1e357c0d38eef0a6201147e1817281cb001c0728b95004a2924121915d022e2aba072c0e5000e1a3c07d8abd1302260c58a8adf01ea2c5c4cf96390dc20c0463e93f503562c3a07ac7d32fda0f4c1d0973f01ea1a9c06792811a4503ee072810b000e0094047823901f62f6c62d807702c63bbc0228173029a046c405882306da14c46c7411b800248140c340fb821608e400380250a72045c03b879d134e5fb41e980fa822f574447a917d12bd042e012956301fb5fb41e983a12ec260aa072c025002e174c53f8007179e0004580807701ca481409040e5802e2c04659917d11ea574465b4017800e00941f5801701ca0d440858a3301fa2f5c5478b11172201dc07b917d111a0fb41dd8c56821703941a88017000e000401280fd17ae2a3c5888077096a332c076967f02de33a207bd205000212d466540e5802e000401296cd002e001c01880fd17ae2c44042c373256d00fe51a85371515005e01f847512b6005c042816f1bba14c43e580011ab21ecc3a28483237a12d44ab4085807e11d42c696bc807f0fac0038e5e802f00943e480170b1a0fac00380011cbe256c23a856b0a6231f425a93bd19922a3401e896e802f2a5412083eb000e397c1fa888b1046005c677800707d6397c5ee8241007e336c58b8077262900fe04287d10755005e67180852a8a2e5c0d984bd0fa2090400383eb1cbe0fd4447880f07b647b460980eb0422001c1f58e5f1422283c5ee84c10d1e023c58b8077125202f405d812d1236198c1c38f32800f00fc35484bd0caa005c1f58a6b007e1aa4252800712b611d4a3597610a62021463e856b0ede2c3c7398ce0800f04ac0b78ce90256005c1f58b6d14d61304547824107ea223c407888b10d6339c01f8c5728d60ef4370832d064e056c177813b000e02e435f8ea301ca046c07b834f052e0d2a07bcce919ce53f408540e5802e0fac5b68a6b09822a3c12083f5111621c4673820f01d6303463c8a0704c2510c63f4007802e0fac5b68a6b09822a3c12083f5111e203c67389ff13fa0a241a38117264a001c07280e701d231e450380f7081d04ae000801707d62db453584c1151e09041fa888b10d6339c5c8812b02aa33a4ba88c57096a1b84665832d01da078439f41558256005c1f58b6d14d61304547824107ea222c435803f02aa0d1c0f281e12d32315cb2c8dac8257000400b83eb16da29ac2608a8f04820fd44448921111e22f4445894119ce27fc4fe803f04ba315c1dd820b017612d466580ed025638b4674412b87761dc4370927507fe1e2c39a8737085e4332085c3eb08ea57ac75a86fd18fd03f625e8000810b0fac6778085162d00de11d8b00802f062c32a8017006e00fc354976114d632cc2608a7f0486599465b84a5110232bc6238cb901fa4d54477921902160eb4794942b2dd20ab4601936f024312d4656410b996e580cb1440fd835632c201bc655002e59946238cb9196e130453f89f513e629ac01f868f192251f439d818b1966090c3549761094a267c4408b7f195e3b24658927b26a9005e01f86a9097a005c01b83c526e100de00b80fd006e00fc35484a52b125d8410983f7074e59d41a040fd802e0df401bc3c52fe5005e592803f118619f433f86a9094a51ac3e992b905aa005c1be8e872276514cb588547042a26e4b3a8952802f2c9401f86a9094a55dcac4821b309e4d5c2b888ef10f2005c1568e13269a0c0200bc03f05121a3c85790ad200e17e4646400398b203f45c980370242000c1e083c919d9000e0858003002e03f4ba590568243042c001801701fa5d2c5c98c9b076a415a085c2cf16260064001801701fa5d2c5c9810b2afa31643d88a748217042c25280fd172600dc00b8ce507a60f146768c9b10563162085c0191522000c07e80172e96530a07ec0370492005c672800319be0f449ff8c9b18b205bc676856b076e415a01bc12102de005c6728cb50f920064548800319be2e4cba5812101fa042c62c80b907765dcc977888f094a221423d8477025600da07ec0fd024104ae1e684470ab2326a090c01719ca32d40018cdf19da15ac09595df251d03f600c8a91002e339465a800301fa05bc5c9974b18b20eecc6992ee821703f400b80032e963d8a07ec0b902de33ac00b8cb50006337c5c9974b03660d8462c401981b6006200bcceb02162e4c00b8cb5024233b45359185111e2c4c3e682370006337c0d9968907b64b7c0048a9101fa168c25284b302ea3334076873f042202e40be817b08f2335c6409267044648ac9178e1c81fb33ac0858b93002e32d40908a6b230a222c4a088d11046221c58982370006337c0d9968907b614c42a28cd702fa33044d680fd262a131cbcc845f00de03b4103417599d6042c5c98017196a04845359185111e203c58982370006337c0d9968907b6280c50284a50966333407692050e7e084403a80bb031e06540be812d19ae246c2a286631f99048600b8cb502162e4c11b8ceb0006337c2b783bf07fe1b8462c410b82160624548410b99d6005c65a8b13047a29ac627888f101e157c6768a03140a042c66b85451d7e) (ReplayFast.packedGroup 6 0xdc0be850f0a26202485490a109d63ea201bc007021a04440898e1f099219bc00140259c423f9c7b38185002e11a484590af0c260434088806d249a0aac1a889c9216e00dc01587fb121252dc11281e1004900de2ed80490136102c2fc802b00a209548c387d9288204d401b86271222200ca5b81d303c205cc7d440378e3a04e4012d0a909ea3ea200bc5f9021a0444089802b00a2095470f974120da101c9d7894b305a153c3df8895230e5104135817b2906249449588710422582c09f9520800f001c00b80250705005e1f18007014e00dc95c861d0a0e493402e80170d5212d4bd683c6806f001c053805d006d009601280a7800e552400b4037804a029a00bc00701ae0a840eb800707060f9c3e980fd164a00dc8cc83e301a6005c11f84a505c2633a1f3c00707060f8c1c395e10c390f96a04992a87c7587425e87d101a647dc091867d0d550f56301884681a7001c02e80d2877715e48de40d381a6091c06982a1800e0e0c012c0250d51034e1dd80d30542001caa443c78d521294003801706aa0f3a150c6a9094a0eec0698007002e60341aa884f294a0a845bd43bb800e4932101caeb040601dc5e2420d8bf208321dbc2c930d10ec64e291e08757017478543a7a2121cc21d2c0311e150e860188a472776033c15598bc8733017478d4397a0da4b74859438b8e3a58c4ab5854286934fc401d41b58ce203ac1f082432c0e0d2496d97c3069a23bc47d806f00ea486492089510c8a026419e81b5035e489a19ec5ab08be51040968844835f03ac0d881af127d03a6aaf96070f1e4a5a058c571247223c4490921511de21e447d84ad0f760f743459439036207b439d91f101761db435b89bb067a117c07480b086ff1e3c2e6437b9e420c8c777437986d2256a11bc3512602222c43580eb28f207841964161a602221c90c924104ae25440758237111e20bc0b088bd101e22443e384ab12d65dac90292eb1b624b9c32280bd0176102c1b18779127e1bfc39e82f503b61b021bac17f0b350dce29d82e281230244a9942258e3a09a2031c22500c508c601a823086db075c785436384aa105a13cd7ad04f10d862ec92ac86a701d492f40bf805a02fa054c5df01510d3e1b2872e8467112c24a411f86b208ca031c063023d0c260f187f285af129416b42e185c239843708308869b12b441991fa8697115c65e4349895a25f4bc7434780620aaa19bc3371f4d012e0258137958204da053d2b5014d0d165dd8bc5166a3ecc5e0433f8baa1a0c28d433d87c203ac22a433b962e2f7403b8174866f62340004335abd21442199cc5b15be314c4678c46807f3e9c9bf8fa28033006401f42658032099212fc01904bd0cc600c8b7483f300640fc432780325de2184c0192405070600c81c0860b0064a104301803218d217cc0190f390ba600c87848073006401c42e38032162a170c019282d06fe00c81be85b7006419f42d780321e4a084c01902110b5600c8a32859b006448142c780322912162c0191f890b0600c943485630064c6b429d8032204214cc01926bd0a3e00c95cc851b00649484253803262e2126c01914ad08fe00c956284570064bb44227803229ea10dc0190fd1082e00c84c2840f00641294203803229da0fac01914d907be00c8a3e83d3006451841ab803229820d3c0191481062e00c8a5a8313006452e4187803229fa0bac0191529055600c8a58825f006451a412b80322a32090c01914bd036e00c8a8e816f0064545408f80322a4a045c01914c9019e00c8a4280bf006452440598032298a025c0b717c20a345ef403b87ba019a018c0db1cb2012c53597ed00b2012c06d879f1cb200c409581c1011e03ec03695630076048402f837119ce4764608405f96224764566403b81b600ec72c808f011600c4095858b00b221ccb208457053209743414059809629ac06d8e593079012e06d8e59006204ac2c5847d00b2129401d808b00be023c153879f208a3f4c81c8b7b255657843ed8895025e05bcac4804b31f640da025c0db1cb2012c27c977c825f036c72c808f054e4114abe87b100963e54a6990368257036c04780fb00b200ec045805f054e0a2472c957d0f3e100c53590451fa640e40979037025617742d089c7035a05540b787b114663e542a2818325820be43e383f5112a0cbc44787db230e0604955945b2a75055606d8e59080629ac09780590256167c81b803b0116017c81c879f1fa6023c153904500620a24c7d88950fb6461c955953b08fa0b4c0aa81f52091055606d808f01f6347472c840314d604bc81b96650f3e036c72c803b0116017c04782a7208a3fb481c8fd300b21294144806d31f634a444a87db255625bc53686e1152904be02c803b01b6022c02f8e590f3e012c277846909f2460a095c0db1cb2100c535903720821e7c01d808b00be023c15390451fda40e47e982892afa04bc095816f27f21ec4b548f95044e0dec16782c905c104be82289b91a5104aeb579675207e39fc811405981b6023c153805901f6000472c803105121e7c095840314d65e7a095c00116ea5084a1a83710499048662b91d917d1046e2378058822f00d40b2881b1136534c91a90b28217107444a80330bba101c12b8b3d3232185409740fb800e000a07bc697000503d634b8b3c81cb101c6e04037800e568a012c4a5002f))))) (q (q (q (ReplayFast.packedGroup 6 0x3e9401a884d2469019600b84a50d2e455cc39833680a7081c357402590fa13d423d4017802e00c478f4017804a01e401b80250bda005ca6c807d208d00960499031004a00dc0228053216642dc384871d0d6e411c85484eb2142050c27a8397002e2254a6c82972d2604cc462838316320cbc2a485b905fa0c641c4905b21e20f4c1fc83f722e60192049c02500a642cc01b807d208e080400b84f509f242a438e90b6802f014c0678fe7006e21f47b390b320da5d0400b95b480fb009402990b3006e1c9438484f72151009601b887d1ece00ac02280532166387c012906d2e824b7444a889b112e468c48f87df00fa411c1489343275e52443148fe70b6616d42fa85f320fa01a404b90b7018240c4a1f80a70126402c37187b901a6044c42b863b0e760ada069c7532491030604b90b7004a014c859906d25ba01f4823889b123e5d0471d40a7812e42dc01b887d1ece00ac012906d00a642cc03e904705224ebc2da82c920b60c7c706409780a642cc012906d00fa411c9a18fe725ba225c3ef8291292241f4034803710fa3d9c01593af0b6622548d1804514d2388404b82c920b6029c818814b057e56b2053c31118b5025e01b85ed10fa3d9c022900b01320acc93482d30712530413195ad09160d5a03ec02520da00dc43e8f670056011402990b300fa42dc9648d23051256e47f3407d804a014c859906d25ba225c3ef889b123e227c4028895118a5d0401b887d1ece00ac1348fe7040240c435b807d215213ac8508dcf0dd21b8c18c905b0592402c857856f293d01f635b80532166009483692dd112e1f7c134889b123e227c402889523465d0401b887d1ece00ac37486e30632416c164900b1a2e0264a4f8113022201f403b838b0ae20ad203ed3af0c5216cc3dc88570565009601b887d1ece014c85980a7208e38d44e48fe7216e025c854802500f9029e2f7803710fa3d9c015805321660a4403f84ef09ea13e485490b7034225b4a65905b20fa028616488a6812f13d401b407f86a2014c0368037055648b203cc4f9006d014e003861300a61c048238ab91fce0a2c04b8a4720f9014e003803709ea42a42f380470c2601b470f800309f213bc85b90a1215e1ad40298f6700f212942348699211624ac04d854b00fe082c23e844f014222c466e812b1192090c08684cd09a6142c0a0821081430d2c1028563039a4e8c082821d229501fe0038613000600dc27a90a9215e014c03c84a50d3224944388f67005613bc8508639034624ec1448fe720fa15cc28a8e7f0a126254b058cd880f313d40008e210b1e036c4658019011d014e43e8037801a00dc38090b2806f01e403f97410062184c8368407001a3ea478f802d258222548c38037206208047f380cf04aa0144adc94410a1a005ca33832f01d63d9c0cb8053059619343ec80a1201500de03f803120da3ea478f8037216e387c06982311ece0b3c82d403780fe5d04018906d1f5201e478f8037051201dc1d180a71ecd00de36b807f2e8200c48368fa92582227c3fc8895230e01e4203800d06a23c7c0168e1f006e3f9c12a80512b7220c4a20850d002e35ec31787bf065e1bf40758f67031e065c029872b05961f644a3900b0142084201bc00d00fe5d04018906d1f524b0403c8f1f040235248188f671c42096409d8037014f20248574037913e201444a87db00f201fc83684071f5200c478f802d00de0d4c3ec92312116606c01b407980fe41b40068fa9014e080414b903100f23d9c1d182cf216e08c482d407980623c7c03f974120da3ea4960889f100a030404c900b059201e40ef905a81a708c407840c19f5200c478f802d0185029e03f97410062184c8368f1f1fce033cada4053827a04ec029407f801a272485b8701216600c478f8fa91c6a3f9c2cc90a900a2176c01684e7214242bc206813d11aa416c16782c91ece0094922900a80a740c48fa90a0801b001c0188f1f208e00341448291051642ccc548fe6801b014c8548fa900623c7c8238199005a029c83680d7112a227c46287f929da01fc83e800d00a2234c7f390b7008617b48599741127a4eec85085072e32523c18e9031061a416a053c0071f5200c478f8199005a029c8598043216e2ae427383211fce42840288584814f184c01880c080a700c478f8fa9208e00b40538fe7297e1fe444f80d3045200c478f8fa9208e00b40538fe7297e1fe444f80d300a624ec83e40a780623ea478f904703321ebc72090b280a7001c0188f1f208e03f48598053014e0a2c09f40539b1a001c07e90b300623c7c0298fa91af61fbc3ed813923de04fe55c8fe6827300c478f80531f5235ec3fa88db208e066428490a109da42dc390832101e6150c7468571215d03f67d480311e3e411c0cc802d15320a44a7694cb2e821fbc85b87db197613b485040d7a0da3ea401a91c3216e010c859974123ad034e449906c812f001c859805320da00bc70f806d012e42dc2f1854f29fe475c11d88950fb6461c0538701208e2f1c0c9887d1ece044c086800315721a647f3892b04aa47bc6f187050a31029e836802f012e42dc2f191d7113e1fe4029854f033660747d49353208d025e029802f03ae010c82390a9034260742a787ef0ff216b43ed889f2926224c2848fa909e2428201bc09b211611a483e906d012e5d04a4a951f215e) (q (ReplayFast.packedGroup 6 0x3e4c7c7928504b21adc6cf8d17293a527c6ab91e1173a0444070403f86363c246f489d71fe900d601f805b00e201fcc7180d920ba08041778fe90082005c85a8fab20de00d42fc85dd1ed210740ef94752b72225444c8d770d22461c724800b001e025472a826d05ba216424e811680ff005c04882ef05920eb401f906f00b642d42ee8fab00824034322906f006a3da403f80992a26551c6bb873b03c250e48b7925881230b248068257007e41bc02d90b50bba3eac01a9033002e19140208f6900fe0264a89954705ea35dc3dc869101ca0784551407fa0de10847b44071807e41bc02d90b50bba3eac01a80cf00fe036481982cf062604ec7b480172092107444a91a301223c8416480171ed2107444a8407201a01c468b407f80b6033c85a803f20de0804c719049059e0a447b480171e4210744f7889505920b4c8d1972080b7001c31c8e331e4200fc7d58289054a0a6c82481991c663c847f48051002e3c842eb906e807f3eac01f92d91e4200b4024924d20220a2414d804131c641247f48f69059206641898051201a40cc03f846900025e1402d407f8bce4b64790904900fe40343228fe900a209547b4802d145642348fa840b21460944858403f800e42d47d580411ed200fc04b8001014f03dc00b409788d2139c858908d1042428a01fcfab00623c84855803f03362c52049c5f900a238a4313403f93725e0c71a8f2100f242d48558fab019e01446bd87ef230e5104197803f23ea13fa01fc079019e00fc4dc801731f2504406c8093075a42ac81987230a0a0b3cbc198f71e420b240158051033618948068d7b0d221fbc8d19187293a51041c7858081270c6c38e902a812308044f782c905a64aa48068dc501523fd203ccfe122ea3fa2025c0070c71010602582cf0082007ca43877c803f0b2c00f92d30266035a00fc00704ba0b3c025816f0596010443e877d0dde57a4099801f023611b423780a709e6035c472849b09da01e4000849f0122636c34382c105560df417f86a118fa0cc4066813e803f04cc02582cf27061df437780d1002e0b2c020887d003e009c07a80932022025a049c2cf0082012c3be86ef0266034401380f52706097400b82cb10fa024c04bce8702a60c1c04b4093800e4e0caf4877d0dde0a5c04980790182630a049c0930c2103d612e97ed0f9e404414b951101260cd200fc2cf0596012c3aa801710fa01f408281332bd21df41448041017204d400f927902725fb491e87cf06fa40441518213042a37fc0ac84e909b2050c18b80f52b4a409c47c94a31e11050e570906705b2429209cc00700960b3c02082cb003e49e409a8755002e21f403e810502de02e45c28c490f8a04e48348ffb1bf2078c09f800108d641840a18c5b188e2d0c0338b55106a19c4075838d100e1cfc1a687170879050e18e8317206e409c808815720d641942ec9930827f001c5bf82c7075e0b1209cc007006a544c3228643200e3ffc0f182d908d600045bf83af058d04167fc904b0c8a0412099c00700960b3c3be801702de1d54165887d248600249fc80310266000499a80432d52455c0014133a48611acb548d0320963bcca89409795d257fc04b40f583c6058c1da8afb000e2bf40f48db3159103c6003820a80f3349cb6e404b802e03c402582cb00820b3c43e80791f2e3fe482590570c8a00d491a95472a2622541a088a101ea5d74235904f1f765abc82940f58512404402182a705361744b3b407981c6034400b80f1009609741658041059e21f403c846b000259bc07a8503068201f409c815723ea009c13b852306fa3ca207ac007002e010c07a876700fa078c9c78bb1062e36048aa40f5a0d2401c8568fa5006a03d203cc01704ba11c425281332cea492c03c925309b61d9c50d807d24860d0c0f1938f0dce128c5b78b288267005c2818505068201f409c81371a1204ca09cc017321203649c74133800e14142818031041657ecb768547004e34147c3838504c903c600382cb059e005c07884f308de139c071846d00020d040998f2924860b5c18088e5121a000a099cff9209e417482990570bbe64c2092c5991fa903c6003846f000203c409280e306010496078846f0002049408d887d2e210496003833081e311bc16782cb1d7e11b4921811b10fa02e42d185a50f2e084c1d48567024a286c8c9973081af001c171404b800e0e8c06b80f1026621f4167976731c608040678bd900ca00049268017059602e4071846b06821414c37813700fa2f8c5a0853100962f8419181b30b2d04ce167887d249a00c400b82cb20ba4034837864506f60d04ae440f1a49a03c207ec5d113722cca078c3a301e2005c165887d01fa3eac3b1807c81fb0e8c06b80f105960b3c00b80fd0b7619147fd900d200e00d493640fd90fa140c1a0801701fa41bc082c5e1006a46a207ec0170bbe1b9483481e30cca2474441939f078503c616780f12ece4162078c017059e0b2c7fc864510fa3e5c0188f0d005a03c482580170682544a078c0070c2611bcbae800281af0e8c167887d01ae0366c2d88b711c640ca06bc3a3059e0b2c01882f9227d034e003824d0689025e04b90428183116417140a7800e11b423784ed01b20b8a04bd0351f2a408c81b813b05b1024e003843905c501f67cc8f8f0bc210648e68d5680f341a48038647210e) (ReplayFast.packedGroup 6 0x163c29f807a818f03dc016801701fa208408284f3018d04160f0908d0bbe1d8446a96b7209e0b247ff40fd81ee04f42068049002e421c04d80fd09e642c435a8105215a029c1b18e351fc50416003813d081a404455c90431fc60c84a3640fda10e03dc016813d0062056cb8890a50136103407e81051c6a033c7f18255142904168568031012e029a07ec0070092404455c90431fc60a2c28a893b20f1031e07b802d027a20840f090850336059440a8819102e1f6c3ff87f1000e42140168049018e002c07e90110c7224ec81d8289303a41c207ed085098a422465d8d7b20e20a24bd580ce81ef00c478d8ee110423c4a04bc01701ea025c00040f5800e03da04bc4f90ba211a402084f90bd62b7c58a8097155e05bc0ff8ea3079659d4a748b172aa655ba04bcb15009213e42f58825059208bc1ab8aef06b223aa04ac031325a02e406780050bb6005cb5b8f011f1e005c0ad8095216200d47f481e100a2277c00080971e8e42aa04ac017012a0b2407a90071fc6355c2cc85f91226429427284e7213903d601581e125065adc0008fcf0b3240142348fff09ce2084801409582b6005c0ff88250efa2d9494180290002415c7ea84690b32413c8cd882109ce414a002c041002e63e485a8f651e3a00ac0028fa7215a0784b5b9009059207fc3be830920b1001600284f5214d001685a80a709de427c856801700823d9471a8fe5019e00148178e7f012a41ea002c6b51e3a00ac177809520f6340428485fd0a2a625445488a51cf2067c402891f028200143af810d0c9903ce85a80cd8ec64162062c5a5149e168a060c007053102a634b8016814f001c0548001014e0312054c0c50062005cc7c80f3015213d423784e701823da47708f5f045a3d0a060c03109ea03042348017012e1c7c066409789ea025c7d540cdb25a1d840668f9d1f42190c35a950d2366458a066c761064221dc2d881671e2d03068588f1b1f4a08b484e40a993720304018846f1ec242ac00b80a9214a4a7c27780fd0ba23e8c0b781e1156d030600380f3002e63e401884a50a621c94237846901ea056c27780950182000c066869519de05bc3be80092a522e541d68ce70d4a338207ac5310e4a0b0a079d04301e6410427a846f08d2139c7ca8f53061640ea079d77d2092005c01885310e3a11bc7a980f32072025416140f3874a11a481d8cef0136190c004887508fa035a066d29f019a0344070cf210ec23c6a068c02b1531033683f876120f1031682280c5002e63e40188f1d216a13d42738fa7024e42b484f802d10ee23547b282cf20b103162f780491b0a429c0188f1d208a42d4062887d04ce03cc7d340c5a16a411401889b91eca0334844801731f23c7485381a104ce42b4062909f166613bc0b78009029d03368538f1d08d22ddc10d40a9a14a426c00387610d6a176c0018697000211a484286430022543430a86171142259204ac4f909de13d443e8031002e033405482ed1ec63d7c7708f6501821d8435a8e351d8a3d2c04a89328153033427c801731f213bc01880a904ce42b484f80c5211211a40008b770b1e05d400480da818b1ad4321854b2a1a22c448f88c911d21b8c26685332fbd02a6066801709de00c40548f1b018a3c5a054c007019a1c7427c801731f213bc27a80030d2e000423480a9213a421c20686b50c860344371834105924934081900705125b9c12b980f05010346498893311421f7ca8e822508fa5eb47f140a989de13d40318469019a1c7427c801731f21d8406290830816190c0548931126622843ef951d044a11f4bd68fde815317bc2d886e30d62493413a96e701523f7a066c00709f2005cc7c84ef10fa056c0188f691e4242d485190b10056000c34b800108d24234c78809b323e22d445888a110aa201446489132b6640cc09b8c5505ca22cc063905d06560b24433900d10f250e492840c58e3a13e4c7c87610d6a1b8c49a891712661f7c51180c51c6a033c4ae85b30c4d0316003871d09f263e43b086b50dc624c4462860b000211a41d08507099a152c7ff82c9209e25b481d40c193723d847a995011dc102a62fc82550bbe19948ee89150db602563ef82688053005c1d6803531c603642ef8763064608047a180291f1a3e9c04a803106f62094c9689df000202a4332891b08d2200cc4040a98c8611a47ce4095806a0c8c1d698e300523e9c06c82011f1a17e412a80171e86033c6bc87630bbe4bb47cc8095080e475ca89982d0db61c643888361250e225444f8641089a627c8c3880510be0dec412850d2482031204ad3af1f3100a6152924d00510246933925b05b6119c247810e80ff115c06b403f8c2638cc01f82ef00e2638c16782c9002e4bb401a807f07ba0244190805b9f323bbc7a1805b1f1d02467858f95206e3d4c7fb87872de501fe91d83211f323d0c2108f8e80e3001cc214029806a1c042ef90110052005401f8201048e0bbc7198f991dde3d0c7c6841d112a227c44d88990fb6201448f891700b63e3c1648f9723a646b43b185bb0c8601c441280c480e33e747a18613006a044c08686672b62576437192ab0f7e28b202dc41d1132245c44f8805112a468c2ef8d9f1a2e5274a4f8d5702224f4a01fce330c2600d406c94a102da0b3c16484070bc61c0497698f7083a225444f88992346201448b803f1dde))) (q (ReplayFast.packedGroup 6 0x28445078cef138221246428cdb0a8a0eecc1a88d883b30cec0ba823b0006304c0ec8cb90f8e27c444581dd0182317467789c131fa32120eeccef0006076465c808319d22ea40ee81e581922e5a0eec1d302ea000c0ec8cb913e2223c417888b10461f1c6098075067608ec5078c5d1e5258ccae189c1135a05dc05d8c850ef2284cc7e8cd083b3304c0ba806f067601dc11d808319d2284450780030f0632140648cef1a3a0f7c37e817b172e317400b8163069e2704a778f750c2a186c348851d0db6571c72a41d5a5a6035a08dc36918b900ee41781b103ce00ea074c45701e1020e2c680e90106046a074ccef190a03a41ac8c5c81d33214677800302ea12b42c680e9182605c41309367162d03a6677858d01d2020e298808281d3000c33886fd07be1f140ba84ad04862844507961f01d24b6c47988ef0c2a186c4a0843d0e56190435991dc823705d400184ad19de587c47d889111de486412181d5240203a465c86130c3e2f741be8783182603ac08d90d283ab33bc0ea836f18b907561a88175000612b4677961f11ea249c477921917ba075407590d3037a28820eacc130f0629aa0e6d8fd01ad03260b780c919dd06f6309811b84c20d1a064d3f302de32e408d80c90671050e11e83f51116208c8bc92fc819305bc0ba84a51d7e032402e804b03450326252816f039a000c75f8531028608f41bb83f5111625040de8c85015203220dec4a502de07340018ebf141e284408d81d331fa304c0de8148823705bc0a181cd0496000c0ba80c1047a0ddc1fa888d124e221c90c888f117a203c445887111a20f6c0e98a11141e046c668828901da481450988e125d61a6c39f807500de109c30d86150c865adc0e5809b26de07046198cdb0ef251140bb8c852c2e171a0e6c16f162d07061bb853702fa3304a2795690b8d068e000801701ea068c0cc906a837f005c2f080010d2e032c7b28b77154a34aa0d1c0170002068491a889f100a000c34b80cb00823d948f094eb20120b24bae81e512190686019802f033f0104770419d9e3a17640208ee109ea139c71a84f31e360384777992d1e2e3c840f0809511aa0b24786419989e6065e1338004832706145c8418d8002005c07a90a6800f001c1b94185800e097a001c007000505ce003832682e3001c0e04167800e0c120b2c0070a99056600382e882af001c5ec411d800e04720a9c007037d053e00382f28287001c4134141800e0eca084c007021104fe00396888273001cc0c4137800e647209ac007058104ce00398c8824f001c158411b800e0a7208bc007051d04460038ef8821f001c1294105800e6212080c007175503f6003971e81ef001cb4b40c7800e58da052c00716c5028e0038ad2813f001c6114059800e0162040c007183901ee0038b4c809f001c612404d8de201ea00cc87d009e1d5402692c909e217b40228d23313e007427b815b03ae1b5c1a8807b010213e407d8017013e15ccc0f93f90f9a555c1c082152d520cd4b50972905921dcc3d48659088e1bd400c8f19214e3f842de90668033235c57a8019196e023c66c84850a1e284a00cc7bf00324bac45c88bf10d6224419683ef188d027e00381d7009a17b402784f9008a348c03d801d040e0b8cc59847b091e1aba040c6ef009d01ee1e987cf0669013e02684f10bda011400e84f7009e36bc9258bb9044605cc361818d028e5bf40ea404f803a17b40228d2302e6051c7f5404d809a2ee400e8045044605cc0a3804d09ee629c925404d809e13e4026404f803a088c27885ed008a007427b843f237a013c69396b90701013e933835c803b05c427884f9120a05bc0e984f703ae627c69185ed019e00741258daf17720e047f5832f237a08748b282c91d72005cab3804f0c56378c422889d29be507c833404f9e2241ec3f6905e803b2414c59804f02e2348c482800709f205bc92594e92be24b3400e827328be181c3eb8e38809f001c96481711a46627c48282e33166040422d8d0d1b5201ac8b283d10701013696598b2802b00c4009cf611eca3b8400a8f4b013e16643fc8f69113e4b747ab801309da3d7a00ac07b1ebe3b847b280a309da1b1c2f68f611dc2456c6a68f570bba01347a98d23052e080400a89e70da63d4409d841f062e3d541eb96ae809b00b49e688970fbe226c46d889f0ff2177439282912f82150c6bd808129461f1411c804d009e12b429f81d912f1028e7b08f65005a3da417694d71ea208047a980a706420a444858f5680f701ec0098e35014d01ee7ab84071eca3d840ad92ed279a225444d891f112e1f7c03d8f6911b6227c3fc87db01463d4ca66819d0e4a3d2c9358541146e3d62051c4c51ec23d94c198ee119763d6404f82972f55027e067935b1e9501ee7b086b50e3a52cc72b8ec51ea23d4c00b862104023d2a009c07b25b2004c7b2407b89e63d847b18ee1001611a400980011eca163c29e8a471eb1004e00b80f5000211a4005c007002e031c7b18f5b0a96002c2798f6922a2231c45788e72b1a5f7c23e858d05c5002e0638f631eb6353407b803102b6005c7b0915b001620940ec81dd03c6152c6a6802d027a10341648f4d04ae0294a5c88b51162215400988c924a2013402789d904fe54d2005c54b005a04f40b288151032205c45084cf11ce1fc4bde850b0aea002c051809f0b26) (q (ReplayFast.packedGroup 6 0x1a2c8f886f90dee241a07fd83d23f21e6c07f93ed1a1a106a030cc57000600dc0308c4712b60d7c62d4061826a04ec03083832fd9018662b8003247223d48be824300c2318c10187aa80c3000c9a78c4518ae48e447788dd00c2111c2ac845718d104ee09a89eb269e315c001923911de237447a824302762d5409f8b5b00c2111c22b855916bd04fe8be82cd0f5504ee09a934f18ae000c91c88f522fa23bc46e82d3006e04ec5dd813f187a03b44f48ada827f01842238457261230fa09dd23911e2248490a88ef10f2090c3e2873b03da1a2c43491f128720ee48e79259017a04ec95482f710a6214440e891f02d21ba4060c0c126cd04d662b8003247223c4490921511e621c44778243027e04d462d8003006e315c37e936712ee058414b983c82c3000c01b934f2f4e0b4c62b8fad02be557414b97ec82bf21e43e281ed0e7650e4345857d077247c436f92590d6e071a09ac003006e04d209fc003006e098409ad3e701e20002060c6fd07be48e4478892111e62504438882311de1f1429c83652c1650f4962898d2c021adc09d80750c3614344228843103a247c431816b0dd60bec3b4868a815b19c48ec97c327562542052c2b9004502763b2979280cf019c05292eb16b5023633882410f8e0fcc4fb9611110e176441e898e80fb08d42fd403783ea04d4bbb84a51b6e315401b93d1188d00de004803b094a00dc5ac8a1711be02e410f403798b61f1c1ed84a500122b7c0b98a3b00760ca475f8db71116221c62a89410e7201f4349843d0df600da03ecc5b2f3200de2a28c52804701041684009a7f200244d2855f0062008c3aa96a914d640d47858017206e00bca89864505923fda011c0ad00464fe42598009134a1bc437786d7094a157c3aa83870702006404e8de72d5200dc09f981f09fa085c262827506660304046807c8183000cbbf818307b6057c060812f16162b3411b8160827f008c00c855f0f9a269400480ad070212cc9fc809d006e000c6f381d706a20b5437886d70eaa14c4b49833500820b2403e818303e604fc445894102be030458a9437161903060b180c118b5057e5ca8b8d19822aba04ed7ad013a3aa413c4023815a1f3400484b302be008c0208e4a82bf00240af80ad096600243e6855f2c7e499c72540ad815a0024167847a815b4cd4a30821700121f34238847b13161decaf4877d015a48bc25487430086630c21c82270345057e3e68a831b5a140c36787e4829319c42b89560828b2cbc75d83d8826301040e9983d15d25bca096c001015241aa08fceef05223e9a08dc4f3014d04567ab8f691ec23d4c77081b91e95037614b82851f1903066608c5280772c5c01cc0390076046c65c403b810633a42088039819200ec6778381007214dc66d808319d202cc67180c102ea000c0648cb913e2221c90c888f101e0f6c298823b0e1e46f49158fc3084e284c66898fd165610dc60980eb21a609841dd9619022a065422f81ad03662e5c12580dd079607f208ac17501d623b408a84a5017211dc23d842308b224da060c00317ba0cec06040c9807214c40418daf19d1030667780998096138201dc08319d2100c01d406d89663afa01dc175000632e44f8888707b600e411d808319d201b4785819b032a00ec04c8b97090a33449dc8c1301d6117c0d98db719c5026604180c919d100ee0ba8003197227c4447808319d2327ca3e803b03c901b603683a4807305d411d808319d2000c04c811f208200e465c87c7265e052201cc099023e3c2c0608c9f010633a43ea88410b2a00e45cb8a2518b9047e0608c9f025a020c9ea8ce88183020c67480c1025a3174098805d01920df46778b97023e3212098c0c1025a02640ba823b028a3214af98130828b020c674817500060df45ee804b19de187cc2b81491e7904c662e8c8505e2582c677412d813205d411d808319d2000c65c87c713e24cbc0a1888b111e336c2528823101e06a41078115017204b4252854508f63cfc46586971e7904b600182a90a8a29ba060c3a50133020c6748175067607640758099197231740608ce3025a327c0dd840302ea08ec1be8c85026233ba096c0c119c60cec0ec8099197231740ba80eb000619c41f0823b025a0df46428cef1a3a1bf40bd89c110b2147423192410e6606cc156867b172d04b60608ce303b2026465c8c5d010633a43ea817501d60f8411d90410b2a2e5c0b181b30a8a1b440be8cda81830cec0ec8099197231740418ce90faa030464f812d208216545cb81631f2a13aca32412d98ba05d411d800306fa32146778d1d1382216492082ad2db1030619d81d9013232e462e817501d6000c33883e1047603041be8c8519de347437e82f11382193442c83910a390306041840319d10266001817503b2504c11d867101824b8432289f1110e48644a885cd0bf21764075888f101e046404c8c5d04c2222444587c700de01d40418ce91422283c67789c110923214a208cdb108a20fc05996190fce04b441c8ce305de057c0db84cb0289030662e8175000627c4447882f1116208c0ec808319d2284450784a5022603041d695c3172e3afc67785451092336a060c4a518ba07640418ce9142205d4507800319de0304424821312e6336a060c0c118ba000c0ec867102ea27c4443921912a20984a0982ad11161f1c11d808319d2) (ReplayFast.packedGroup 6 0x5f3a015c341075a00c400b80e100365d041a887610eb241bc7b48e2721460cb42de8867050210f40ed82010bea039412c9032804b0094004803b09ee100c535977c804b035c27a887d08f2116422d80270062034c0228547301213ac2838675079e09741aa400f8062009425280271e3a42b470c853102b621f427a8f6520d600ac06f8351003213ac00b913d04ce42d400d909f246a544c75686b5112a226c320863f118a247c3af87bf0fd61a7437d8925291e1344435800f10520c9206fc027208a009427a906b10fa129400b85e1016e226c44c891f122e009c8568e1909d613dc84f90b512ba1ad43af8cf50c8218fc06f40b7883a252c770402780621ebc02285e909ea21f401280b7000e035c23c845908b6009c2a340b7804a01c400485e910fa1ebc02184f508f204e44e980b701db0d0401d40b788060024164969f315604c41db8090804f22ec33a814d004d02c61e6877c810f0dfc14340838162559201ec003007a020c05b8535025d020e01e853101820914097815502de1eb4041888f11ee038c00e812b28aa1294b75403da8760e1c29880c104420174256858d00360074076803d12b64c9c1bc8367010d03b600d822101823c2c076836706d2021a076cf0d1e160f2cb31835a81a7001c23d40c181822f3c2bb8186818301741c38e5f1e1502f6bac978e8173064cc8940ad82b22af45e8820902a9029627b8dae80fb092c8c840619056006a00ec1c503ee4d7200dc0030036041402582f908a1006e00d801d188e490c6d785452d8a100c1be83c527e6316c61780a50f6e07d46288c2d030212e461d80ed0cde0f7c03e40378e2210f200ec01d00c2314200ec01b0012000c3e381f5006e09041f5866f01da007434e892b125a203c44881192ee602e41d69276803b2b7c4e589cd003a006c0048c5d015a000c3e381f5006e0fac05897952ee502c6076866f0f8e09041ed888f110e223440788bd124e1eac243869b00de17dc32e865b278e189c39a8909087a1f6c37f8430815b07d40308c5101da000c33789cb139a02943e3803704820f6c1f58a6b15be27c44b785cd14264b841cf888b111e221c03a806f0c36185432d88d1117a4c3404d81c1292a228c20a877f1071029600d807f801200ea030c003006e0ce400d401db0ce0a241f5838705120be41d5401b83ea316c00d8c47000600dc62b8e7315bd006e00d83d3003a00ea00dc01b0006315c01182ad2482217447b93c92f1d006e00e801b000600dc62b8bed07a6316c56281912ba214e45da88f30d7625045f28df1131900e63be86f12a21007601c8c570486000c3e28037002e196c00e83e10ce203ac03f80610ae24d5c0a48db323b223bc47d9351017a02ec90c89b3136206bc4a8833d157501fe00e875500fd0186001801d0ce200e462b87c5006e2cd4030885d125625443d2869c80ff000c01b8c5707a23b3462d8023055a490442e88f724725744571401d803601fc5a1801d307901fe01c8c570ae2006c5da8ac500ee0e6201cc03918b5019e338885d125625440de869c80c3000c01b8c5711ee4d5c5ac4039800600dc62b80672ba223bc90c80610a7260f401c8571015a006c5f4406780c260f43aa801b000600dc62b8ac5125e2aa43388017247255c4477921900ce1c5405640618eaa000c62b837d00c22b6400b86fd00ce23bc91c892f1d9a2b8a033c00300362b1433883e112ea25dc62b82430f8a00dc2be843d15b61d641e2837480c3315c29c8061007200761e8841b003a0d02030c003006e315cae888ef243214e42b880612482095c0018c57006e27340da40618036000c01b8c5701822f9201cc01b000600dc62b8999132e06d45a1401b80c2006c07f803918ae15c45ac40398036019c1e9806101fe00e4497406780c2006c07f934f000600dc62b8023055a019cbf6936b125e316c130819126ce56f43c18c370ae23eb2033c01b00460ab407f934f000600dc62b80672bd251c2033c01b00460af41568067027e1df4a40838304fa630a033c01b01fe4d3c62b8003006e51c200dc04118ae019c00d816f19a6018200dc067014a01fc500952908f207242768dad084a006a033c003188e029400b806118ae090c05880d30ece4bfc44788bd0276319c12e825b00ce136c10286850035019e223845700cd04ee05280612d3657c4071883b04ea108c09ac07f08f1034e0418c568163000c62b8c472f76020a052cc57188e000c62d80371cbe611423a406198ae000c0308c47264e0eb491c88fb112204d409d80a5188e000c5de87ad0eb501869a7813b026a018455d80ff178a2eec4d889b318ae000c91c88f1242a090c0698b35017a21a41dc815d0161018662d934f0276018462b8003247223d449388f11242485447782d3048600dc0c889710f1e19a413d8aeb12ee2b6c0af8569155104ee09a8c57000648e447d889102765fb46238e5f13e104ee09a806118ae000c91c88fb11220d444f88c47269e0f4c011923d057a08543be98c312c61dda09ac1cd00c3018409a8c3702765fb41c1813f87a648f410b96b90efa1d0437882748277018462b8003247223ec4488135186e05bc5a98c47264e60441d680a5185104d662b8003247201844e188fb112223c4490921511de0b4c12187c5006e2b6462d8329188e4d3c614873b0dbe03fc5a9815f03da)))) (q (q (ReplayFast.packedGroup 6 0x8545ed97bf02de1f3c3be95e900720204010896328ad008600e801904c250546f380211a922092040c27d305d01ee9a783c502fe007203bd243029e100a02cc05d1622036c0428bd6809f429c78c9067052e252c1428fe08043055c33881ef16762544978862c803b016401093d5003900860108c02807f237c22380c4804300fc5a38c11024201641258077001200fc5668d9301fe0084447880f111621ac11e801b07b6304c02786e109565dac90281cb065901de02c800900360fac06a83af2f222ff201fc03f00b30164606403f80362b346c980ff0042223c417803f001201dc04589bd137e309c4328c1b1b6e3054255808280ef00246098acd003626b40f58c0b0166302202cc07700b1013e6038b4709663afc60885310a8a56a400d401d97fa0074040803f176e2b5c0278ad515a2100c1be807a810300240278ad080f7006c4368ac6803b007401d804f17fa00fc5db8009183e1aec1e98bf502de006c01182f116960ab4b0583b5289a0e4a027c04f00ee01ea00ec0870eaa020400e8099307902060408b46813300fc5db837d17d502065fe808701023034073806081030074040408797fa026404f87b7010d026601f8bb717fa0264045823b27e62d3c201801b03620df45fc817b072a5b141a4887e81331ee45fe8087807e2edc9f9840300360d441be86e110da062c5a2823b02c607aca788bf301662fc203dc01d184d01de03b8c11009e300a03bcc11024201dc56687c90a7257441bb878d11f605bc448980300f501de090803f176e12b407d4059803a00ea027c01d00b22b5c090801d00b2013c25687c1048600fc5db85392ba223cc03b837d003627045fd40778a72007402c983d16a2006c0b18371011101663e0812107a6008c00d816f055a01640518aa7095a624c567982711de21e403b83c9159101de1da931a80b300fc5db816f00361aec090824300ee058c02c8bee80ef01ec10c8b4480b314e43e097010dae0c3a00ec01d0116016403b8189025e14e400d83bd129a4b4434b95c080ef04bc3dd8077010e069cb6a801a810f00fc5db81f9307a006c097837d0a72062cc189742803b00fc5db82430132021c04f84ad003a0924c1e83d106fa006c5fc81fb18365154477887918964ffc600401d8b1a038c60b8531010e2b54602809f095a026400e8c1b0ad6364c4ad40e3810e2b54602809f1b261e32043c03f176e03ec080858d095a021c565853928b227ea043c1010036516437084ad04861eec1ed8c4f0f1a256c07c8087110e1d6438a80e28203026407f84ad003604044ca803f176e60f41be8bee8203092401f8bb7307a0df4563886d27fe2b2207fc03f01f62eda04cc099168d038e348843c813300fc5db80fb01325eec6014099803615c40719239161223c490a809918020f1456a88651312306caab81ce81330f042b896d501320f1482b40e38232027a03bc5710ad6069c76681aa807f0a2401f8acd176e01dc0904099825e2c24564403f81fe026407183d3078a0f4402e801b176e04041b7803f08a2187c027807b02335b54051403f9e16006c015836d26a600fa080c09f01162d3c6008c27095a0182071c0e3013203fc02e8f0d02020464bf681231dde077c0cf412381fe0fec10a83fd0f320174785858d001e3c6460b940b2c2a58d478d41199e1a006c08c8eef02c6077c0f180a31b9204ba08cc01b2aae00649104101976e01ec0d38aa703222d3a071c0ff0046074c071805d249a3b848ed8f0f1aee038c770824901363c4c9ff94e08133026407f8bb707a60f4400d810100ba36bc025800f08a23bbc082c11102c604da080c01b176e02046108c1f0c3e0dbc370805d1e3a0db4790409981fe490c0408bb70132307a07fc12101822edc566805d070e0212073c4ad0241031e0738d76811341040078f94809319bc8c74047805600fa016d09b00163e8a015c041005a011c01580492022211c49d8565177200240b781012fda31f42e48b7a805b011c01682c900924044c71801a805b011c01592d900924044063802d0082006c49d85d1006a02240978321204a3bbc2348666805b011c96c804920223c2c7ca802d00824124006cf95001a410c7a98ff72ef64cb430c40c7808e13fc015c0710086011c0918139003600ac04480b18c021e54094402b808602c427394650bce01c400d80410086011c063803531c602241e283cb073a25ec09984770002111c0158126818f1ebc02485e700e2006c4e980410086011cc71808905920e6c1e2930530162ba4bbe803a811305b401a40478bce02249a9893b0bce13d4091813913a6031c300804722da56acb5083cb2ee1011e00d84ef22f662ac0238daf0ca1011e02384f901ae03fc0a396fd16f642ac18a902a81ff054cc6240dfa0aa42943b38016819b00ec00180cd0c3e0502066d2d7019a5e4a048c61f051900ae01d801b2cca1b840bc4027851a2f6a012c01902de4a4c3be83d32d263f02007c87d0062003c013853102b613d4012801909d6068c06f80d701a611e423e80e908b2000c2df802b007605bc3be83d3012100ae00b86910d2a196c01540df8062009c01281a309d6006427a887d001e14c40ad8031002e002401d80e10006196c1a08691094a006c68e802b216241a47b186e125ba00bc259847905920a3444a95b9199e111c80391a326ee) (q (ReplayFast.packedGroup 6 0x11c14b82a5006a005c2ef82c9003e012403e8001020203d40028015007e3c7203ec031008e0d4400b803505920eb425284ff01aa01f48f191f5079a0cbc01d96650102038203ec017059211a4b8384a5006a0eb4c7b98f300fa1d844ae8009012a244c07881e1114211f47c794db1f390126018801b00a2011c14b82a5006a005c2ef82c9075a007c14492ed01c60374027871d01264ebc02480ad0419011e02385d113722c52028c03101de01c40d18289003e006c077829700fe002e011807106a200c401a8017005263e478690591f2e3f54028800b20965b8c04390170dc253dc064400b89ce11a40059052810f00a400b8f0d31f201de8258077129501460148031002e3c340288f970c6e3d5406c803523c6414c206813d0d6a0d8c82784690cae412c6e597c480ff0eb425280ef052e01c41a8801b003e00c41448035002e01fc1e280c5079a021c0ce8381065e00ecb3280818dc20202043c017006a129497680e3007601f437082812b7241a203fc01b002e00d416480ef052e01c412d825d003e00c404384e708d2022c1e9837d07f20f441fb809100fe1d847d2800b21390246078801d0a8e026c34388bb2a8263ca045c08708d2139c16480ef052e096c00f80310122022c00e40918012167c2d08deb0a8a0f6498f81c300d5022e00d80170592021c2349707006203bc038819931f200d41d684a506a214c400f80f108fa02643aa97550cca02e448991871142264404598f7012263ca04cc03b00fa59943708e0a8123541c0f08f9c811703c4249803100e2005c0ce84690332139c1648297003e0e0416d832f1f6e51043588f4b1f1a3f3c7ed8fdf237e3f8a043c2c901de0a5c12d825d003e00c404f80910182026405680870146022c23c84670f46138c76a409f81de01c41d6801b002e038c00f92ed006a0a5c144809f07a60df41fc83f70076026c37080fc813f006c0778071006a0eb4252829706a214c412d825d003e0a2404f80090b3e168403e8deb018663ca04fc035002e63e416483510062001c04f838081df006c023811b003e00c414480ef021a000a077c531094a006c00f8031006a005c01498e300b6038c1648f9501de3d4c6f790371fee60f41e98403078a042c325408981225b940444117823e3e52087d5130b76508a086c1bf0259042606b810388fa04d443985be81273c3c0498fd680db005c0148035233601b47cb81251e19040600080171f1e0cdc77783b11e8503fe0188b2f0a4a051207ed4a12b7263d202dc04106a2029c01a98e325da0c8418a82c900b503e67778f991c363e6a077d0371f2a005c82498e3059203bc7fb87553231038e02080311c32416416480e281bb00c47778fa71e863e6406e841c81d7010407540ef8082029cc7180eb85925bcc870923a81cf3c8485a8fe90fda41ba01bc0330e3a00dc024c71d07c248fc20c8d290eae1d7444f88990b6617d42f985f908a6201448b86611df63d2c42d802f009100de787883d1fad00ce8358f651e3a3f948048407006656d480b8645167a39a46cf84210476544c39d81b1006d027e976832f013e0f84071820d01ce4a3444a8897230e1f7c1f28fcf24de3d2c0858f8c81cf0834787905f1fae440c7fd840904aa20f441f86450db620e2071d06b1eca3e9c78e89d7201101e68229049014e48fc81b40058dc20bb403c80050e3a277c78c401d83aa007206dc171003903560b2801c819b0b4c08e40c592fe0072061c2d302110306139801c8177275400e40b389be0072056c1030039028e655801c813f0c0c00e409dad16007204dc2d3046502662e7801c81234f9c00e408d85a603f2045cd3500390226175801c810f0b9c00e408585760072041c27100390206001808d011d01f601d80032cca1d84a71407b80761b840b3406b9d461afc035807c80ef41641428f0c80eb000c14980910529012602490d280df03ec34b800080db00ac079800480c300ac0cb4059a8262dfa024c0eb01de030a01fc113011d00f6247833e8073196cc524037877203ac33883e10f7201bc01b885d10fe255440982df239e0aba01bc82f0422063c4344021806e01dc01c80370042045c0ab8bd702aa00ec59c89b5136e4d5c030807b179500e60aa8039006e00841e8804b007a050482c403d806e0f4401c804b0042055c5ed970917ae00ec0a0809d019900e69f9803782aa00dc01c824b17b62af4060815706522234493888f117a203c4458823110e0ddc11e87c707b600844da8bdd2f222f2c01e8159015a2f4433792eb1b621eac024857d013601d40e587150df61de40bb81a4807b01b42988545045500de59c8021007600e45ed8abd0182055c194888b12820ddc3e380372aca5e645e88bd3096636dc2a2803f17a900de0ab8abd018208f401c8bdb0652223c442803d0cba196c4db89b5117a203c1bb858d0f8e0f6c34b8691006e2f544a18db7028627740568bd1021a02ec9e240379112248444383db0e7200dc4b3403d81820efc08785571be900e6010803917ae055c0aa84ad174900e608b97252f1600f45eb402180120084060838700b22af400d802101820da41d5816f02ae00e40cd81630f1a07ba01cc021157a006c0608369011214e45ed402182de0024010801b157a2cfc0b180092fda0f4c1e4830f179a00646a0402187a65efc1c183c9247a) (ReplayFast.packedGroup 6 0x2bc6fd8e7102a1004e008800526a6001c3be80072fda005c00887af13a604e40158005001e0a241e695ab0062007c12e82c9148e005408a98ab15d2410c81b8d9f1fed0046003800902de00140228289002213e400c97ed0006035c018801f021a11e424780528023001c3be8007000a0094003800907a60eb43aa8005001e0a244dc8167196e339c97c8a6b00f1001e003801b002201c421981f104ba004431880710272001c0118005008a02c49c6916c8023001c00d802304ba007c0188005001e011400884f9003213c4b3a94e9068e004c07d803b002e037c32e8037003a1d9cb2e401d9e1a41647aa80d120990046076800780221ebc164800504ba536400f803104c2001c1d6800f0512005c0018d1d007600b427c84f12496043483a86b1094a00cc01b802f003a02945354037a0720f3c284903e805f0a24017906b1e3a162483d402f800619c41f0865d0cb60a243928a09011e00bc9e389510eb217d443d4033a0ce429c7b0900520ee17dc6ed402d800e001400780110f5e00c401d80031a3a006c00b82c904ba536400f8261075a0a2405389b9021a12940168761005e020c00e840315da03aa017c08f000619c4033895111ee486491c888719ce5dcc0e8402da0fe41bc8559049216a3c8401780728023004400280190bfe0d1a008c01b002e097400f8031000e00140078289002200ac0388631022a17c4001803b0cb6197400a86e10dba28240728282802b41fc83790ab20923fa47908057049d0046002804504ba0b2404e83e10036005c00f8007075a056c144834731f20d440018d1d007619c432d801509de099c140820d00de09542348010802b006c00b80050062000c32d98f9008a0974164809d003e0eb4144802d029a099c140820d04aa005492d906f201a3da40e98e68805b0014001865b0ce20d1c1a898f907c2056c1449075005a1b8436e8033141208349e3402da0ea41fc837900d1fd20cb485185fd016e095c43381db24c1001e0038005001e00642ff834709e20282003c005001e0114003806927765eb4307801f04ba536416480ad00aa626c4d5814b0156598c49b8d0508ca5a9a003c3ad000a01140ad82890036005c018801f04ba0b24523809d068e63e41f08351000e13bc03080f5000211a4b8380031a3a00ec338828104aa17e4008c01521623da419690a3211a219c0ed8010802b1b8436e8a0b278d001e00b98f9068e00140078289000600ec086929f000e36bc1c0832f006e039a009c9ab277602147024005807a00140158015003e00c40018013004607fc41282ad00be16a41a88297005a00fc004804d00b2036a01fc02d002a007c01e800509da004c0ff882504ba006ca748d8122f62bd4ad2402d8062005400f801303fe20942d4829700be008c1568003007e002406d8b91030a02f40168000807f007c00a803d000a004c0ff882500be000c00d8017005609740188d8100765694016975d0ece530a016c4270062005400f803d000a13b400981ff104a16a414b8023055a1294031808919fa2e2c2599142802700f400284ed002a096c12e801b003e08bc01f8297002600b400486ef01ae1a0c514923714f900b6009822f09da00aca7486f322f61b0c362804301ae00b4234845b2d9e0632016cc7d0059010e0188daf00d603fa009c2c9002600243ba87730dde035c707868330721752009c2c9045e02cc01f8003002e00ac018803b0cba010c000818d020203d4065801303362f2408980be808753a41178469011a3df471c83f9070100fe0158031012e3e9c8228313205d00f601e8023002a001412e801f007e075c14b8479249e195caf480092706034c024403f806217440ff86a2807b001400a825d007a0f4c927403d807a00142ff83ad002e00c400a80e32e82007c1448003021a096c12e80dd0026493c004816f009e035c069847908fa16fc22d845901d207841d38d0a807b006c00285ff075a005c018801501c65d0412e830d05920a2415580550ba203e458a803d06261c94815403d9e1640e42c39036802b00f400a8297000a13cc021801b003e00c40d180472486035c01f81ff009a040a023c0310086068c2798023008e002401f8479270657a432b80498c22630a023c003002e010c01d81070cba5a0c78680771fa900fe2798006807b001400a84e904b60a5c12e830d059202ec2798043003e00c40d1803d07a60fe45dc94e91c7203342468478807b006c00284f300860eb400b8031003e0054274825b052e097418682c90176068c01e80e32e824bb429880dd008e00fc23c4047802e1d54004816f01ae02e423e95d302c616fca8988090c8a3d3201fcbb929d204cc066848d1c7100f627980070012167ca74808d1c71005600a8005008600c415584f30036096c12e801f0512000c086803d10820ff41fd85470f3213a410a80d30a5d00f601185310dae13a40ff8479104a606c32b80b500be2e545bf867506d65b1a00ac005008600c415584f304ba007c164830d00aa0054c1e83d30806042200ac01f000a13cc23c804304ba0c3401882ab059201541448003021a005400487750ee61bbc06b826f0079005600284f314d603aa002c00500a2006c00f80310052638c8cd82a5052e633403696e2800b014400d8035000a0f4c1e883c51b5e01ec01d86e10c950016018801b00a2))) (q (ReplayFast.packedGroup 3 0x2c004904b0632409a004c003000e187c005801b000a012c5058a090c2e017400b98f903420022005c00500ba009c79040018002003c00280108003006c0068003000a012cc7180d900ca00c4020924d0402000401480cf053e002c8cd400d800a004c006924d001e11fcbb64013800a00340078011809626e40028993004e0eaa006c0050006012c1d68017001a49340718351000e187c01883870222009c1e980e10191003600b82c9008200c4002804b014e4bb400d803500b60032004d4df021e00e444a4007804200160028045001e001c004801113a6004c00c80f7108e17942ff97ed07aa1804302802301ae) (q (ReplayFast.packedGroup 2 0x17649268001259201040188111000601d4054861f1096023c013880f1dc23bbc78789e902c6031a004c0050096001c00d8001259200c408b8009307a0412004c007003600140188dd51e16000c30f802680030014025800d002e0004079877d00750006002801b249a000400680030096001c067861f0402) (ReplayFast.packedGroup 1 0x80052592012c0018fa70036493400b8021019e038c4c98317208a0804817400380120d44002804b000e033c130801b002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38120 : (runProg 6 (evenMask 217) (s38120,get4 s38120 0) p38120).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4065 := (m.poolC true [11, 25] [16] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6045 := (m.poolC false [5, 23] [30] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6113 := (m.poolC false [9, 23] [30] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6293 := (m.poolC false [20, 23] [30] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6349 := (m.poolC false [23, 24] [30] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6353 := (m.poolC false [23, 27] [30] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6381 := (m.poolC false [23, 43] [30] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6393 := (m.poolC false [23, 53] [30] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [23, 57] [30] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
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
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h76 h82 h86 h88 h90 h100 h102 h106 h110 h118 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s38120 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3376,(R (R Z7404 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R Z723 u110 110),(R (R Z4576 u36 36) u100 100),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1656 u88 88),(R Z5452 u124 124),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2622 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R Z166 u36 36),Z3596,(R (R Z7539 u24 24) u88 88),(R Z166 u36 36)⟩,⟨(R Z965 u81 81),Z4854,(R Z965 u81 81),(R Z965 u81 81)⟩,⟨Z1989,(R (R Z5614 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u127 Z2841 127),Z6566,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3769,(R (R Z7683 u110 110) u118 118),(R u79 Z341 79)⟩,⟨Z1274,(R (R (R Z5002 u36 36) u76 76) u100 100),Z1274,Z1274⟩,⟨(R u106 Z2186 106),(R Z5855 u124 124),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u63 Z3031 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4081 u36 36) u76 76) u100 100),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),Z5143,(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6120,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3232 63),Z6989,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3432,Z7478,(R u65 Z27 65)⟩,⟨(R u79 Z749 79),(R Z4704 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1737 u38 38) u42 42),Z5505,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R Z2668 u36 36),(R (R (R Z6394 u24 24) u88 88) u118 118),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u1 Z211 1),Z3642,(R (R (R Z7555 u24 24) u88 88) u118 118),(R u1 Z211 1)⟩,⟨Z1006,(R Z4901 u124 124),Z1006,Z1006⟩,⟨Z2028,Z5693,Z2028,Z2028⟩,⟨Z2891,(R Z6615 u110 110),Z2891,Z2891⟩⟩,⟨⟨Z386,Z3823,(R Z7716 u118 118),Z386⟩,⟨Z1304,(R Z5043 u76 76),Z1304,Z1304⟩,⟨Z2223,Z5959,Z2223,Z2223⟩,⟨Z3087,(R (R Z6805 u24 24) u88 88),Z3087,Z3087⟩⟩,⟨⟨Z585,(R (R Z4152 u36 36) u100 100),Z585,Z585⟩,⟨Z1491,Z5178,Z1491,Z1491⟩,⟨Z2498,Z6168,Z2498,Z2498⟩,⟨(R u127 Z3253 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3501,(R (R Z7507 u24 24) u88 88),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u15 Z766 15),Z4753,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1814 u100 100),(R Z5528 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2705 49),Z6460,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3689,Z7581,(R Z269 u38 38)⟩,⟨(R u86 Z1058 86),(R (R Z4935 u76 76) u124 124),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u102 Z2072 102),Z5747,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2935,(R Z6667 u118 118),Z2935,Z2935⟩⟩,⟨⟨(R u1 Z424 1),Z3860,(R Z7768 u118 118),(R u1 Z424 1)⟩,⟨Z1375,Z5072,Z1375,Z1375⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z6024 u118 118),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3151 127),(R Z6880 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4364 u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1519,(R Z5231 u90 90),Z1519,Z1519⟩,⟨(R u113 Z2525 113),(R Z6288 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3270 63),Z7123,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3553,(R (R Z7523 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z917,Z4808,Z917,Z917⟩,⟨(R u102 Z1907 102),(R Z5563 u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6522,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3739,Z7655,(R u102 (R u86 Z292 86) 102)⟩,⟨Z1168,(R (R Z4973 u76 76) u90 90),Z1168,Z1168⟩,⟨Z2125,(R (R (R Z5781 u36 36) u100 100) u124 124),Z2125,Z2125⟩,⟨Z2978,(R (R Z6717 u24 24) u88 88),Z2978,Z2978⟩⟩,⟨⟨Z465,Z3884,Z465,Z465⟩,⟨Z1402,(R Z5111 u90 90),Z1402,Z1402⟩,⟨(R Z2342 u110 110),Z6071,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3194,(R (R Z6954 u24 24) u88 88),Z3194,Z3194⟩⟩,⟨⟨Z689,Z4452,Z689,Z689⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5306,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2547 49),Z6332,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R (R Z7315 u24 24) u88 88),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3393,(R (R Z7408 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u15 Z731 15),(R (R (R Z4581 u36 36) u100 100) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5467 u36 36) u100 100),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2633 113),(R (R Z6375 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3615,(R (R Z7543 u24 24) u88 88),(R Z188 u76 76)⟩,⟨Z970,(R (R Z4860 u36 36) u100 100),Z970,Z970⟩,⟨Z2003,Z5643,Z2003,Z2003⟩,⟨(R u127 Z2850 127),Z6584,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3793,(R Z7687 u118 118),Z349⟩,⟨(R (R Z1283 u81 81) u90 90),(R Z5011 u76 76),(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2191,(R Z5864 u124 124),Z2191,Z2191⟩,⟨(R u127 Z3057 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4100 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1447,Z5147,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6136,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3237 63),Z7019,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨Z35,Z3451,(R (R Z7494 u24 24) u88 88),Z35⟩,⟨(R u79 Z753 79),(R Z4731 u124 124),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1783,(R Z5509 u90 90),Z1783,Z1783⟩,⟨(R Z2672 u36 36),(R (R Z6398 u24 24) u88 88),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3651,(R (R (R Z7559 u24 24) u88 88) u118 118),(R u65 Z225 65)⟩,⟨Z1016,(R (R Z4907 u76 76) u90 90),Z1016,Z1016⟩,⟨Z2039,Z5706,Z2039,Z2039⟩,⟨(R (R Z2908 u88 88) u118 118),Z6628,(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨(R Z400 u88 88),Z3830,Z7722,(R Z400 u88 88)⟩,⟨Z1311,(R Z5050 u76 76),Z1311,Z1311⟩,⟨Z2237,Z5986,Z2237,Z2237⟩,⟨Z3093,Z6819,Z3093,Z3093⟩⟩,⟨⟨Z590,Z4176,Z590,Z590⟩,⟨Z1497,Z5187,Z1497,Z1497⟩,⟨(R Z2504 u110 110),Z6244,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨(R u127 Z3257 127),(R (R (R Z7093 u24 24) u88 88) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3510,(R (R Z7511 u24 24) u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u79 Z787 79),(R (R Z4758 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1885,(R Z5538 u90 90),Z1885,Z1885⟩,⟨(R u49 Z2713 49),Z6473,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3703,(R Z7630 u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z4954 u76 76),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2096,(R (R Z5763 u36 36) u100 100),Z2096,Z2096⟩,⟨(R u113 Z2947 113),(R Z6676 u110 110),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3864,(R (R Z7844 u110 110) u118 118),(R u65 Z437 65)⟩,⟨Z1389,Z5096,Z1389,Z1389⟩,⟨Z2295,Z6040,Z2295,Z2295⟩,⟨(R u127 Z3162 127),Z6896,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4380 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1530,(R Z5245 u124 124),Z1530,Z1530⟩,⟨(R u113 Z2530 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),Z7157,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3564,(R (R (R Z7527 u24 24) u88 88) u110 110),(R u65 Z130 65)⟩,⟨Z937,(R Z4814 u90 90),Z937,Z937⟩,⟨(R u102 Z1951 102),(R Z5580 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2806,Z6540,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3746,Z7667,(R u15 Z305 15)⟩,⟨(R Z1179 u88 88),(R (R (R Z4977 u76 76) u90 90) u124 124),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u106 Z2165 106),(R (R Z5785 u36 36) u100 100),(R u106 Z2165 106),(R u106 Z2165 106)⟩,⟨(R Z2989 u42 42),Z6726,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R Z483 u42 42),(R Z3976 u76 76),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1406,(R (R Z5117 u36 36) u100 100),Z1406,Z1406⟩,⟨Z2347,Z6083,Z2347,Z2347⟩,⟨Z3198,(R (R Z6958 u24 24) u88 88),Z3198,Z3198⟩⟩,⟨⟨Z693,Z4484,Z693,Z693⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5421 u36 36) u90 90) u100 100),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 (R u82 Z2571 82) 113),(R (R Z6349 u24 24) u88 88),(R u113 (R u82 Z2571 82) 113),(R u113 (R u82 Z2571 82) 113)⟩,⟨Z3326,(R (R Z7319 u24 24) u88 88),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3399,Z7429,(R u1 Z15 1)⟩,⟨(R u15 Z741 15),(R (R Z4587 u36 36) u100 100),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5471 u36 36) u100 100) u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2645,(R (R Z6381 u24 24) u88 88),Z2645,Z2645⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3619,(R (R Z7547 u24 24) u88 88),(R (R Z193 u76 76) u100 100)⟩,⟨Z990,(R (R Z4865 u36 36) u100 100),Z990,Z990⟩,⟨Z2009,(R (R Z5653 u36 36) u100 100),Z2009,Z2009⟩,⟨Z2860,(R Z6596 u118 118),Z2860,Z2860⟩⟩,⟨⟨Z364,Z3799,(R Z7708 u110 110),Z364⟩,⟨Z1289,(R (R (R Z5017 u36 36) u76 76) u100 100),Z1289,Z1289⟩,⟨Z2203,Z5870,Z2203,Z2203⟩,⟨Z3073,(R (R Z6797 u24 24) u88 88),Z3073,Z3073⟩⟩,⟨⟨Z569,(R (R Z4116 u76 76) u124 124),Z569,Z569⟩,⟨Z1467,(R (R Z5153 u36 36) u100 100),Z1467,Z1467⟩,⟨Z2466,Z6147,Z2466,Z2466⟩,⟨(R u63 Z3242 63),Z7074,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R (R (R Z7499 u24 24) u88 88) u118 118),(R u1 Z40 1)⟩,⟨Z758,(R Z4739 u76 76),Z758,Z758⟩,⟨(R Z1789 u36 36),(R Z5517 u90 90),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2694 u100 100) u124 124),Z6410,(R (R Z2694 u100 100) u124 124),(R (R Z2694 u100 100) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3666,(R (R (R Z7563 u24 24) u88 88) u110 110),(R u65 Z237 65)⟩,⟨(R Z1045 u22 22),(R Z4916 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R (R Z2056 u36 36) u38 38),(R (R Z5712 u36 36) u100 100),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨Z2912,(R Z6639 u110 110),Z2912,Z2912⟩⟩,⟨⟨(R Z404 u88 88),Z3842,(R Z7727 u110 110),(R Z404 u88 88)⟩,⟨Z1343,(R (R Z5054 u76 76) u124 124),Z1343,Z1343⟩,⟨Z2242,Z5996,Z2242,Z2242⟩,⟨Z3097,Z6826,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z621 15),(R Z4197 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1503,Z5191,Z1503,Z1503⟩,⟨(R u49 Z2511 49),Z6260,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3262 127),Z7107,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3522,(R (R Z7515 u24 24) u88 88),(R u1 Z91 1)⟩,⟨(R u79 Z794 79),Z4765,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R Z1894 u38 38),(R (R (R Z5543 u36 36) u90 90) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2739 113),(R Z6479 u110 110),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3719,Z7636,(R u102 (R u86 Z283 86) 102)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4962 u76 76),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R Z2107 u42 42),(R (R Z5767 u36 36) u100 100),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2956 113),(R Z6691 u110 110),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3874,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,Z5101,Z1394,Z1394⟩,⟨Z2303,(R (R Z6047 u24 24) u88 88),Z2303,Z2303⟩,⟨(R u127 Z3166 127),(R (R Z6946 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z669,(R Z4392 u90 90),Z669,Z669⟩,⟨(R u86 Z1540 86),(R (R Z5269 u36 36) u100 100),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u113 Z2535 113),Z6311,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3298 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z147,Z3575,(R (R Z7531 u24 24) u88 88),Z147⟩,⟨Z948,(R Z4821 u90 90),Z948,Z948⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z5587,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u63 Z2815 63),Z6548,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3759,Z7672,(R u15 Z315 15)⟩,⟨Z1236,(R Z4987 u76 76),Z1236,Z1236⟩,⟨(R u106 Z2172 106),Z5824,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3008 106),Z6736,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u106 Z503 106),(R Z4052 u76 76),(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1410,Z5127,Z1410,Z1410⟩,⟨Z2364,Z6091,Z2364,Z2364⟩,⟨Z3203,Z6976,Z3203,Z3203⟩⟩,⟨⟨Z702,Z4512,Z702,Z702⟩,⟨Z1629,Z5437,Z1629,Z1629⟩,⟨Z2594,(R (R Z6354 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3352,Z7350,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3415,Z7453,(R u65 Z21 65)⟩,⟨(R u79 Z745 79),Z4676,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5497 u124 124),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨Z2656,(R (R Z6389 u24 24) u88 88),Z2656,Z2656⟩⟩,⟨⟨(R u1 Z200 1),Z3635,(R (R Z7551 u24 24) u88 88),(R u1 Z200 1)⟩,⟨(R u82 Z999 82),Z4894,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2016,(R (R Z5668 u36 36) u100 100),Z2016,Z2016⟩,⟨(R Z2882 u24 24),Z6607,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z377 u24 24),Z3814,Z7712,(R Z377 u24 24)⟩,⟨Z1295,(R Z5030 u76 76),Z1295,Z1295⟩,⟨Z2212,Z5890,Z2212,Z2212⟩,⟨Z3082,(R (R Z6801 u24 24) u88 88),Z3082,Z3082⟩⟩,⟨⟨Z579,(R Z4135 u90 90),Z579,Z579⟩,⟨Z1478,Z5166,Z1478,Z1478⟩,⟨Z2477,(R Z6156 u110 110),Z2477,Z2477⟩,⟨(R u127 Z3249 127),(R (R Z7085 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R (R Z7503 u24 24) u88 88),(R u65 Z63 65)⟩,⟨(R u15 Z762 15),(R Z4747 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1810,(R Z5521 u90 90),Z1810,Z1810⟩,⟨(R (R Z2698 u100 100) u124 124),Z6428,(R (R Z2698 u100 100) u124 124),(R (R Z2698 u100 100) u124 124)⟩⟩,⟨⟨Z247,Z3683,Z7567,Z247⟩,⟨(R u86 Z1051 86),(R Z4920 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2064,(R (R Z5716 u36 36) u100 100),Z2064,Z2064⟩,⟨(R u49 Z2926 49),Z6652,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3848,Z7731,(R u1 Z411 1)⟩,⟨Z1366,(R (R Z5063 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2261,Z6012,Z2261,Z2261⟩,⟨(R u63 Z3127 63),(R Z6870 u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4332 u36 36) u100 100),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1510,(R Z5222 u90 90),Z1510,Z1510⟩,⟨(R u49 Z2517 49),(R Z6279 u110 110),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3266 63),(R Z7116 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3539,(R (R Z7519 u24 24) u88 88),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4774 u36 36) u100 100),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1900 102),(R (R (R Z5548 u36 36) u90 90) u100 100),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2750 u118 118),Z6500,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u102 Z288 102),Z3726,Z7640,(R u102 Z288 102)⟩,⟨Z1148,(R (R Z4966 u76 76) u90 90),Z1148,Z1148⟩,⟨(R u106 Z2113 106),(R (R (R Z5777 u36 36) u100 100) u124 124),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2966,(R Z6703 u118 118),Z2966,Z2966⟩⟩,⟨⟨Z455,Z3880,Z455,Z455⟩,⟨Z1398,(R (R (R Z5105 u36 36) u90 90) u100 100),Z1398,Z1398⟩,⟨Z2319,Z6056,Z2319,Z2319⟩,⟨Z3185,(R (R Z6950 u24 24) u88 88),Z3185,Z3185⟩⟩,⟨⟨Z678,(R Z4419 u90 90),Z678,Z678⟩,⟨(R Z1549 u90 90),(R (R Z5274 u36 36) u100 100),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2542 49),Z6323,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R (R Z7311 u24 24) u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z162,Z3589,(R (R (R Z7535 u24 24) u88 88) u110 110),Z162⟩,⟨Z952,Z4827,Z952,Z952⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z5606 u124 124),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨Z2829,Z6559,Z2829,Z2829⟩⟩,⟨⟨(R u79 Z331 79),Z3763,(R Z7678 u110 110),(R u79 Z331 79)⟩,⟨Z1259,(R (R (R Z4992 u36 36) u76 76) u100 100),Z1259,Z1259⟩,⟨(R u106 Z2182 106),(R Z5833 u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3023 63),(R Z6746 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4068 u76 76) u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1414,Z5135,Z1414,Z1414⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z6113 u24 24) u88 88),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨(R Z3225 u118 118),(R Z6980 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4548 u124 124),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1645,(R Z5441 u124 124),Z1645,Z1645⟩,⟨(R u49 Z2598 49),(R (R Z6361 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3359,(R (R Z7400 u24 24) u88 88),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R (R Z7405 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u15 Z727 15),(R (R Z4577 u36 36) u100 100),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1657 u88 88),(R (R Z5454 u36 36) u100 100),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2623 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z167 u36 36),Z3604,(R (R Z7540 u24 24) u88 88),(R Z167 u36 36)⟩,⟨(R Z966 u81 81),Z4855,(R Z966 u81 81),(R Z966 u81 81)⟩,⟨Z1990,(R (R (R Z5615 u36 36) u100 100) u124 124),Z1990,Z1990⟩,⟨(R u127 Z2846 127),Z6568,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3771,(R Z7684 u110 110),(R u79 Z343 79)⟩,⟨Z1277,(R Z5006 u76 76),Z1277,Z1277⟩,⟨(R (R u106 Z2187 106) u110 110),Z5856,(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,⟨(R u63 Z3036 63),Z6781,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4083 u36 36) u76 76) u100 100),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R (R Z1444 u76 76) u90 90) u124 124),Z5144,(R (R (R Z1444 u76 76) u90 90) u124 124),(R (R (R Z1444 u76 76) u90 90) u124 124)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6131,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3233 63),Z6991,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3434,(R (R Z7489 u24 24) u88 88),(R u65 Z28 65)⟩,⟨(R u79 Z750 79),(R Z4716 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z5506 u124 124),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨Z2669,(R (R (R Z6395 u24 24) u88 88) u118 118),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z212 1),Z3644,(R (R Z7556 u24 24) u88 88),(R u1 Z212 1)⟩,⟨(R u82 Z1010 82),(R Z4903 u124 124),(R u82 Z1010 82),(R u82 Z1010 82)⟩,⟨Z2029,Z5701,Z2029,Z2029⟩,⟨Z2902,(R Z6616 u110 110),Z2902,Z2902⟩⟩,⟨⟨Z392,Z3826,Z7717,Z392⟩,⟨Z1307,(R Z5044 u76 76),Z1307,Z1307⟩,⟨Z2224,Z5968,Z2224,Z2224⟩,⟨Z3088,Z6806,Z3088,Z3088⟩⟩,⟨⟨Z587,Z4160,Z587,Z587⟩,⟨Z1494,Z5182,Z1494,Z1494⟩,⟨(R Z2501 u110 110),Z6236,(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨(R u127 Z3254 127),(R (R Z7090 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R (R (R Z7508 u24 24) u88 88) u110 110),(R u65 Z68 65)⟩,⟨(R u15 Z767 15),(R Z4754 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1815 u100 100),(R Z5529 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6463,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3690,Z7585,(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1059 86),(R Z4936 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R Z2081 u100 100),(R Z5748 u124 124),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u113 Z2940 113),(R Z6668 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3861,(R Z7793 u110 110),(R u1 Z426 1)⟩,⟨Z1376,(R Z5088 u90 90),Z1376,Z1376⟩,⟨(R (R Z2268 u36 36) u42 42),Z6028,(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3152 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4371 u90 90),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u22 22),(R Z5232 u90 90),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2526 113),Z6292,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3271 63),(R Z7124 u110 110),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3559,(R (R Z7524 u24 24) u88 88),(R u65 Z127 65)⟩,⟨Z922,Z4810,Z922,Z922⟩,⟨Z1911,(R Z5565 u90 90),Z1911,Z1911⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6527 u118 118),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3742,Z7661,(R u102 (R u86 Z293 86) 102)⟩,⟨Z1174,(R (R Z4974 u76 76) u90 90),Z1174,Z1174⟩,⟨Z2128,(R (R Z5782 u36 36) u100 100),Z2128,Z2128⟩,⟨(R Z2986 u42 42),Z6719,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z471,Z3885,Z471,Z471⟩,⟨Z1403,(R Z5112 u90 90),Z1403,Z1403⟩,⟨(R Z2343 u110 110),Z6075,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3195,(R (R (R Z6955 u24 24) u88 88) u110 110),Z3195,Z3195⟩⟩,⟨⟨Z690,Z4456,Z690,Z690⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5309,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2549 49),(R Z6336 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3323,(R (R (R Z7316 u24 24) u88 88) u110 110),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3394,(R (R (R Z7409 u24 24) u88 88) u118 118),(R u1 Z8 1)⟩,⟨(R u15 Z732 15),(R (R (R Z4583 u36 36) u100 100) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5468 u36 36) u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2634 113),(R (R Z6376 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3616,(R (R (R Z7544 u24 24) u88 88) u118 118),(R (R Z189 u76 76) u100 100)⟩,⟨Z978,(R (R Z4862 u36 36) u100 100),Z978,Z978⟩,⟨Z2004,(R Z5648 u124 124),Z2004,Z2004⟩,⟨(R u127 Z2852 127),(R Z6587 u110 110),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3794,Z7697,Z353⟩,⟨(R (R Z1285 u81 81) u90 90),(R (R (R Z5013 u36 36) u76 76) u100 100),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2193,Z5867,Z2193,Z2193⟩,⟨(R u127 Z3061 127),(R (R Z6794 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4104 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1452,(R (R Z5149 u36 36) u100 100),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6139,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3238 63),(R Z7027 u110 110),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3452,(R (R Z7496 u24 24) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z754 79),(R Z4733 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1786 u36 36),(R Z5510 u90 90),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2673 u36 36),(R (R Z6399 u24 24) u88 88),(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3661,(R (R Z7560 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1021 u88 88),(R Z4909 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2040,(R Z5707 u124 124),Z2040,Z2040⟩,⟨(R (R Z2909 u88 88) u118 118),Z6631,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z401,Z3831,(R Z7723 u110 110),Z401⟩,⟨(R Z1313 u18 18),(R Z5051 u76 76),(R Z1313 u18 18),(R Z1313 u18 18)⟩,⟨Z2238,Z5988,Z2238,Z2238⟩,⟨Z3094,Z6821,Z3094,Z3094⟩⟩,⟨⟨Z591,Z4180,Z591,Z591⟩,⟨Z1499,(R Z5188 u124 124),Z1499,Z1499⟩,⟨Z2505,Z6248,Z2505,Z2505⟩,⟨(R u127 Z3258 127),(R (R Z7094 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z88,Z3514,(R (R Z7512 u24 24) u88 88),Z88⟩,⟨(R u79 Z788 79),Z4760,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1886,(R Z5539 u90 90),Z1886,Z1886⟩,⟨(R u49 Z2718 49),Z6474,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨Z275,Z3704,Z7633,Z275⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z4955 u76 76),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2102,(R (R Z5764 u36 36) u100 100),Z2102,Z2102⟩,⟨(R u113 Z2952 113),(R Z6683 u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R Z7846 u118 118),(R u65 Z440 65)⟩,⟨Z1390,Z5098,Z1390,Z1390⟩,⟨Z2300,Z6042,Z2300,Z2300⟩,⟨(R u127 Z3163 127),(R (R Z6918 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R (R Z4381 u36 36) u90 90) u100 100),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u86 Z1534 86),(R (R Z5248 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2531 113),Z6306,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3292 127),(R Z7163 u110 110),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z139,Z3566,(R (R Z7528 u24 24) u88 88),Z139⟩,⟨Z940,(R Z4815 u90 90),Z940,Z940⟩,⟨(R u102 Z1954 102),(R Z5581 u90 90),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2808 63),Z6543,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3747,Z7668,(R u15 Z308 15)⟩,⟨(R Z1180 u88 88),(R (R Z4978 u76 76) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u106 Z2166 106),(R (R (R Z5786 u36 36) u100 100) u124 124),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z2990 u42 42),(R Z6727 u110 110),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R Z484 u42 42),Z3980,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1407,Z5121,Z1407,Z1407⟩,⟨Z2351,Z6084,Z2351,Z2351⟩,⟨Z3199,Z6971,Z3199,Z3199⟩⟩,⟨⟨Z694,Z4496,Z694,Z694⟩,⟨Z1606,(R Z5427 u90 90),Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R (R Z6350 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,Z7332,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3403,(R Z7430 u110 110),(R u1 Z18 1)⟩,⟨(R u79 Z742 79),(R (R Z4588 u36 36) u100 100),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5472 u36 36) u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2647,(R (R Z6382 u24 24) u88 88),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3620,(R (R (R Z7548 u24 24) u88 88) u110 110),Z194⟩,⟨(R (R Z991 u18 18) u24 24),(R (R (R Z4866 u36 36) u100 100) u124 124),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z2010,Z5659,Z2010,Z2010⟩,⟨Z2865,Z6600,Z2865,Z2865⟩⟩,⟨⟨Z366,Z3810,Z7709,Z366⟩,⟨Z1291,(R (R (R Z5018 u36 36) u76 76) u100 100),Z1291,Z1291⟩,⟨Z2204,(R Z5871 u124 124),Z2204,Z2204⟩,⟨Z3075,(R (R Z6798 u24 24) u88 88),Z3075,Z3075⟩⟩,⟨⟨Z573,(R Z4120 u76 76),Z573,Z573⟩,⟨Z1468,(R (R Z5154 u36 36) u100 100),Z1468,Z1468⟩,⟨Z2467,Z6148,Z2467,Z2467⟩,⟨(R u63 Z3245 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3460,(R (R Z7500 u24 24) u88 88),(R u1 Z42 1)⟩,⟨(R u15 Z759 15),(R Z4740 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1791,(R Z5518 u90 90),Z1791,Z1791⟩,⟨(R Z2695 u124 124),Z6412,(R Z2695 u124 124),(R Z2695 u124 124)⟩⟩,⟨⟨(R u65 Z238 65),Z3668,(R (R (R Z7564 u24 24) u88 88) u118 118),(R u65 Z238 65)⟩,⟨(R Z1046 u22 22),(R Z4917 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u102 Z2058 102),(R (R Z5713 u36 36) u100 100),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u49 Z2917 49),(R Z6640 u110 110),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z405 u88 88),Z3843,(R (R Z7728 u110 110) u118 118),(R Z405 u88 88)⟩,⟨Z1350,(R (R Z5056 u76 76) u124 124),Z1350,Z1350⟩,⟨Z2248,Z5999,Z2248,Z2248⟩,⟨Z3124,(R Z6827 u118 118),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z622 15),(R Z4199 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1504,(R Z5192 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2514 49),Z6264,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3263 127),Z7108,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3524,(R (R Z7516 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R Z810 u76 76),(R Z4766 u124 124),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R Z1896 u38 38),(R (R (R Z5545 u36 36) u90 90) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2743 113),(R Z6487 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z284,Z3722,Z7637,Z284⟩,⟨Z1129,(R Z4963 u76 76),Z1129,Z1129⟩,⟨(R Z2108 u42 42),(R (R Z5774 u36 36) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2958 113),(R (R Z6695 u110 110) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,(R Z5102 u90 90),Z1395,Z1395⟩,⟨Z2304,(R (R Z6048 u24 24) u88 88),Z2304,Z2304⟩,⟨Z3175,(R (R Z6947 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z671,(R Z4400 u90 90),Z671,Z671⟩,⟨(R u86 Z1541 86),(R (R Z5271 u36 36) u100 100),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u113 Z2537 113),Z6312,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3299 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨Z149,Z3578,(R (R Z7532 u24 24) u88 88),Z149⟩,⟨Z949,(R Z4822 u90 90),Z949,Z949⟩,⟨(R (R u102 Z1972 102) u110 110),Z5592,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u63 Z2820 63),Z6552,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3760,Z7673,(R u15 Z318 15)⟩,⟨Z1241,(R Z4988 u76 76),Z1241,Z1241⟩,⟨(R u106 Z2176 106),Z5825,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R (R Z3013 u90 90) u124 124),Z6737,(R (R Z3013 u90 90) u124 124),(R (R Z3013 u90 90) u124 124)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4064 u76 76),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1411,(R (R Z5128 u36 36) u100 100),Z1411,Z1411⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6095 u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3210,Z6977,Z3210,Z3210⟩⟩,⟨⟨Z703,(R (R Z4513 u36 36) u100 100),Z703,Z703⟩,⟨(R Z1630 u24 24),Z5438,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2595 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3353,Z7389,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3417,Z7462,(R u65 Z23 65)⟩,⟨(R u79 Z746 79),Z4680,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R Z5501 u124 124),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨Z2658,(R (R Z6391 u24 24) u88 88),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3637,(R (R Z7552 u24 24) u88 88),(R u1 Z201 1)⟩,⟨(R u82 Z1000 82),Z4897,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z2024,(R (R Z5669 u36 36) u100 100),Z2024,Z2024⟩,⟨(R Z2883 u24 24),Z6608,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z3816,Z7713,(R Z378 u24 24)⟩,⟨Z1298,(R Z5032 u76 76),Z1298,Z1298⟩,⟨Z2214,Z5918,Z2214,Z2214⟩,⟨Z3084,(R (R (R Z6802 u24 24) u88 88) u110 110),Z3084,Z3084⟩⟩,⟨⟨Z580,(R Z4136 u90 90),Z580,Z580⟩,⟨Z1479,Z5168,Z1479,Z1479⟩,⟨Z2478,Z6159,Z2478,Z2478⟩,⟨(R u127 Z3250 127),(R (R Z7086 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3467,(R (R Z7504 u24 24) u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u15 Z763 15),(R Z4748 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1811,(R (R (R Z5522 u36 36) u90 90) u100 100),Z1811,Z1811⟩,⟨(R (R Z2699 u100 100) u124 124),Z6432,(R (R Z2699 u100 100) u124 124),(R (R Z2699 u100 100) u124 124)⟩⟩,⟨⟨Z249,Z3684,Z7573,Z249⟩,⟨(R u86 Z1052 86),(R (R Z4923 u76 76) u90 90),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2065,Z5726,Z2065,Z2065⟩,⟨(R u49 Z2927 49),Z6656,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R Z7765 u110 110),(R u1 Z414 1)⟩,⟨Z1369,Z5067,Z1369,Z1369⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6015 u110 110),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3128 63),Z6873,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4356,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1512,(R Z5223 u90 90),Z1512,Z1512⟩,⟨(R u49 Z2518 49),(R Z6280 u110 110),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),Z7120,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3540,(R (R (R Z7520 u24 24) u88 88) u118 118),(R u65 Z116 65)⟩,⟨(R u86 (R u82 Z902 82) 86),Z4800,(R u86 (R u82 Z902 82) 86),(R u86 (R u82 Z902 82) 86)⟩,⟨(R u102 Z1901 102),(R (R (R (R Z5549 u36 36) u90 90) u100 100) u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2755,Z6503,Z2755,Z2755⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3729,(R Z7641 u118 118),(R u102 (R u86 Z289 86) 102)⟩,⟨(R Z1151 u24 24),(R (R Z4967 u76 76) u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2115 106),(R (R Z5778 u36 36) u100 100),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2969,(R Z6710 u118 118),Z2969,Z2969⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1399,(R Z5107 u90 90),Z1399,Z1399⟩,⟨Z2338,Z6063,Z2338,Z2338⟩,⟨Z3186,(R (R Z6951 u24 24) u88 88),Z3186,Z3186⟩⟩,⟨⟨Z682,(R Z4420 u90 90),Z682,Z682⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5275 u36 36) u100 100) u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2543 49),Z6324,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R (R Z7312 u24 24) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3591,(R (R Z7536 u24 24) u88 88),(R Z163 u36 36)⟩,⟨Z960,(R Z4836 u124 124),Z960,Z960⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R Z5609 u36 36) u100 100),(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R u127 Z2834 127),(R Z6562 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3764,Z7679,(R u79 Z334 79)⟩,⟨Z1260,(R Z4998 u76 76),Z1260,Z1260⟩,⟨(R (R u106 Z2183 106) u110 110),Z5834,(R (R u106 Z2183 106) u110 110),(R (R u106 Z2183 106) u110 110)⟩,⟨(R u63 Z3024 63),(R (R Z6765 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4072 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1417,(R Z5136 u124 124),Z1417,Z1417⟩,⟨Z2401,(R (R Z6114 u24 24) u88 88),Z2401,Z2401⟩,⟨(R (R Z3227 u110 110) u118 118),Z6985,(R (R Z3227 u110 110) u118 118),(R (R Z3227 u110 110) u118 118)⟩⟩,⟨⟨(R Z720 u110 110),(R (R Z4568 u36 36) u100 100),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1653 u88 88),Z5442,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u49 Z2609 49),(R (R Z6362 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3372,(R (R Z7401 u24 24) u88 88),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3380,(R (R Z7406 u24 24) u88 88),(R u1 Z5 1)⟩,⟨(R u15 Z728 15),(R (R Z4579 u36 36) u100 100),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1659,(R Z5462 u124 124),Z1659,Z1659⟩,⟨(R u113 Z2624 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨Z173,Z3613,(R (R Z7541 u24 24) u88 88),Z173⟩,⟨(R Z967 u81 81),(R Z4857 u124 124),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨Z2001,(R (R Z5616 u36 36) u100 100),Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6572,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3773,(R Z7685 u118 118),(R u79 Z344 79)⟩,⟨Z1280,(R Z5008 u76 76),Z1280,Z1280⟩,⟨(R (R u106 Z2188 106) u110 110),(R Z5860 u124 124),(R (R u106 Z2188 106) u110 110),(R (R u106 Z2188 106) u110 110)⟩,⟨(R u63 Z3037 63),Z6785,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4084 u36 36) u76 76) u100 100),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1445 u76 76) u124 124),Z5145,(R (R Z1445 u76 76) u124 124),(R (R Z1445 u76 76) u124 124)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6132,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3234 63),Z7015,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R (R Z7490 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),Z4720,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5507,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R Z2670 u36 36),(R (R (R Z6396 u24 24) u88 88) u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u1 Z213 1),Z3647,(R (R (R Z7557 u24 24) u88 88) u110 110),(R u1 Z213 1)⟩,⟨(R u82 Z1011 82),(R Z4904 u76 76),(R u82 Z1011 82),(R u82 Z1011 82)⟩,⟨Z2030,Z5704,Z2030,Z2030⟩,⟨(R Z2906 u118 118),Z6619,(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨Z394,Z3828,(R Z7719 u110 110),Z394⟩,⟨(R Z1309 u18 18),(R Z5047 u76 76),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨Z2230,Z5980,Z2230,Z2230⟩,⟨Z3091,Z6813,Z3091,Z3091⟩⟩,⟨⟨Z588,Z4168,Z588,Z588⟩,⟨Z1495,Z5184,Z1495,Z1495⟩,⟨(R Z2502 u110 110),(R (R Z6238 u24 24) u88 88),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨(R u127 Z3255 127),(R (R (R Z7091 u24 24) u88 88) u110 110),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3505,(R (R Z7509 u24 24) u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u15 Z768 15),Z4756,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1817,(R Z5531 u90 90),Z1817,Z1817⟩,⟨(R u49 Z2707 49),Z6464,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3697,Z7594,(R (R Z271 u22 22) u38 38)⟩,⟨Z1069,(R (R Z4952 u76 76) u90 90),Z1069,Z1069⟩,⟨Z2083,Z5751,Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6672,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z429,Z3862,Z7807,Z429⟩,⟨Z1382,Z5089,Z1382,Z1382⟩,⟨(R u106 Z2269 106),Z6031,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u127 Z3153 127),Z6889,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4372 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1528 86),(R Z5234 u90 90),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2527 113),(R (R Z6293 u24 24) u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3272 63),Z7125,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3560,(R (R Z7525 u24 24) u88 88),(R u65 Z128 65)⟩,⟨Z924,(R Z4811 u124 124),Z924,Z924⟩,⟨Z1913,(R Z5573 u90 90),Z1913,Z1913⟩,⟨(R (R Z2778 u22 22) u38 38),Z6536,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3743,Z7662,Z300⟩,⟨(R Z1176 u88 88),(R (R Z4975 u76 76) u90 90),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2135,(R (R Z5783 u36 36) u100 100),Z2135,Z2135⟩,⟨Z2987,Z6720,Z2987,Z2987⟩⟩,⟨⟨(R Z481 u42 42),Z3886,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1404,(R Z5114 u90 90),Z1404,Z1404⟩,⟨(R Z2344 u110 110),Z6079,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3196,(R (R Z6956 u24 24) u88 88),Z3196,Z3196⟩⟩,⟨⟨Z691,(R Z4464 u124 124),Z691,Z691⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5418 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2569 113),(R Z6343 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3324,(R (R Z7317 u24 24) u88 88),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3395,(R (R Z7410 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z734 15),(R (R (R Z4584 u36 36) u100 100) u124 124),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5469 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2635 113),(R (R Z6378 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3617,(R (R Z7545 u24 24) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z979,(R (R Z4863 u36 36) u100 100),Z979,Z979⟩,⟨Z2006,Z5649,Z2006,Z2006⟩,⟨Z2855,(R Z6588 u110 110),Z2855,Z2855⟩⟩,⟨⟨Z354,Z3795,(R Z7701 u110 110),Z354⟩,⟨(R (R Z1286 u81 81) u90 90),(R (R (R Z5015 u36 36) u76 76) u100 100),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2197,(R Z5868 u124 124),Z2197,Z2197⟩,⟨(R u127 Z3062 127),(R (R Z6795 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4108 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1456,(R (R Z5151 u36 36) u100 100),Z1456,Z1456⟩,⟨Z2454,Z6140,Z2454,Z2454⟩,⟨(R u63 Z3239 63),(R (R Z7054 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3455,(R (R (R Z7497 u24 24) u88 88) u110 110),(R u1 Z37 1)⟩,⟨(R u79 Z755 79),(R (R Z4737 u76 76) u90 90),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1787 u36 36),(R (R (R Z5511 u36 36) u90 90) u100 100),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2680,(R (R Z6400 u24 24) u88 88),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z227 65),Z3663,(R (R (R Z7561 u24 24) u88 88) u110 110),(R u65 Z227 65)⟩,⟨Z1023,(R Z4910 u76 76),Z1023,Z1023⟩,⟨Z2050,(R (R Z5709 u36 36) u100 100),Z2050,Z2050⟩,⟨(R Z2910 u88 88),Z6632,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z402 u88 88),Z3832,Z7724,(R Z402 u88 88)⟩,⟨(R Z1314 u18 18),(R (R Z5052 u76 76) u124 124),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2240,Z5991,Z2240,Z2240⟩,⟨Z3095,Z6823,Z3095,Z3095⟩⟩,⟨⟨Z618,(R Z4184 u124 124),Z618,Z618⟩,⟨Z1500,Z5189,Z1500,Z1500⟩,⟨(R u49 Z2509 49),Z6252,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3259 127),Z7100,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3517,(R (R Z7513 u24 24) u88 88),(R u1 Z89 1)⟩,⟨(R u79 Z792 79),Z4763,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1892 u38 38),(R (R Z5540 u90 90) u124 124),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2719 49),Z6475,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u86 Z276 86),Z3706,Z7634,(R u86 Z276 86)⟩,⟨(R u86 Z1110 86),(R (R (R Z4956 u36 36) u76 76) u100 100),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2104 u42 42),(R (R Z5765 u36 36) u100 100),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2953 113),(R Z6684 u118 118),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3868,(R Z7852 u118 118),(R u65 Z441 65)⟩,⟨Z1392,Z5099,Z1392,Z1392⟩,⟨Z2301,(R (R Z6045 u24 24) u88 88),Z2301,Z2301⟩,⟨(R u127 Z3164 127),(R (R Z6932 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R (R Z4383 u36 36) u90 90) u100 100),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u86 Z1535 86),Z5254,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u113 Z2532 113),Z6308,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3293 127),(R Z7165 u118 118),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z141,Z3572,(R (R (R Z7529 u24 24) u88 88) u118 118),Z141⟩,⟨Z941,(R (R (R Z4816 u36 36) u90 90) u100 100),Z941,Z941⟩,⟨(R u102 Z1957 102),(R Z5583 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2811 63),Z6544,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3756,(R Z7669 u110 110),(R u15 Z309 15)⟩,⟨Z1181,(R Z4980 u76 76),Z1181,Z1181⟩,⟨(R u106 Z2170 106),(R (R Z5787 u36 36) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R Z2991 u42 42),Z6730,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R Z485 u42 42),(R (R Z4012 u36 36) u100 100),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1408,Z5123,Z1408,Z1408⟩,⟨Z2352,(R Z6087 u110 110),Z2352,Z2352⟩,⟨Z3200,Z6974,Z3200,Z3200⟩⟩,⟨⟨Z695,Z4500,Z695,Z695⟩,⟨(R Z1627 u24 24),(R Z5430 u90 90),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R (R Z6352 u24 24) u88 88),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3328,Z7334,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3412,Z7431,(R u65 Z19 65)⟩,⟨(R u79 Z743 79),Z4636,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5486 u124 124),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2652,(R (R (R Z6387 u24 24) u88 88) u110 110),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z195 1),Z3632,(R (R Z7549 u24 24) u88 88),(R u1 Z195 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R (R Z4867 u36 36) u100 100),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨Z2013,Z5660,Z2013,Z2013⟩,⟨Z2870,Z6603,Z2870,Z2870⟩⟩,⟨⟨(R Z374 u24 24),Z3811,(R Z7710 u118 118),(R Z374 u24 24)⟩,⟨Z1292,(R (R (R (R Z5019 u36 36) u76 76) u100 100) u124 124),Z1292,Z1292⟩,⟨Z2210,(R Z5872 u124 124),Z2210,Z2210⟩,⟨Z3079,(R (R Z6799 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z574,Z4132,Z574,Z574⟩,⟨Z1470,(R (R (R Z5155 u36 36) u100 100) u124 124),Z1470,Z1470⟩,⟨Z2475,Z6152,Z2475,Z2475⟩,⟨(R u63 Z3247 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3463,(R (R Z7501 u24 24) u88 88),(R u1 Z44 1)⟩,⟨(R u15 Z760 15),(R (R (R Z4741 u36 36) u76 76) u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1808,(R (R Z5519 u90 90) u124 124),Z1808,Z1808⟩,⟨(R Z2696 u100 100),Z6416,(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3670,(R (R Z7565 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1048 u22 22),(R Z4918 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u102 Z2059 102),(R (R Z5714 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u49 Z2920 49),(R Z6647 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z3845,(R Z7729 u110 110),Z406⟩,⟨Z1356,(R Z5059 u90 90),Z1356,Z1356⟩,⟨Z2249,Z6003,Z2249,Z2249⟩,⟨(R u63 Z3125 63),(R Z6852 u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4213 u36 36) u100 100),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1506,(R Z5208 u90 90),Z1506,Z1506⟩,⟨(R u49 Z2515 49),Z6272,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3264,Z7111,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3525,(R (R Z7517 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4767,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1897,(R (R (R Z5546 u36 36) u90 90) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2744 113),Z6492,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u86 Z285 86),Z3724,Z7638,(R u86 Z285 86)⟩,⟨Z1141,(R (R Z4964 u76 76) u124 124),Z1141,Z1141⟩,⟨(R u106 Z2110 106),(R (R Z5775 u36 36) u100 100),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2961,(R (R Z6696 u110 110) u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),Z3878,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1396,(R Z5103 u90 90),Z1396,Z1396⟩,⟨Z2314,Z6052,Z2314,Z2314⟩,⟨Z3177,(R (R Z6948 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨Z676,(R Z4404 u90 90),Z676,Z676⟩,⟨Z1542,(R (R Z5272 u36 36) u100 100),Z1542,Z1542⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6316,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3300 127),(R (R Z7309 u24 24) u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨Z152,Z3579,(R (R Z7533 u24 24) u88 88),Z152⟩,⟨Z950,(R Z4823 u90 90),Z950,Z950⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5598 u36 36) u100 100),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R u63 Z2824 63),(R Z6555 u110 110),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3761,(R Z7674 u110 110),(R u15 Z320 15)⟩,⟨Z1242,(R (R Z4989 u76 76) u124 124),Z1242,Z1242⟩,⟨(R u106 Z2177 106),(R Z5826 u124 124),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨Z512,(R (R Z4065 u76 76) u90 90),Z512,Z512⟩,⟨Z1412,Z5133,Z1412,Z1412⟩,⟨(R (R Z2370 u38 38) u42 42),Z6107,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3216,(R Z6978 u110 110),Z3216,Z3216⟩⟩,⟨⟨Z709,(R (R Z4515 u36 36) u100 100),Z709,Z709⟩,⟨(R Z1631 u24 24),Z5439,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2596 49),(R (R Z6358 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3355,(R (R Z7398 u24 24) u88 88),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3418,Z7463,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R Z4688 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5503,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2662,(R (R Z6392 u24 24) u88 88),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z206 1),Z3639,(R (R (R Z7553 u24 24) u88 88) u110 110),(R u1 Z206 1)⟩,⟨Z1004,(R Z4899 u124 124),Z1004,Z1004⟩,⟨Z2025,(R (R (R Z5670 u36 36) u100 100) u124 124),Z2025,Z2025⟩,⟨(R Z2884 u24 24),Z6611,(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),Z3817,(R Z7714 u110 110),(R Z379 u24 24)⟩,⟨Z1300,(R Z5033 u76 76),Z1300,Z1300⟩,⟨Z2217,Z5954,Z2217,Z2217⟩,⟨Z3085,(R (R Z6803 u24 24) u88 88),Z3085,Z3085⟩⟩,⟨⟨Z581,Z4140,Z581,Z581⟩,⟨Z1480,Z5169,Z1480,Z1480⟩,⟨Z2479,(R Z6163 u118 118),Z2479,Z2479⟩,⟨(R u127 Z3251 127),(R (R Z7087 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,(R (R Z7505 u24 24) u88 88),(R u65 Z65 65)⟩,⟨(R u15 Z764 15),(R (R Z4749 u76 76) u124 124),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1812 u100 100),(R Z5524 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2700,Z6450,Z2700,Z2700⟩⟩,⟨⟨Z258,Z3686,Z7575,Z258⟩,⟨(R u86 Z1053 86),(R (R (R Z4927 u36 36) u76 76) u100 100),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u102 Z2070 102),Z5738,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u49 Z2929 49),(R Z6659 u110 110),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3858,(R Z7766 u118 118),(R u1 Z415 1)⟩,⟨Z1370,Z5068,Z1370,Z1370⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z6016 u110 110),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u63 Z3137 63),Z6875,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z643,(R Z4361 u124 124),Z643,Z643⟩,⟨Z1513,(R Z5224 u90 90),Z1513,Z1513⟩,⟨(R u49 Z2521 49),Z6284,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3268 63),Z7121,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3542,(R (R Z7521 u24 24) u88 88),(R u65 Z117 65)⟩,⟨(R u86 (R u82 Z903 82) 86),Z4802,(R u86 (R u82 Z903 82) 86),(R u86 (R u82 Z903 82) 86)⟩,⟨(R u102 Z1905 102),(R (R (R Z5550 u36 36) u90 90) u100 100),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2764,Z6507,Z2764,Z2764⟩⟩,⟨⟨(R u86 Z290 86),Z3733,Z7642,(R u86 Z290 86)⟩,⟨(R Z1153 u24 24),(R (R Z4968 u76 76) u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u106 Z2116 106),(R (R Z5779 u36 36) u100 100),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z2972,(R Z6712 u118 118),Z2972,Z2972⟩⟩,⟨⟨Z460,Z3882,Z460,Z460⟩,⟨Z1400,(R Z5109 u90 90),Z1400,Z1400⟩,⟨Z2339,Z6067,Z2339,Z2339⟩,⟨Z3188,(R (R Z6952 u24 24) u88 88),Z3188,Z3188⟩⟩,⟨⟨Z684,Z4424,Z684,Z684⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5276 u36 36) u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2544 49),Z6326,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,(R (R Z7313 u24 24) u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3593,(R (R (R Z7537 u24 24) u88 88) u118 118),(R Z164 u36 36)⟩,⟨Z961,Z4837,Z961,Z961⟩,⟨Z1977,(R (R Z5611 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2837 127),(R Z6563 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3765,(R Z7680 u118 118),(R u79 Z335 79)⟩,⟨Z1261,(R Z4999 u76 76),Z1261,Z1261⟩,⟨(R (R u106 Z2184 106) u110 110),(R Z5835 u124 124),(R (R u106 Z2184 106) u110 110),(R (R u106 Z2184 106) u110 110)⟩,⟨(R u63 Z3025 63),Z6774,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4076 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1425,Z5137,Z1425,Z1425⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6115 u24 24) u88 88),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3228 u110 110) u118 118),Z6987,(R (R Z3228 u110 110) u118 118),(R (R Z3228 u110 110) u118 118)⟩⟩,⟨⟨(R Z721 u110 110),(R (R Z4573 u36 36) u100 100),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1654 u88 88),(R (R Z5444 u36 36) u100 100),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u49 Z2610 49),(R (R Z6363 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3373,(R (R Z7402 u24 24) u88 88),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3392,(R (R (R Z7407 u24 24) u88 88) u110 110),(R u1 Z6 1)⟩,⟨(R u15 Z730 15),(R (R Z4580 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5465 u36 36) u100 100),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z6373 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z179,Z3614,(R (R (R Z7542 u24 24) u88 88) u110 110),Z179⟩,⟨(R Z969 u81 81),Z4858,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2002,Z5640,Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z6580,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3774,Z7686,(R u79 Z346 79)⟩,⟨(R (R Z1282 u81 81) u90 90),(R (R Z5010 u76 76) u124 124),(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2189,Z5863,Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6787,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4092 u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u124 124),(R Z5146 u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124),(R (R (R Z1446 u76 76) u90 90) u124 124)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6135,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3235 63),(R Z7018 u110 110),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3445,(R (R Z7491 u24 24) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u79 Z752 79),(R Z4729 u124 124),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1765,(R Z5508 u124 124),Z1765,Z1765⟩,⟨(R Z2671 u36 36),(R (R Z6397 u24 24) u88 88),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3649,(R (R Z7558 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R u82 Z1012 82),(R Z4906 u76 76),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z2038,(R Z5705 u124 124),Z2038,Z2038⟩,⟨(R (R Z2907 u88 88) u118 118),(R Z6623 u118 118),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨Z397,Z3829,Z7720,Z397⟩,⟨(R Z1310 u18 18),(R (R Z5049 u76 76) u124 124),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2236,Z5984,Z2236,Z2236⟩,⟨Z3092,Z6818,Z3092,Z3092⟩⟩,⟨⟨Z589,Z4172,Z589,Z589⟩,⟨Z1496,(R Z5185 u124 124),Z1496,Z1496⟩,⟨(R Z2503 u110 110),(R (R Z6240 u24 24) u88 88),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨(R u127 Z3256 127),(R (R Z7092 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R (R (R Z7510 u24 24) u88 88) u118 118),(R u65 Z70 65)⟩,⟨(R u79 Z786 79),Z4757,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1871,(R (R (R Z5532 u36 36) u90 90) u100 100),Z1871,Z1871⟩,⟨(R u49 Z2712 49),Z6472,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3701,Z7617,(R (R Z272 u22 22) u38 38)⟩,⟨(R Z1075 u81 81),(R Z4953 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2095,(R (R Z5762 u36 36) u100 100),Z2095,Z2095⟩,⟨(R u113 Z2946 113),(R Z6675 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3863,(R Z7832 u118 118),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z5092 u36 36) u100 100),Z1388,Z1388⟩,⟨(R (R (R Z2293 u76 76) u100 100) u124 124),Z6039,(R (R (R Z2293 u76 76) u100 100) u124 124),(R (R (R Z2293 u76 76) u100 100) u124 124)⟩,⟨(R u127 Z3154 127),Z6894,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4376 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1529,(R (R Z5237 u36 36) u100 100),Z1529,Z1529⟩,⟨(R u113 Z2528 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3273 63),(R Z7154 u110 110),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3563,(R (R Z7526 u24 24) u88 88),(R u65 Z129 65)⟩,⟨Z935,(R Z4813 u90 90),Z935,Z935⟩,⟨Z1923,(R Z5577 u90 90),Z1923,Z1923⟩,⟨(R (R Z2779 u22 22) u38 38),Z6539,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z302 15),Z3745,(R Z7665 u118 118),(R u15 Z302 15)⟩,⟨(R Z1177 u88 88),(R (R Z4976 u76 76) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2164 106),(R (R (R Z5784 u36 36) u100 100) u124 124),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z2988 u42 42),Z6725,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z3934 u36 36) u100 100),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1405,Z5115,Z1405,Z1405⟩,⟨(R Z2345 u110 110),Z6080,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3197,(R (R (R Z6957 u24 24) u88 88) u118 118),Z3197,Z3197⟩⟩,⟨⟨Z692,Z4468,Z692,Z692⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5420 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2570 113),Z6348,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3325,(R (R (R Z7318 u24 24) u88 88) u118 118),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3397,Z7426,(R u1 Z12 1)⟩,⟨(R u15 Z735 15),(R (R Z4585 u36 36) u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5470 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2636 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3618,(R (R Z7546 u24 24) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨Z980,(R (R Z4864 u36 36) u100 100),Z980,Z980⟩,⟨Z2007,(R Z5650 u124 124),Z2007,Z2007⟩,⟨Z2859,(R Z6595 u118 118),Z2859,Z2859⟩⟩,⟨⟨Z360,Z3797,Z7702,Z360⟩,⟨(R Z1287 u81 81),(R (R (R Z5016 u36 36) u76 76) u100 100),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2198,(R Z5869 u124 124),Z2198,Z2198⟩,⟨(R u127 Z3063 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z567,(R Z4112 u76 76),Z567,Z567⟩,⟨Z1465,(R (R Z5152 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2465,Z6143,Z2465,Z2465⟩,⟨(R u63 Z3241 63),(R (R Z7068 u24 24) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R (R Z7498 u24 24) u88 88),(R u1 Z39 1)⟩,⟨(R u79 Z757 79),(R Z4738 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R Z5515 u90 90),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2686,Z6408,Z2686,Z2686⟩⟩,⟨⟨(R u65 Z232 65),Z3665,(R (R (R (R Z7562 u24 24) u88 88) u110 110) u118 118),(R u65 Z232 65)⟩,⟨Z1038,(R (R (R Z4911 u36 36) u76 76) u100 100),Z1038,Z1038⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5711 u36 36) u100 100),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R (R Z2911 u88 88) u118 118),Z6636,(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R Z403 u88 88),Z3841,Z7726,(R Z403 u88 88)⟩,⟨Z1341,(R Z5053 u76 76),Z1341,Z1341⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨Z3096,(R Z6825 u110 110),Z3096,Z3096⟩⟩,⟨⟨(R u15 Z619 15),Z4188,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1501,(R Z5190 u124 124),Z1501,Z1501⟩,⟨(R u49 Z2510 49),Z6256,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3260 127),Z7104,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3521,(R (R Z7514 u24 24) u88 88),(R u1 Z90 1)⟩,⟨(R u79 Z793 79),Z4764,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R Z1893 u38 38),(R Z5541 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2738 113),Z6476,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u86 Z281 86),Z3716,Z7635,(R u86 Z281 86)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z4961 u76 76),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨(R Z2105 u42 42),(R (R (R Z5766 u36 36) u100 100) u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2955 113),Z6688,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3873,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R Z5100 u124 124),Z1393,Z1393⟩,⟨Z2302,(R (R Z6046 u24 24) u88 88),Z2302,Z2302⟩,⟨(R u127 Z3165 127),Z6934,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4384 u36 36) u90 90) u100 100),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1536,(R (R Z5258 u36 36) u100 100),Z1536,Z1536⟩,⟨(R u113 Z2534 113),Z6310,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),(R (R Z7293 u24 24) u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z146,Z3574,(R (R Z7530 u24 24) u88 88),Z146⟩,⟨Z943,(R Z4818 u90 90),Z943,Z943⟩,⟨(R u102 Z1963 102),(R Z5585 u90 90),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u63 Z2814 63),Z6547,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z314 15),Z3758,(R Z7671 u118 118),(R u15 Z314 15)⟩,⟨Z1235,(R (R (R Z4981 u36 36) u76 76) u100 100),Z1235,Z1235⟩,⟨(R u106 Z2171 106),(R (R (R Z5788 u36 36) u100 100) u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u106 Z2997 106),(R (R Z6734 u24 24) u88 88),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u106 Z492 106),Z4036,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1409,Z5126,Z1409,Z1409⟩,⟨Z2358,Z6090,Z2358,Z2358⟩,⟨Z3201,Z6975,Z3201,Z3201⟩⟩,⟨⟨Z697,(R Z4508 u124 124),Z697,Z697⟩,⟨(R Z1628 u24 24),(R (R Z5433 u36 36) u100 100),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 (R u82 Z2577 82) 113),(R (R Z6353 u24 24) u88 88),(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3351,(R Z7349 u110 110),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3413,Z7436,(R u65 Z20 65)⟩,⟨(R u79 Z744 79),(R Z4644 u124 124),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1712,Z5495,Z1712,Z1712⟩,⟨Z2654,(R (R (R Z6388 u24 24) u88 88) u110 110),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z199 1),Z3633,(R (R (R Z7550 u24 24) u88 88) u118 118),(R u1 Z199 1)⟩,⟨(R u82 Z998 82),(R Z4881 u124 124),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨Z2015,(R (R Z5667 u36 36) u100 100),Z2015,Z2015⟩,⟨Z2871,Z6604,Z2871,Z2871⟩⟩,⟨⟨(R Z376 u24 24),Z3813,Z7711,(R Z376 u24 24)⟩,⟨Z1294,(R (R (R Z5020 u36 36) u76 76) u100 100),Z1294,Z1294⟩,⟨Z2211,Z5882,Z2211,Z2211⟩,⟨Z3081,(R (R Z6800 u24 24) u88 88),Z3081,Z3081⟩⟩,⟨⟨Z576,(R Z4133 u90 90),Z576,Z576⟩,⟨Z1471,(R (R Z5156 u36 36) u100 100),Z1471,Z1471⟩,⟨Z2476,(R Z6155 u110 110),Z2476,Z2476⟩,⟨(R u127 Z3248 127),(R (R Z7084 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3464,(R (R Z7502 u24 24) u88 88),(R u65 Z62 65)⟩,⟨(R u15 Z761 15),(R Z4743 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1809,(R Z5520 u90 90),Z1809,Z1809⟩,⟨(R (R Z2697 u100 100) u124 124),Z6419,(R (R Z2697 u100 100) u124 124),(R (R Z2697 u100 100) u124 124)⟩⟩,⟨⟨Z244,Z3680,(R (R (R Z7566 u24 24) u88 88) u118 118),Z244⟩,⟨Z1049,(R (R Z4919 u76 76) u124 124),Z1049,Z1049⟩,⟨(R u102 Z2060 102),(R (R (R Z5715 u36 36) u100 100) u124 124),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u49 Z2921 49),(R Z6648 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3847,(R Z7730 u118 118),(R u1 Z408 1)⟩,⟨Z1364,Z5061,Z1364,Z1364⟩,⟨Z2252,Z6008,Z2252,Z2252⟩,⟨(R u63 Z3126 63),(R Z6859 u110 110),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4215 u36 36) u100 100),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1507,(R (R Z5212 u36 36) u100 100),Z1507,Z1507⟩,⟨(R u49 Z2516 49),Z6276,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3265 63),(R Z7114 u110 110),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3536,(R (R (R Z7518 u24 24) u88 88) u110 110),(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4770 u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1899 102),(R (R (R Z5547 u36 36) u90 90) u100 100),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2745 113),Z6495,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u86 Z287 86),Z3725,(R Z7639 u110 110),(R u86 Z287 86)⟩,⟨Z1142,(R Z4965 u76 76),Z1142,Z1142⟩,⟨(R u106 Z2112 106),(R (R Z5776 u36 36) u100 100),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z2965,(R Z6700 u110 110),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z3879,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1397,(R Z5104 u90 90),Z1397,Z1397⟩,⟨Z2318,Z6054,Z2318,Z2318⟩,⟨Z3182,(R (R Z6949 u24 24) u88 88),Z3182,Z3182⟩⟩,⟨⟨Z677,(R Z4408 u90 90),Z677,Z677⟩,⟨(R u86 Z1546 86),(R (R Z5273 u36 36) u100 100),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨Z2541,Z6319,Z2541,Z2541⟩,⟨(R Z3316 u124 124),(R (R Z7310 u24 24) u88 88),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩⟩,⟨⟨⟨Z158,Z3587,(R (R Z7534 u24 24) u88 88),Z158⟩,⟨Z951,(R Z4825 u90 90),Z951,Z951⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z5602,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R u63 Z2826 63),(R Z6556 u110 110),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3762,(R Z7676 u118 118),(R u79 Z328 79)⟩,⟨Z1248,(R Z4991 u76 76),Z1248,Z1248⟩,⟨(R u106 Z2178 106),Z5827,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u63 Z3019 63),(R Z6744 u110 110),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4067 u76 76) u90 90),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1413,Z5134,Z1413,Z1413⟩,⟨(R (R Z2373 u38 38) u42 42),Z6108,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨(R (R Z3224 u110 110) u118 118),Z6979,(R (R Z3224 u110 110) u118 118),(R (R Z3224 u110 110) u118 118)⟩⟩,⟨⟨Z718,(R (R Z4516 u36 36) u100 100),Z718,Z718⟩,⟨Z1644,Z5440,Z1644,Z1644⟩,⟨(R u49 Z2597 49),(R (R Z6360 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3357,(R (R Z7399 u24 24) u88 88),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3420,Z7467,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),Z4696,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5504 u124 124),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2665,(R (R (R Z6393 u24 24) u88 88) u118 118),Z2665,Z2665⟩⟩,⟨⟨(R u1 Z207 1),Z3641,(R (R Z7554 u24 24) u88 88),(R u1 Z207 1)⟩,⟨Z1005,Z4900,Z1005,Z1005⟩,⟨Z2027,(R (R Z5671 u36 36) u100 100),Z2027,Z2027⟩,⟨(R Z2885 u24 24),Z6612,(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z383,Z3820,Z7715,Z383⟩,⟨Z1301,(R Z5042 u76 76),Z1301,Z1301⟩,⟨Z2218,Z5955,Z2218,Z2218⟩,⟨Z3086,(R (R (R Z6804 u24 24) u88 88) u118 118),Z3086,Z3086⟩⟩,⟨⟨Z583,Z4144,Z583,Z583⟩,⟨Z1490,(R Z5170 u124 124),Z1490,Z1490⟩,⟨Z2497,(R Z6164 u118 118),Z2497,Z2497⟩,⟨(R u127 Z3252 127),(R (R Z7088 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R (R Z7506 u24 24) u88 88),(R u65 Z66 65)⟩,⟨(R u15 Z765 15),Z4751,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1813 u100 100),(R Z5527 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2701 49),Z6452,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R Z268 u22 22),Z3688,(R Z7576 u118 118),(R Z268 u22 22)⟩,⟨(R u86 Z1057 86),(R Z4932 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u102 Z2071 102),Z5746,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u49 Z2932 49),(R Z6660 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3859,Z7767,(R u1 Z423 1)⟩,⟨Z1371,Z5069,Z1371,Z1371⟩,⟨(R Z2265 u42 42),(R Z6023 u118 118),(R Z2265 u42 42),(R Z2265 u42 42)⟩,⟨(R u63 Z3140 63),(R Z6876 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4363 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R (R (R Z5225 u36 36) u90 90) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2524 49),(R Z6287 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3269 63),Z7122,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3543,(R (R Z7522 u24 24) u88 88),(R u65 Z118 65)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R Z4803 u36 36) u100 100),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1906 102),(R Z5562 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2775 u22 22),Z6516,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u102 Z291 102),Z3735,Z7647,(R u102 Z291 102)⟩,⟨(R Z1154 u24 24),(R (R (R (R Z4969 u36 36) u76 76) u90 90) u100 100),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2119 106),(R (R Z5780 u36 36) u100 100),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2976,Z6713,Z2976,Z2976⟩⟩,⟨⟨Z462,Z3883,Z462,Z462⟩,⟨Z1401,(R Z5110 u90 90),Z1401,Z1401⟩,⟨Z2341,Z6068,Z2341,Z2341⟩,⟨Z3191,(R (R Z6953 u24 24) u88 88),Z3191,Z3191⟩⟩,⟨⟨Z688,(R (R Z4432 u36 36) u100 100),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5303,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2546 49),Z6328,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R (R Z7314 u24 24) u88 88),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3595,(R (R Z7538 u24 24) u88 88),(R Z165 u36 36)⟩,⟨(R Z964 u81 81),(R (R Z4849 u36 36) u100 100),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨Z1978,(R (R Z5613 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u127 Z2840 127),(R Z6564 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3767,Z7681,(R u79 Z340 79)⟩,⟨Z1273,(R Z5001 u76 76),Z1273,Z1273⟩,⟨(R (R u106 Z2185 106) u110 110),Z5853,(R (R u106 Z2185 106) u110 110),(R (R u106 Z2185 106) u110 110)⟩,⟨(R u63 Z3030 63),(R Z6775 u110 110),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4080 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R (R Z1441 u76 76) u90 90),(R (R Z5138 u36 36) u100 100),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6116 u24 24) u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R (R Z3229 u110 110) u118 118),(R Z6988 u110 110),(R (R Z3229 u110 110) u118 118),(R (R Z3229 u110 110) u118 118)⟩⟩,⟨⟨(R Z722 u110 110),(R (R Z4575 u36 36) u100 100),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1655,Z5450,Z1655,Z1655⟩,⟨(R u113 Z2621 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3375,(R (R Z7403 u24 24) u88 88),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38120 ok38120)
