import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s37450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244363) (lf 127550328864776) (lf 57349)) (node (lf 15906349229) (lf 1117010368419266646) (lf 8707809066472044118084) (lf 15906349229)) (node (lf 133605361377491) (lf 954858784151732270) (lf 133605361377491) (lf 133605361377491)) (node (lf 7584211023) (lf 105014367027236) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892706439) (lf 3187075) (lf 882795692824231972) (lf 13892706439)) (node (lf 101717107957927) (lf 8043618171436002656284) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191345281055680184474) (lf 131954818023476) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905641205973) (lf 1004411580500721714) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 221207) (lf 1134999476013858856) (lf 8117513239619590307878) (lf 221207)) (node (lf 103916399599773) (lf 927833887449972776) (lf 103916399599773) (lf 103916399599773)) (node (lf 1892581) (lf 138551887888460) (lf 1892581) (lf 1892581)) (node (lf 68727329366077) (lf 122608834773062) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 2751782921) (lf 138549404860468) (lf 8560136028093227171896) (lf 2751782921)) (node (lf 58829979623499) (lf 1008900880973856812) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404841) (lf 9150666041026793046100) (lf 132506789404841) (lf 132506789404841)) (node (lf 3440925) (lf 1044925280483049480) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335435) (lf 3490135) (lf 8117315080136474017828) (lf 1335435)) (node (lf 8781505959233624260750) (lf 6420223628153316507676) (lf 990900775847395398) (lf 8781505959233624260750)) (node (lf 64327672078421) (lf 8855274920576303972398) (lf 64327672078421) (lf 64327672078421)) (node (lf 7584194665) (lf 860290894061338662) (lf 7584194665) (lf 7584194665))) (node (node (lf 1745043) (lf 878294296783290396) (lf 8707773020082839044132) (lf 1745043)) (node (lf 8120639543) (lf 981870486714155036) (lf 8120639543) (lf 8120639543)) (node (lf 68725987057749) (lf 1008922871206674484) (lf 68725987057749) (lf 68725987057749)) (node (lf 16712130743) (lf 1004411580903374904) (lf 16712130743) (lf 16712130743))) (node (node (lf 303139) (lf 927848737165393964) (lf 846770194340085802) (lf 303139)) (node (lf 565315) (lf 981894681204572200) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 1008926176720978010) (lf 7315726437) (lf 7315726437)) (node (lf 139104664395965) (lf 1098989372571549770) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 128105521160357) (lf 963877535123947578) (lf 945857082723811384) (lf 128105521160357)) (node (lf 59928820162629) (lf 7822257251347178405932) (lf 59928820162629) (lf 59928820162629)) (node (lf 8855486620552901755048) (lf 105014366601224) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3309863) (lf 882803388063301640) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13356032135) (lf 3195235) (lf 6789203550022498926628) (lf 13356032135)) (node (lf 63225878437907) (lf 774704902915325980) (lf 1044949469739286608) (lf 63225878437907)) (node (lf 65426915254355) (lf 8855364992568851546158) (lf 65426915254355) (lf 65426915254355)) (node (lf 7852679251) (lf 1044957720237375526) (lf 7852679251) (lf 7852679251))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 1098968476817227812) (lf 1269787)) (node (lf 11585104750433446215706) (lf 9150593952646429409308) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1135030266232520916) (lf 837769591349788726) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 113643749955258445950812216) (lf 1004413780195098684) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 94569275629730) (lf 95668450787374) (lf 8707908131370195288106) (lf 94569275629730)) (node (lf 1026937276696404162) (lf 9150539916047970631720) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906676901) (lf 981901273039798348) (lf 15906676901) (lf 15906676901)) (node (lf 2023647) (lf 1099000918718709842) (lf 2023647) (lf 2023647))) (node (node (lf 102816082665643) (lf 131954818703472) (lf 891816086218522684) (lf 102816082665643)) (node (lf 8781650092566125297862) (lf 954857684640301100) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15772246187) (lf 111063492804616) (lf 15772246187) (lf 15772246187)) (node (lf 3424565) (lf 882808885621522440) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11476787339) (lf 3441009) (lf 8707691955289546227748) (lf 11476787339)) (node (lf 64324987412517) (lf 109961632186396) (lf 9003056064037875679324) (lf 64324987412517)) (node (lf 1549304248486510676) (lf 109963377033268) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 68727329415221) (lf 105014769680426) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1279072873855819802) (lf 837761900606865448) (lf 7231970444888118886438) (lf 1279072873855819802)) (node (lf 4094124077) (lf 9150359772062875484200) (lf 4094124077) (lf 4094124077)) (node (lf 53332555800657) (lf 1135017069743407162) (lf 53332555800657) (lf 53332555800657)) (node (lf 114248065300118170422165562) (lf 1004417079266902084) (lf 114248065300118170422165562) (lf 114248065300118170422165562))) (node (node (lf 127005875314855) (lf 1116999921649516590) (lf 8560172053591711318066) (lf 127005875314855)) (node (lf 7896134315035445444742) (lf 783720898263105580) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257863) (lf 1117024657037197388) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 1062977070374420584) (lf 3162371) (lf 3162371))) (node (node (lf 33538124898341) (lf 954876383787122766) (lf 1098981670956761148) (lf 33538124898341)) (node (lf 15101206729) (lf 9150548925446248644652) (lf 15101206729) (lf 15101206729)) (node (lf 110016824868412175078228012) (lf 860280998322323492) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3506497) (lf 1062958370958917640) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 548869) (lf 3408207) (lf 1098999263142838280) (lf 548869)) (node (lf 7449468971) (lf 1080983770423492698) (lf 1062957271447437380) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 1080959575597154350) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16175194343) (lf 1044940127917113380) (lf 16175194343) (lf 16175194343))) (node (node (lf 1204243) (lf 3391869) (lf 9002893903664964468772) (lf 1204243)) (node (lf 100617327796375) (lf 109961632383004) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810525) (lf 116553870311476) (lf 1810525) (lf 1810525)) (node (lf 1117027414004498644) (lf 122607492595762) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269903) (lf 94568939159596) (lf 8707908129171172032550) (lf 1269903)) (node (lf 103916332482716) (lf 1080956277062271016) (lf 103916332482716) (lf 103916332482716)) (node (lf 1876131) (lf 1135020369217814606) (lf 1876131) (lf 1876131)) (node (lf 114852675792889672658419772) (lf 1062958376529264710) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3825541157) (lf 927848737836482614) (lf 882806687940509752) (lf 3825541157)) (node (lf 1053962173398212802) (lf 6863008545114027376684) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 136905372803301) (lf 9298140915524447191126) (lf 136905372803301) (lf 136905372803301)) (node (lf 3490079) (lf 846767993437601800) (lf 3490079) (lf 3490079)))) (node (node (node (lf 873787397950750854) (lf 3359067) (lf 6789167521225479897124) (lf 873787397950750854)) (node (lf 385065) (lf 7600815248872875294748) (lf 936859779073704010) (lf 385065)) (node (lf 134705007206611) (lf 963880283097710638) (lf 134705007206611) (lf 134705007206611)) (node (lf 7584161873) (lf 891817740720455718) (lf 7584161873) (lf 7584161873))) (node (node (lf 5838921751) (lf 89620667072540) (lf 8117504231320823922724) (lf 5838921751)) (node (lf 8120639529) (lf 1134992876326453276) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057693) (lf 1008923970718318644) (lf 68725987057693) (lf 68725987057693)) (node (lf 16577781943) (lf 105015709204536) (lf 16577781943) (lf 16577781943))) (node (node (lf 1351843) (lf 1008900880973791267) (lf 9002857878166480322602) (lf 1351843)) (node (lf 1614019) (lf 1135017068535447592) (lf 1614019) (lf 1614019)) (node (lf 7852630117) (lf 1080987069293920352) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054572732) (lf 122609505861712) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1044936279962468516) (lf 1080971125435793466) (lf 1062950674377670712) (lf 1044936279962468516)) (node (lf 12249124504285802504266) (lf 9150422824656682041388) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1925227) (lf 105014769303560) (lf 1925227) (lf 1925227)) (node (lf 3244331) (lf 945853783786012680) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1188972292462395396) (lf 3178857) (lf 801730899531415588) (lf 1188972292462395396)) (node (lf 133603213631667) (lf 9150359765465805717532) (lf 9003074071839315427408) (lf 133603213631667)) (node (lf 135804116164807) (lf 9150539919346505515054) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846332147) (lf 1099000915765919782) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537361555) (lf 1116982328255512604) (lf 8707908128071660404772) (lf 10537361555)) (node (lf 138001394393259) (lf 6420241649148895789096) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135028616763703452) (lf 1117002670965456950) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 136905775554745) (lf 122608163684412) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 125355869642914) (lf 95668450983982) (lf 9002839868166017318962) (lf 125355869642914)) (node (lf 1630279) (lf 9150548923247225389096) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 1135023662652096588) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1827007) (lf 127558314950744) (lf 1827007) (lf 1827007))) (node (node (lf 129205167038635) (lf 138551888470140) (lf 909830484728037436) (lf 129205167038635)) (node (lf 8781650092016033906830) (lf 1080958476085723180) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712141) (lf 12818513928) (lf 62129722712141) (lf 62129722712141)) (node (lf 3506487) (lf 990895278289027080) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13624500363) (lf 3178869) (lf 7453331372673524531236) (lf 13624500363)) (node (lf 64325524299813) (lf 981870486713958428) (lf 64325524299813) (lf 64325524299813)) (node (lf 67626206978123) (lf 109963645501492) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329169461) (lf 1044940128319766570) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1279072875734892573) (lf 92369916100648) (lf 8117414160427787976742) (lf 1279072875734892573)) (node (lf 33539064504349) (lf 6862972514117985091624) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095471648) (lf 1135009369000869946) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 16980598971) (lf 1044942878508122180) (lf 16980598971) (lf 16980598971))) (node (node (lf 127005875298439) (lf 13423370292) (lf 8707773027779420438578) (lf 127005875298439)) (node (lf 114912455614661) (lf 8264925065921484406828) (lf 114912455614661) (lf 114912455614661)) (node (lf 16577781959) (lf 8043744299713359953998) (lf 16577781959) (lf 16577781959)) (node (lf 3285391) (lf 1099008066416705644) (lf 3285391) (lf 3285391))) (node (node (lf 7315234853) (lf 1117005970372755534) (lf 8707908141265799938108) (lf 7315234853)) (node (lf 1728595) (lf 9150566939844758159404) (lf 1728595) (lf 1728595)) (node (lf 139104127639725) (lf 860288694903832612) (lf 139104127639725) (lf 139104127639725)) (node (lf 3195205) (lf 111056580591624) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 548875) (lf 3211601) (lf 6272640672762163413028) (lf 548875)) (node (lf 96218744414351) (lf 1080987068958376032) (lf 9003056050843736145988) (lf 96218744414351)) (node (lf 1744981) (lf 900819992709611566) (lf 1744981) (lf 1744981)) (node (lf 16040943791) (lf 1098983323445657636) (lf 16040943791) (lf 16040943791))) (node (node (lf 1466515) (lf 3359103) (lf 8117459195324550135844) (lf 1466515)) (node (lf 9076653869361651925142) (lf 981894680399265820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332555816989) (lf 136347495530548) (lf 53332555816989) (lf 53332555816989)) (node (lf 8121147507) (lf 1044957721042681906) (lf 8121147507) (lf 8121147507))) (node (node (lf 1564823) (lf 878301994438541356) (lf 6936804527508742930474) (lf 1564823)) (node (lf 1135011022429847708) (lf 8855256902879259574312) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892515) (lf 1080980472224153684) (lf 1892515) (lf 1892515)) (node (lf 114852675792886373586534460) (lf 1004417079669555274) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 57728185999397) (lf 1080963977066709046) (lf 891813887195267128) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 7896026213243641315372) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 136904835899561) (lf 9150593986731289870426) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227941) (lf 1044926379994693640) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3375457) (lf 7453250307880231714852) (lf 1105927)) (node (lf 925741) (lf 8855193845887406506012) (lf 9002956974950468698186) (lf 925741)) (node (lf 16443416787) (lf 1117002670428586030) (lf 16443416787) (lf 16443416787)) (node (lf 132507192074449) (lf 936853736994242598) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1761431) (lf 878304192388087836) (lf 945846087607533604) (lf 1761431)) (node (lf 16711622825) (lf 8265096193911231774748) (lf 16711622825) (lf 16711622825)) (node (lf 139103322218715) (lf 1117012562409111604) (lf 139103322218715) (lf 139103322218715)) (node (lf 70926621122665) (lf 1044940129259290680) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 1351717) (lf 1080958476085461027) (lf 8707746001783609655338) (lf 1351717)) (node (lf 1613893) (lf 1008898681950797864) (lf 1613893) (lf 1613893)) (node (lf 7852564517) (lf 1135039060915486832) (lf 7852564517) (lf 7852564517)) (node (lf 1056887) (lf 115461539430482) (lf 1056887) (lf 1056887))) (node (node (lf 32438747504683) (lf 13423370316) (lf 9003074058645175894072) (lf 32438747504683)) (node (lf 61028331806791) (lf 954873083708735532) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040960235) (lf 105015708942344) (lf 16040960235) (lf 16040960235)) (node (lf 3178801) (lf 1062947375842476040) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1138699) (lf 3342697) (lf 9002812838871671652388) (lf 1138699)) (node (lf 1089971177395601554) (lf 900815593455075356) (lf 9003002015344788996178) (lf 1089971177395601554)) (node (lf 1108007568553951382) (lf 9150566940944269787182) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880243) (lf 1004406082405629994) (lf 16577880243) (lf 16577880243))) (node (node (lf 12550627475) (lf 774711505823563816) (lf 8707628905994274553894) (lf 12550627475)) (node (lf 138001260044443) (lf 900814494748737576) (lf 138001260044443) (lf 138001260044443)) (node (lf 778331) (lf 9150548930943806783542) (lf 778331) (lf 778331)) (node (lf 1121531563521933496) (lf 1044957721713770556) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 88858040197222780681601030) (lf 954858789453594670) (lf 846774592386596914) (lf 88858040197222780681601030)) (node (lf 113812943986823) (lf 9150593959243499175976) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274567) (lf 1117010363385823308) (lf 7047274567) (lf 7047274567)) (node (lf 8658067553) (lf 134155384815704) (lf 8658067553) (lf 8658067553))) (node (node (lf 8633913991695816810658) (lf 123156241842252) (lf 9002920938456868274236) (lf 8633913991695816810658)) (node (lf 62128917192783) (lf 8855364991469339918380) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727060930637) (lf 127556167467016) (lf 68727060930637) (lf 68727060930637)) (node (lf 3440955) (lf 936856480001851400) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11544002698) (lf 3252619) (lf 8117414159328276348964) (lf 11544002698)) (node (lf 1499191) (lf 1134992876326256668) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 1116994970222805044) (lf 121510733439179) (lf 121510733439179)) (node (lf 112434528969722038816768052) (lf 1098983323848310826) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 14832345243) (lf 963877533915988008) (lf 7674728331454972461094) (lf 14832345243)) (node (lf 4094074909) (lf 8264925063722461151272) (lf 4094074909) (lf 4094074909)) (node (lf 15101313232) (lf 9298239979323086733370) (lf 15101313232) (lf 15101313232)) (node (lf 16846250171) (lf 1098986074036666436) (lf 16846250171) (lf 16846250171))) (node (node (lf 8486322021408760414342) (lf 117660831105076) (lf 990889780731117618) (lf 8486322021408760414342)) (node (lf 114362699792580) (lf 819749693805723692) (lf 114362699792580) (lf 114362699792580)) (node (lf 66528037642341) (lf 8855446074954330406990) (lf 66528037642341) (lf 66528037642341)) (node (lf 3178761) (lf 828752495148040200) (lf 3178761) (lf 3178761))) (node (node (lf 11611234469) (lf 1008922877850550356) (lf 9002902928456405270596) (lf 11611234469)) (node (lf 50033618214931) (lf 9298167914032467279916) (lf 50033618214931) (lf 50033618214931)) (node (lf 139104127590573) (lf 882810541331480612) (lf 139104127590573) (lf 139104127590573)) (node (lf 3342661) (lf 990906273405468680) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 7305658340891777351716) (lf 1204359)) (node (lf 855780147877691534) (lf 1117024662070427760) (lf 8707773038774536716358) (lf 855780147877691534)) (node (lf 51132995625029) (lf 9150404811357684154414) (lf 51132995625029) (lf 51132995625029)) (node (lf 8855513644349823500462) (lf 860285396503117862) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 12013756563) (lf 3473791) (lf 7748542328248197529636) (lf 12013756563)) (node (lf 3825655861) (lf 1135017067730141212) (lf 3825655861) (lf 3825655861)) (node (lf 68725718605901) (lf 1080977167783411764) (lf 68725718605901) (lf 68725718605901)) (node (lf 7986667575) (lf 1099000916571226162) (lf 7986667575) (lf 7986667575))) (node (node (lf 999903581216882830) (lf 109964250415148) (lf 7231970447087142141994) (lf 999903581216882830)) (node (lf 1564847) (lf 9297996775047603634216) (lf 1564847) (lf 1564847)) (node (lf 1990851) (lf 1008923977697722454) (lf 1990851) (lf 1990851)) (node (lf 139105067180221) (lf 1004423676739420234) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 7046766601) (lf 109964250529850) (lf 936849883469054008) (lf 7046766601)) (node (lf 51132458688581) (lf 9150404810258172526636) (lf 51132458688581) (lf 51132458688581)) (node (lf 132506789159081) (lf 9150666047623862812768) (lf 132506789159081) (lf 132506789159081)) (node (lf 3162407) (lf 936842186350477320) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208351879) (lf 3490145) (lf 8117333094534983532580) (lf 11208351879)) (node (lf 32439284441139) (lf 774704901304713244) (lf 9003074068540780544074) (lf 32439284441139)) (node (lf 16443416773) (lf 1008901980485681198) (lf 16443416773) (lf 16443416773)) (node (lf 132507124990160) (lf 122606687289382) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 14429642887) (lf 927848736091652124) (lf 9002956954059747770404) (lf 14429642887)) (node (lf 67624059232307) (lf 8855401011470265925660) (lf 67624059232307) (lf 67624059232307)) (node (lf 139103322218709) (lf 1135030259721961524) (lf 139103322218709) (lf 139103322218709)) (node (lf 66528305946681) (lf 882810542942093372) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 88255274378863047984037892) (lf 1116987276527599660) (lf 936842186887659562) (lf 88255274378863047984037892)) (node (lf 11953940561512599404548) (lf 8855364989270316662824) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241477) (lf 981897974504865868) (lf 15638241477) (lf 15638241477)) (node (lf 2056431) (lf 1044957723190165586) (lf 2056431) (lf 2056431))) (node (node (lf 90068884532267570048622626) (lf 117661167542358) (lf 8117450201319434911804) (lf 90068884532267570048622626)) (node (lf 114912858300615) (lf 1080973873275338796) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040943819) (lf 107764957872136) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 101160975794184) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1171595) (lf 3309933) (lf 7453313358275015016484) (lf 1171595)) (node (lf 31339638579237) (lf 8855220867485170778140) (lf 1044956066809086040) (lf 31339638579237)) (node (lf 66526426882133) (lf 9298167915131978907694) (lf 66526426882133) (lf 66526426882133)) (node (lf 9224480056519836713138) (lf 1004411579963850794) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14698373275) (lf 92369915904040) (lf 6936804525309719674918) (lf 14698373275)) (node (lf 9224227824150619963546) (lf 7895981175048344272936) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 954873084648259642) (lf 1827035) (lf 1827035)) (node (lf 2056315) (lf 1099000917242314812) (lf 2056315) (lf 2056315))) (node (node (lf 100617059377319) (lf 1008913530592428078) (lf 7305793456577180106802) (lf 100617059377319)) (node (lf 118211393151111) (lf 783720896652492844) (lf 118211393151111) (lf 118211393151111)) (node (lf 7986798631) (lf 1135026961187029068) (lf 7986798631) (lf 7986798631)) (node (lf 1056889) (lf 1062972122370768988) (lf 1056889) (lf 1056889))) (node (node (lf 1417261) (lf 131948912148547) (lf 9002947960054632546364) (lf 1417261)) (node (lf 14027448521) (lf 9150539918246993887276) (lf 14027448521) (lf 14027448521)) (node (lf 110016824881924623630630988) (lf 134153237331976) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3350935) (lf 1044942872669356040) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1433743) (lf 3449251) (lf 7305793448880598712356) (lf 1433743)) (node (lf 11437233557518980268054) (lf 8264961085922410414108) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 120410684874907) (lf 116561655005236) (lf 120410684874907) (lf 120410684874907)) (node (lf 136905641320661) (lf 1004406082942500914) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14832607389) (lf 1080956280485314600) (lf 9002893904764476096550) (lf 14832607389)) (node (lf 8389107741) (lf 819747494782468136) (lf 8389107741) (lf 8389107741)) (node (lf 876647) (lf 119860189937740) (lf 876647) (lf 876647)) (node (lf 68727732084845) (lf 1004417079401119814) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 31338833174565) (lf 131952334995508) (lf 8707908135768241799218) (lf 31338833174565)) (node (lf 127557309112516) (lf 927836086473228332) (lf 127557309112516) (lf 127557309112516)) (node (lf 13282196222757368004648) (lf 8265123246295321624660) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3293449) (lf 909817289648668680) (lf 3293449) (lf 3293449))) (node (node (lf 15906218155) (lf 1135023667417153620) (lf 8707800059272789360708) (lf 15906218155)) (node (lf 133605092925651) (lf 819750793317351470) (lf 133605092925651) (lf 133605092925651)) (node (lf 1135037413930598572) (lf 909832139095752740) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293511) (lf 115454627168264) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 90117) (lf 3391821) (lf 129749620555784) (lf 90117)) (node (lf 1062952877763674276) (lf 1135024766928781398) (lf 9002956971651933814852) (lf 1062952877763674276)) (node (lf 133605092909203) (lf 963865983540690990) (lf 133605092909203) (lf 133605092909203)) (node (lf 7584210991) (lf 122606553071652) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892968591) (lf 3219847) (lf 8117450188125295378468) (lf 13892968591)) (node (lf 101717107957911) (lf 8264979100320919928860) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029675162) (lf 136352864600116) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664461525) (lf 1004413779524010034) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 221199) (lf 1135014319756378152) (lf 990883183661350950) (lf 221199)) (node (lf 139100906021037) (lf 963862685005807656) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925349) (lf 963883583377424462) (lf 1925349) (lf 1925349)) (node (lf 68727329235005) (lf 1004423676470984774) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 7046766631) (lf 138551552344116) (lf 8707709980683172020280) (lf 7046766631)) (node (lf 99740291179273090748661770) (lf 1080958476085526572) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835915977) (lf 8265123247394833252438) (lf 136904835915977) (lf 136904835915977)) (node (lf 3490077) (lf 1062939679260966920) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3277145) (lf 8560036937906308562980) (lf 1597579)) (node (lf 3154485289) (lf 756690502795198492) (lf 1062958370959065158) (lf 3154485289)) (node (lf 64327403610181) (lf 109962840342574) (lf 64327403610181) (lf 64327403610181)) (node (lf 8657969261) (lf 1004406082137194534) (lf 8657969261) (lf 8657969261))) (node (node (lf 1745053) (lf 774708756574732316) (lf 9002920925262728740900) (lf 1745053)) (node (lf 3825639465) (lf 1008892084881031196) (lf 3825639465) (lf 3825639465)) (node (lf 53332555767837) (lf 1080980466318344244) (lf 53332555767837) (lf 53332555767837)) (node (lf 16577880279) (lf 1004413779926663224) (lf 16577880279) (lf 16577880279))) (node (node (lf 319523) (lf 954870334929666092) (lf 8117414162626811232298) (lf 319523)) (node (lf 581699) (lf 1008916278968844328) (lf 581699) (lf 581699)) (node (lf 7852597349) (lf 1080983770759037018) (lf 7852597349) (lf 7852597349)) (node (lf 139104127525053) (lf 1099000918181838922) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 101166412513444) (lf 1008908582051905594) (lf 8117513249515194957880) (lf 101166412513444)) (node (lf 59929625501773) (lf 8043618180232095678508) (lf 59929625501773) (lf 59929625501773)) (node (lf 9150634525732254580904) (lf 122606552645640) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3326247) (lf 891810587452260360) (lf 3326247) (lf 3326247)))) (node (node (node (lf 891803995751956615) (lf 3228003) (lf 6936777502612443775012) (lf 891803995751956615)) (node (lf 92487031301390908245950482) (lf 7895981168451274506268) (lf 1062963868517204048) (lf 92487031301390908245950482)) (node (lf 47834326425623) (lf 9150512897748741242926) (lf 47834326425623) (lf 47834326425623)) (node (lf 7852679219) (lf 1062954526560845862) (lf 7852679219) (lf 7852679219))) (node (node (lf 3959660571) (lf 1008913529384468508) (lf 8560280132286187012132) (lf 3959660571)) (node (lf 103916399648939) (lf 9298167905236374257692) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008927827197329564) (lf 954873084379824182) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 113643491687329514818043960) (lf 945860937725395004) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1026915284316102818) (lf 819750800632234030) (lf 9003074050948594499626) (lf 1026915284316102818)) (node (lf 116561655931074) (lf 8043744278822639026216) (lf 116561655931074) (lf 116561655931074)) (node (lf 16443547845) (lf 1008922871206674508) (lf 16443547845) (lf 16443547845)) (node (lf 2023615) (lf 120959097602136) (lf 2023615) (lf 2023615))) (node (node (lf 96218878664843) (lf 136352864952440) (lf 8117459208518689669180) (lf 96218878664843)) (node (lf 8191291231262545068174) (lf 963864884029259820) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9224444023324234301610) (lf 122609103093768) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3359031) (lf 909830483788398600) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13624270987) (lf 3457393) (lf 9002839860469435924516) (lf 13624270987)) (node (lf 33538930286629) (lf 85767007666204) (lf 9003074078436385194076) (lf 33538930286629)) (node (lf 1549304248956297300) (lf 963870381587218484) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 68727597867093) (lf 122606955724842) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10478164998020239958042) (lf 878304193193394216) (lf 7453331373773036159014) (lf 10478164998020239958042)) (node (lf 4094124061) (lf 9297933724652820332584) (lf 4094124061) (lf 4094124061)) (node (lf 106390194929471084095537232) (lf 963872580610654266) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 16980599027) (lf 1004418178778546244) (lf 16980599027) (lf 16980599027))) (node (node (lf 127004935774343) (lf 1135002774548742190) (lf 9002893911361545863218) (lf 127004935774343)) (node (lf 8486430125394151096454) (lf 7600842279266732589100) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257831) (lf 1135039055815114828) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 1099005865245966440) (lf 3187075) (lf 3187075))) (node (node (lf 59926403964965) (lf 1008919577168183374) (lf 8560280145480326545468) (lf 59926403964965)) (node (lf 16174948553) (lf 9298122878036193493036) (lf 16174948553) (lf 16174948553)) (node (lf 110016824881924623227781164) (lf 1004396186398179364) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3522881) (lf 1098987168514752520) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 90119) (lf 3440975) (lf 1062977062656868360) (lf 90119)) (node (lf 3154436111) (lf 1117012567442522202) (lf 1098986069003272260) (lf 3154436111)) (node (lf 8929188018558074372242) (lf 1116988373152989230) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16175194319) (lf 1044957720103157796) (lf 16175194319) (lf 16175194319))) (node (node (lf 5570453523) (lf 3416479) (lf 7453376408669798318116) (lf 5570453523)) (node (lf 135801968418983) (lf 927851484870721564) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555817045) (lf 119852807847988) (lf 53332555817045) (lf 53332555817045)) (node (lf 1135041812513980628) (lf 990896933328093234) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1564827) (lf 94562496708652) (lf 9003074048749571244070) (lf 1564827)) (node (lf 138551150198956) (lf 1116985074618105896) (lf 138551150198956) (lf 138551150198956)) (node (lf 1925351) (lf 963886881912307796) (lf 1925351) (lf 1925351)) (node (lf 114852675792889672658288700) (lf 1062972120894373958) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2751766537) (lf 954870335600754742) (lf 8560172056890246201400) (lf 2751766537)) (node (lf 981897982089117834) (lf 900819992575393836) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132506789388489) (lf 8855446079352376918102) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522847) (lf 882796790993436680) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3391835) (lf 6936741473815424745508) (lf 2483101701)) (node (lf 925743) (lf 7822176177757792567324) (lf 8560226109981379395658) (lf 925743)) (node (lf 14832804051) (lf 981894681607225390) (lf 14832804051) (lf 14832804051)) (node (lf 111225898279995991999184976) (lf 1004411579695415334) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1237139) (lf 107212853116956) (lf 8560226089090658467876) (lf 1237139)) (node (lf 12416639145) (lf 7896134290838605381660) (lf 12416639145) (lf 12416639145)) (node (lf 51132995575837) (lf 1080981565829988404) (lf 51132995575837) (lf 51132995575837)) (node (lf 16577650871) (lf 101161445818424) (lf 16577650871) (lf 16577650871))) (node (node (lf 1368227) (lf 1008900885470511148) (lf 7674728333653995716650) (lf 1368227)) (node (lf 1630403) (lf 927833887450169384) (lf 1630403) (lf 1630403)) (node (lf 7315693637) (lf 1117015866312949856) (lf 7315693637) (lf 7315693637)) (node (lf 1139548160517701820) (lf 1004423677142073424) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 127555698237606) (lf 1116999922454822970) (lf 1098979471933505592) (lf 127555698237606)) (node (lf 12249124504285802504260) (lf 9297996777246626889772) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 7315742795) (lf 122606955347976) (lf 7315742795) (lf 7315742795)) (node (lf 3260715) (lf 97862440861704) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1188972292462395396) (lf 3211625) (lf 8117369123332002562084) (lf 1188972292462395396)) (node (lf 133602945163411) (lf 9297933718055750565916) (lf 990907372917162066) (lf 133602945163411)) (node (lf 118211661586583) (lf 8043744282121173909550) (lf 118211661586583) (lf 118211661586583)) (node (lf 16443662547) (lf 860285396771553322) (lf 16443662547) (lf 16443662547))) (node (node (lf 10537361547) (lf 1116999920441557020) (lf 9003056033251550101540) (lf 10537361547)) (node (lf 138001394393243) (lf 774711498374479912) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232471708) (lf 954863182198439990) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 136905775456441) (lf 990896933999181884) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1368103) (lf 107214061273134) (lf 7231970451485188653106) (lf 1368103)) (node (lf 56630687948871) (lf 8265123222106065813544) (lf 56630687948871) (lf 56630687948871)) (node (lf 1892455) (lf 981902372551442508) (lf 1892455) (lf 1892455)) (node (lf 1126035162746568894) (lf 129755190755416) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 102816082649227) (lf 113260637044812) (lf 8117477222917199183932) (lf 102816082649227)) (node (lf 1712209) (lf 1116987273641558060) (lf 1712209) (lf 1712209)) (node (lf 68726792478797) (lf 14965997576) (lf 68726792478797) (lf 68726792478797)) (node (lf 3522871) (lf 1044938474622779400) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1286283) (lf 3277173) (lf 7674692301558441803812) (lf 1286283)) (node (lf 93091568025198314593337380) (lf 1008892084880834588) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 67626072694859) (lf 954865381221548084) (lf 67626072694859) (lf 67626072694859)) (node (lf 112434676557187077582389332) (lf 1044957720505810986) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1286299) (lf 107213658619944) (lf 8560136018197622521894) (lf 1286299)) (node (lf 68723570860085) (lf 900815594260381736) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471083827036192) (lf 9150548933142830039098) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 16846315739) (lf 1044957722250641476) (lf 16846315739) (lf 16846315739))) (node (node (lf 6715398561535624495238) (lf 10939367476) (lf 936846584934170674) (lf 6715398561535624495238)) (node (lf 128106595147973) (lf 8855220876281263800364) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781927) (lf 8265105228598277226574) (lf 16577781927) (lf 16577781927)) (node (lf 3318163) (lf 747687700647411720) (lf 3318163) (lf 3318163))) (node (node (lf 7315365933) (lf 1135020368882270286) (lf 9003056046445689634876) (lf 7315365933)) (node (lf 50033618231379) (lf 9298140892434703007788) (lf 50033618231379) (lf 50033618231379)) (node (lf 139104396091621) (lf 1004403882979688484) (lf 139104396091621) (lf 139104396091621)) (node (lf 3227973) (lf 1044946171204288520) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 286739) (lf 3162451) (lf 6789149506826970382372) (lf 286739)) (node (lf 131403384971431) (lf 1117015865977405536) (lf 9003074065242245660740) (lf 131403384971431)) (node (lf 51133264076883) (lf 7822239238048180518958) (lf 51133264076883) (lf 51133264076883)) (node (lf 16040911055) (lf 1099000915631702052) (lf 16040911055) (lf 16040911055))) (node (node (lf 1728659) (lf 3383707) (lf 8560181053094384680996) (lf 1728659)) (node (lf 9076653869361651826838) (lf 1008916278163537948) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 51133398294605) (lf 138546787221556) (lf 51133398294605) (lf 51133398294605)) (node (lf 8121147495) (lf 1062954527366152242) (lf 8121147495) (lf 8121147495))) (node (node (lf 1826967) (lf 837764099630121004) (lf 828755795830571050) (lf 1826967)) (node (lf 138551150084252) (lf 900822191330246696) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990891) (lf 1117009269243183188) (lf 1990891) (lf 1990891)) (node (lf 139105067245805) (lf 1004418179181199434) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 57727112224777) (lf 1080971125167358006) (lf 909828285704781880) (lf 57727112224777)) (node (lf 44535388921925) (lf 8043600165833586163756) (lf 44535388921925) (lf 44535388921925)) (node (lf 128108474212521) (lf 9298167939321234718810) (lf 128108474212521) (lf 128108474212521)) (node (lf 3260709) (lf 1062940778772611080) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617319431) (lf 3408225) (lf 7674611236765148987428) (lf 2617319431)) (node (lf 925737) (lf 9150341751067296202780) (lf 990902974870650954) (lf 925737)) (node (lf 134705007206597) (lf 1135017068938100782) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507057856721) (lf 945860936248999974) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12282159251) (lf 109962102800412) (lf 8117513238520078680100) (lf 12282159251)) (node (lf 136351858475176) (lf 9298113862040845713436) (lf 136351858475176) (lf 136351858475176)) (node (lf 139103053766869) (lf 1135026961187029044) (lf 139103053766869) (lf 139103053766869)) (node (lf 70926621122649) (lf 1062972119954849848) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 29140078370853) (lf 1080958479508570156) (lf 9002893906963499352106) (lf 29140078370853)) (node (lf 46734412128261) (lf 1080956277062467624) (lf 46734412128261) (lf 46734412128261)) (node (lf 6778560549) (lf 1135043458961997944) (lf 6778560549) (lf 6778560549)) (node (lf 1007735) (lf 122609640079442) (lf 1007735) (lf 1007735))) (node (node (lf 58827026571307) (lf 113263121031246) (lf 7453367414664683094076) (lf 58827026571307)) (node (lf 44535523106831) (lf 963880282963492908) (lf 44535523106831) (lf 44535523106831)) (node (lf 16846266603) (lf 122607894986760) (lf 16846266603) (lf 16846266603)) (node (lf 3244337) (lf 1098976173398310920) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2885804043) (lf 3178861) (lf 6936804524210208047140) (lf 2885804043)) (node (lf 1089973376418857106) (lf 783712102170083356) (lf 8707908153360427843666) (lf 1089973376418857106)) (node (lf 1108007568553853078) (lf 9298140893534214635566) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16846315731) (lf 882810541734133802) (lf 16846315731) (lf 16846315731))) (node (node (lf 14698111123) (lf 878296496611885096) (lf 6936777503711955402790) (lf 14698111123)) (node (lf 7010609527555859234970) (lf 774711499985092648) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778327) (lf 8855446061760190873654) (lf 778327) (lf 778327)) (node (lf 136905708437688) (lf 1062954528037240892) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 88859811120685952419553314) (lf 954870335063883822) (lf 8117414167024857743410) (lf 88859811120685952419553314)) (node (lf 127008023060679) (lf 9298167911833444024360) (lf 127008023060679) (lf 127008023060679)) (node (lf 7047274535) (lf 1008926169741606988) (lf 7047274535) (lf 7047274535)) (node (lf 1056893) (lf 1044956072647655516) (lf 1056893) (lf 1056893))) (node (node (lf 8633859947400709554314) (lf 123158389325900) (lf 8117504244514963456060) (lf 8633859947400709554314)) (node (lf 62128917192781) (lf 7896161321232462676012) (lf 62128917192781) (lf 62128917192781)) (node (lf 68727060930605) (lf 127558314950664) (lf 68727060930605) (lf 68727060930605)) (node (lf 3506491) (lf 945863679390810120) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5301985295) (lf 3375481) (lf 8560136017098110894116) (lf 5301985295)) (node (lf 31339772796967) (lf 900819991501651996) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 1135009369000722484) (lf 121510733373595) (lf 121510733373595)) (node (lf 112434676543674628493180980) (lf 1099000916034355242) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1548445) (lf 981877088682983464) (lf 7748515307749944885286) (lf 1548445)) (node (lf 8389107765) (lf 8855220874082240544808) (lf 8389107765) (lf 8389107765)) (node (lf 843877) (lf 113263120072780) (lf 843877) (lf 843877)) (node (lf 16846119099) (lf 1099000917779185732) (lf 16846119099) (lf 16846119099))) (node (node (lf 8486322024707295297670) (lf 119857706909748) (lf 1098976173398622258) (lf 8486322024707295297670)) (node (lf 1044949476249747652) (lf 837764092583641132) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 13282196226605860044900) (lf 9150666037728258162766) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211529) (lf 846766893925957640) (lf 3211529) (lf 3211529))) (node (node (lf 130303739125925) (lf 1080980469741125716) (lf 909834882774548548) (lf 130303739125925)) (node (lf 102158438002440724053245970) (lf 9150666019036560490540) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1135039063399416036) (lf 1004410480049553444) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3162439) (lf 1044949469739221000) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3293523) (lf 7453232293481722200100) (lf 1335431)) (node (lf 1071961176664260774) (lf 1135039060579942512) (lf 9002920943954426413126) (lf 1071961176664260774)) (node (lf 64327672045651) (lf 900822191732899886) (lf 64327672045651) (lf 64327672045651)) (node (lf 1974385) (lf 1004400584578973734) (lf 1974385) (lf 1974385))) (node (node (lf 14161240211) (lf 3506559) (lf 909817290588504100) (lf 14161240211)) (node (lf 31339772813353) (lf 927827290380402716) (lf 31339772813353) (lf 31339772813353)) (node (lf 51133398229021) (lf 1117005965339246644) (lf 51133398229021) (lf 51133398229021)) (node (lf 16712130803) (lf 1004406083345154104) (lf 16712130803) (lf 16712130803))) (node (node (lf 270365) (lf 94568939356204) (lf 7305757423382114566186) (lf 270365)) (node (lf 499769) (lf 109962437689384) (lf 499769) (lf 499769)) (node (lf 1990819) (lf 1080981571735781462) (lf 1990819) (lf 1990819)) (node (lf 139105067049149) (lf 1044957722653294666) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 101716168335525) (lf 102265520750650) (lf 8560226100085774745656) (lf 101716168335525)) (node (lf 59928551710789) (lf 9297978762848117375020) (lf 59928551710789) (lf 59928551710789)) (node (lf 136904835670185) (lf 9298240000213807661152) (lf 136904835670185) (lf 136904835670185)) (node (lf 3211559) (lf 93464394285064) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3514795) (lf 8560054952304818077732) (lf 13355835527)) (node (lf 63225610018867) (lf 6715389547731715719196) (lf 945870276863344720) (lf 63225610018867)) (node (lf 1098999269653364932) (lf 1080959575597350958) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 132507124957392) (lf 990896932522786854) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 14429905047) (lf 954870333855924252) (lf 990882084149723172) (lf 14429905047)) (node (lf 32439015923739) (lf 8265123215508996046876) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890928797) (lf 1117024657037197364) (lf 123709890928797) (lf 123709890928797)) (node (lf 66527500640313) (lf 1004410481660166204) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 88255274414891845003001860) (lf 1116999921515298860) (lf 8560226092389193351210) (lf 88255274414891845003001860)) (node (lf 11953940565910645915652) (lf 7896161319033439420456) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241445) (lf 1008919572671742028) (lf 15638241445) (lf 15638241445)) (node (lf 2056415) (lf 1062964973599031378) (lf 2056415) (lf 2056415))) (node (node (lf 90068884478223274941366282) (lf 119860190797914) (lf 8560172059089269456956) (lf 90068884478223274941366282)) (node (lf 131405666967755) (lf 1117002670294368300) (lf 131405666967755) (lf 131405666967755)) (node (lf 16040943787) (lf 122608700391432) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 1044936275599491080) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1269899) (lf 3342701) (lf 7674674287159932289060) (lf 1269899)) (node (lf 64325255864371) (lf 9150368772665060474908) (lf 1098999263142838360) (lf 64325255864371)) (node (lf 66526963769431) (lf 9150666020136072118318) (lf 66526963769431) (lf 66526963769431)) (node (lf 2007157) (lf 909832139498405930) (lf 2007157) (lf 2007157))) (node (node (lf 8043618171440365453450) (lf 107213658423336) (lf 828753596807315494) (lf 8043618171440365453450)) (node (lf 9224227823600260169882) (lf 8043555127638289121320) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 1008916280176803898) (lf 1827031) (lf 1827031)) (node (lf 8389615707) (lf 891820491177246788) (lf 8389615707) (lf 8389615707))) (node (node (lf 96218610196615) (lf 1080959579020197934) (lf 7674728338052042227762) (lf 96218610196615)) (node (lf 127007486173319) (lf 6715398563727063498796) (lf 127007486173319) (lf 127007486173319)) (node (lf 6912794663) (lf 1080987063388209228) (lf 6912794663) (lf 6912794663)) (node (lf 8657969249) (lf 1098999268176199772) (lf 8657969249) (lf 8657969249))) (node (node (lf 3020251173) (lf 131954482479180) (lf 990895278289256508) (lf 3020251173)) (node (lf 15101206735) (lf 8043744281021662281772) (lf 15101206735) (lf 15101206735)) (node (lf 110016824881924623630630956) (lf 134155384815624) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3375425) (lf 1062957271447273480) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1695887) (lf 3473785) (lf 7453367401470543560740) (lf 1695887)) (node (lf 11437512781245968695334) (lf 8855256896282189807644) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 138003407855771) (lf 117661166649396) (lf 138003407855771) (lf 138003407855771)) (node (lf 139104664576213) (lf 882810542271004722) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 270363) (lf 1080971124227833896) (lf 8707755006783841157158) (lf 270363)) (node (lf 33538661785629) (lf 837761893560385576) (lf 33538661785629) (lf 33538661785629)) (node (lf 942183) (lf 123158724870220) (lf 942183) (lf 942183)) (node (lf 68727732084797) (lf 945864786217418822) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 22542605918217) (lf 131954482479156) (lf 7231970454783723536440) (lf 22542605918217)) (node (lf 1663051) (lf 954857684640104492) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860028456) (lf 9150566961834990714964) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326217) (lf 936838887815544840) (lf 3326217) (lf 3326217))) (node (node (lf 12684992677) (lf 981902379597906006) (lf 9002947964452679057476) (lf 12684992677)) (node (lf 118211795902611) (lf 837765192095268910) (lf 118211795902611) (lf 118211795902611)) (node (lf 1135039063399366828) (lf 1004413778584485924) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3342663) (lf 990907372917112840) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 155653) (lf 3490125) (lf 134148203937800) (lf 155653)) (node (lf 1433647) (lf 1008926176385433690) (lf 990899676335767620) (lf 1433647)) (node (lf 133605361344659) (lf 981880382318608430) (lf 133605361344659) (lf 133605361344659)) (node (lf 7449731119) (lf 990896932388569124) (lf 7449731119) (lf 7449731119))) (node (node (lf 1712271) (lf 3244411) (lf 8560172045895129923620) (lf 1712271)) (node (lf 101717107859607) (lf 8855274910680699322396) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 138551887888436) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1135043461982863588) (lf 945860937054306354) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 10551960966120767406094) (lf 783720904101576748) (lf 1062940778773020710) (lf 10551960966120767406094)) (node (lf 139100906021021) (lf 981877083783725096) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990885) (lf 1008919579651211342) (lf 1990885) (lf 1990885)) (node (lf 68726792364093) (lf 1044943978019749958) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31338833174537) (lf 109964250497078) (lf 9002857885863061717048) (lf 31338833174537)) (node (lf 99740291233316286277107722) (lf 1116987273641361452) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 136904835915945) (lf 8855419057754612645974) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522845) (lf 1098968476816801800) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3293529) (lf 8707610890496253411364) (lf 1335443)) (node (lf 385069) (lf 900812294920142876) (lf 9003002008747719229510) (lf 385069)) (node (lf 64327672045637) (lf 927851486078681134) (lf 64327672045637) (lf 64327672045637)) (node (lf 7584194641) (lf 882810541465698342) (lf 7584194641) (lf 7584194641))) (node (node (lf 14228357266) (lf 878296495806578716) (lf 7748569349845961801764) (lf 14228357266)) (node (lf 8120639541) (lf 1080949679992700956) (lf 8120639541) (lf 8120639541)) (node (lf 68725987057741) (lf 1135023662652096564) (lf 68725987057741) (lf 68725987057741)) (node (lf 16577880247) (lf 1004417078461595704) (lf 16577880247) (lf 16577880247))) (node (node (lf 352291) (lf 963877534184423468) (lf 8560136020396645777450) (lf 352291)) (node (lf 614467) (lf 1080973873006903336) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 1117012567778066522) (lf 7047258181) (lf 7047258181)) (node (lf 1139548161054703836) (lf 1004418179583852624) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1044936279962468516) (lf 1008913531397734458) (lf 990893079266000952) (lf 1044936279962468516)) (node (lf 59929625468997) (lf 8264979109117012951084) (lf 59929625468997) (lf 59929625468997)) (node (lf 9150666052579047833768) (lf 105014500835336) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3162411) (lf 909824986230177800) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188972292462395396) (lf 3309923) (lf 7231925407792333471780) (lf 1188972292462395396)) (node (lf 92487031319405306755432466) (lf 8264916049926136627228) (lf 1098992666073038928) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 8265096203806836424750) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7718199347) (lf 1062972118746890278) (lf 7718199347) (lf 7718199347))) (node (node (lf 6107144219) (lf 1080953531236483100) (lf 8707854084876131860516) (lf 6107144219)) (node (lf 103916399648923) (lf 9150666010240467468316) (lf 103916399648923) (lf 103916399648923)) (node (lf 9298167940976811344028) (lf 1008916279908368438) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 113643749955258445145505848) (lf 1004418178241675324) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1026915284316102818) (lf 837765199141748782) (lf 6936804531906789441586) (lf 1026915284316102818)) (node (lf 125357748953282) (lf 8265105207707556298792) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443547813) (lf 1080980466318344268) (lf 16443547813) (lf 16443547813)) (node (lf 1958111) (lf 122610311200856) (lf 1958111) (lf 1958111))) (node (node (lf 129204361732267) (lf 136352865214584) (lf 8707755018878469062716) (lf 129204361732267)) (node (lf 8781650092566125297806) (lf 981879282807177260) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1941613) (lf 115461539381256) (lf 1941613) (lf 1941613)) (node (lf 3408183) (lf 936852081955274760) (lf 3408183) (lf 3408183)))) (node (node (node (lf 11476885643) (lf 3482023) (lf 7231970443788607258660) (lf 11476885643)) (node (lf 64325524332597) (lf 927827290380206108) (lf 9003074085033454960744) (lf 64325524332597)) (node (lf 1794139) (lf 1080963973643681844) (lf 1794139) (lf 1794139)) (node (lf 68727597867061) (lf 990896932791222314) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 10478164998020239958042) (lf 109962438402088) (lf 7674692302657953431590) (lf 10478164998020239958042)) (node (lf 8389107771) (lf 783718697629237288) (lf 8389107771) (lf 8389107771)) (node (lf 106389051217826615441096736) (lf 1008908577555447866) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 16980599019) (lf 122608700555332) (lf 16980599019) (lf 16980599019))) (node (node (lf 100617059360903) (lf 102265520603188) (lf 8117459203021131530290) (lf 100617059360903)) (node (lf 8486466154191170060422) (lf 7822203208151649861676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040911047) (lf 1135043453861691468) (lf 16040911047) (lf 16040911047)) (node (lf 3219847) (lf 1099005867393450088) (lf 3219847) (lf 3219847))) (node (node (lf 59927477723179) (lf 1008919579315667022) (lf 8707854098070271393852) (lf 59927477723179)) (node (lf 16175079633) (lf 8265123224305089069100) (lf 16175079633) (lf 16175079633)) (node (lf 139104396091627) (lf 860285396368900132) (lf 139104396091627) (lf 139104396091627)) (node (lf 3547567) (lf 936859778536783880) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 155655) (lf 3457359) (lf 1099005860212703240) (lf 155655)) (node (lf 25841409253391) (lf 1135026965952036954) (lf 9003002007648207601732) (lf 25841409253391)) (node (lf 8929206032956583854226) (lf 1135002771930906670) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16175194287) (lf 1062954526426628132) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237139) (lf 3506557) (lf 7674737337554715590692) (lf 1237139)) (node (lf 7010591510958326464662) (lf 954873082634993692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332555817037) (lf 123151745384500) (lf 53332555817037) (lf 53332555817037)) (node (lf 1135043461982748884) (lf 1004423675128807474) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 1826971) (lf 107213926858796) (lf 6936777505910978658346) (lf 1826971)) (node (lf 138551150198940) (lf 1134999473396023336) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990887) (lf 981901280421822548) (lf 1990887) (lf 1990887)) (node (lf 114852675792889672121417788) (lf 1098987173548294214) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 7046766629) (lf 963877534855512118) (lf 9002893914660080746552) (lf 7046766629)) (node (lf 1053955576127045770) (lf 819749695282135084) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789388457) (lf 9150666042126304673878) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178789) (lf 91265370996744) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3490139) (lf 7231889378995314442276) (lf 4630585349)) (node (lf 368681) (lf 7895963154052764991516) (lf 945866978328461386) (lf 368681)) (node (lf 134704470319301) (lf 1008916279371497518) (lf 134704470319301) (lf 134704470319301)) (node (lf 132507192107241) (lf 909832139229970470) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1237127) (lf 878301993364799516) (lf 8707800041680603316260) (lf 1237127)) (node (lf 136901614297257) (lf 9298086840443081441308) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725718491165) (lf 1135024762163740724) (lf 68725718491165) (lf 68725718491165)) (node (lf 9150697582724241866934) (lf 122607895248952) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1400995) (lf 1008900880973979692) (lf 882798991359115306) (lf 1400995)) (node (lf 1663171) (lf 954855485617045544) (lf 1663171) (lf 1663171)) (node (lf 7315693605) (lf 1135030264822464608) (lf 7315693605) (lf 7315693605)) (node (lf 1139544861982818492) (lf 1044957723055947856) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 127555698237604) (lf 1135009369000796218) (lf 8707908139066776682552) (lf 127555698237604)) (node (lf 1695823) (lf 109962706124844) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 105015306240008) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 990889780730806280) (lf 3309867) (lf 3309867)))) (node (node (node (lf 145138219294726) (lf 3260777) (lf 8560090981101837107236) (lf 145138219294726)) (node (lf 837769598262853778) (lf 783712100559470620) (lf 1062964968028831826) (lf 837769598262853778)) (node (lf 1108007568553951430) (lf 8855401021365870575662) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16443662515) (lf 860288695306485802) (lf 16443662515) (lf 16443662515))) (node (node (lf 12550643867) (lf 1134996726765027356) (lf 9003074047650059616292) (lf 12550643867)) (node (lf 102816351084699) (lf 6715389554328785485864) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 981884780365316150) (lf 1826911) (lf 1826911)) (node (lf 136905641238713) (lf 1004423675799896124) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 30239724216359) (lf 927837191689322542) (lf 7453331380370105925682) (lf 30239724216359)) (node (lf 12027736546106338197510) (lf 9150566937645734903848) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7449944167) (lf 1008923970718318668) (lf 7449944167) (lf 7449944167)) (node (lf 8658067577) (lf 129757338239064) (lf 8658067577) (lf 8658067577))) (node (node (lf 129205167055019) (lf 116561319460940) (lf 8560199080687033729084) (lf 129205167055019)) (node (lf 53331750412365) (lf 1135001672419475500) (lf 53331750412365) (lf 53331750412365)) (node (lf 68726792478765) (lf 120959097602056) (lf 68726792478765) (lf 68726792478765)) (node (lf 3359035) (lf 1062952873400696840) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1417355) (lf 3309941) (lf 7748479277853414228004) (lf 1417355)) (node (lf 11363716799950966136882) (lf 1080949679992504348) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 104576584825608357357961242) (lf 1008908577555300404) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 112434676557187077582389300) (lf 1062954526829281322) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14832345243) (lf 927848736896958504) (lf 8707709970787567370278) (lf 14832345243)) (node (lf 68723570860061) (lf 783718699239850024) (lf 68723570860061) (lf 68723570860061)) (node (lf 15101313244) (lf 9298140900131284402234) (lf 15101313244) (lf 15101313244)) (node (lf 16846315707) (lf 1062957277017636932) (lf 16846315707) (lf 16846315707))) (node (node (lf 8486322024707362447522) (lf 116561319460916) (lf 8707800049377184710706) (lf 8486322024707362447522)) (node (lf 128107132035271) (lf 9150368781461153497132) (lf 128107132035271) (lf 128107132035271)) (node (lf 15503777959) (lf 8855401038958056620110) (lf 15503777959) (lf 15503777959)) (node (lf 3350935) (lf 765702099425329160) (lf 3350935) (lf 3350935))) (node (node (lf 59927477723173) (lf 963886881576763476) (lf 9003074060844199149628) (lf 59927477723173)) (node (lf 47834460741651) (lf 8855446056262632734764) (lf 47834460741651) (lf 47834460741651)) (node (lf 132507057823917) (lf 860290893927120932) (lf 132507057823917) (lf 132507057823917)) (node (lf 3260741) (lf 1062960569982205960) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195219) (lf 6936723459416915230756) (lf 77978150488493595035746308)) (node (lf 131403384971407) (lf 1135030262339436640) (lf 909835982286176326) (lf 131403384971407)) (node (lf 48933972369477) (lf 8264961095818015064110) (lf 48933972369477) (lf 48933972369477)) (node (lf 16040911023) (lf 860280998456541222) (lf 16040911023) (lf 16040911023))) (node (node (lf 12013723795) (lf 3408255) (lf 8707755005684329529380) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 1080973872201596956) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718605909) (lf 981897974504865844) (lf 68725718605909) (lf 68725718605909)) (node (lf 8121147479) (lf 1062972119552196658) (lf 8121147479) (lf 8121147479))) (node (node (lf 1564815) (lf 109962706837548) (lf 8560118005998136262698) (lf 1564815)) (node (lf 1564859) (lf 7822257249148155150376) (lf 1564859) (lf 1564859)) (node (lf 1925315) (lf 1135023667752697940) (lf 1925315) (lf 1925315)) (node (lf 139105067245757) (lf 111063492919370) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 3825541129) (lf 1116999922186387510) (lf 8560199078488010473528) (lf 3825541129)) (node (lf 51132727140427) (lf 8264961094718503436332) (lf 51132727140427) (lf 51132727140427)) (node (lf 136905372803273) (lf 9298239996915272777818) (lf 136905372803273) (lf 136905372803273)) (node (lf 3309861) (lf 846770192460890120) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764803079) (lf 3440993) (lf 7748398213060121411620) (lf 4764803079)) (node (lf 1369155862459154472) (lf 9297915703657241051164) (lf 1062960569982320714) (lf 1369155862459154472)) (node (lf 14832804037) (lf 963865983540887598) (lf 14832804037) (lf 14832804037)) (node (lf 1085498367919587536) (lf 1004418176765280294) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14429642899) (lf 109964250284060) (lf 8560235096289913225252) (lf 14429642899)) (node (lf 1531963) (lf 8043744272225569259548) (lf 1531963) (lf 1531963)) (node (lf 121510733455517) (lf 1080987063388209204) (lf 121510733455517) (lf 121510733455517)) (node (lf 66528306077785) (lf 1098983324787834936) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 88253503491431971867082756) (lf 1080958476085649452) (lf 8560181056392919564330) (lf 88253503491431971867082756)) (node (lf 11953940565911115702338) (lf 1134999473396219944) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 15906709733) (lf 954876376337989708) (lf 15906709733) (lf 15906709733)) (node (lf 14093889000144529899614) (lf 1004423677276291154) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 58827831894059) (lf 116561655914580) (lf 7674728343549600366652) (lf 58827831894059)) (node (lf 100949364644900102929465358) (lf 981894681473007660) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906726091) (lf 105015977410568) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 882806686598234120) (lf 3162419) (lf 3162419)))) (node (node (node (lf 2885902347) (lf 3195245) (lf 7231952429390097743908) (lf 2885902347)) (node (lf 8929061901273685835922) (lf 7895990175650529263644) (lf 9003056058540317540434) (lf 8929061901273685835922)) (node (lf 9076798001593970114710) (lf 8855446057362144362542) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846315699) (lf 1004410480452206634) (lf 16846315699) (lf 16846315699))) (node (node (lf 12550627467) (lf 783718705078321192) (lf 7231925408891845099558) (lf 12550627467)) (node (lf 9224227824150620029098) (lf 7600833269868454576168) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778319) (lf 9150666024534118629430) (lf 778319) (lf 778319)) (node (lf 136905708339384) (lf 1062972120223285308) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 88859811084653856798556166) (lf 981880387217866798) (lf 8707709977384637136946) (lf 88859811084653856798556166)) (node (lf 118210990497927) (lf 9150666016837537234984) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449927719) (lf 1080983764853276748) (lf 7449927719) (lf 7449927719)) (node (lf 8658034801) (lf 1044957723861254236) (lf 8658034801) (lf 8658034801))) (node (node (lf 8633913990596238000266) (lf 131948912148515) (lf 8560226102284798001212) (lf 8633913990596238000266)) (node (lf 1513271052884099148) (lf 8265096202707324796972) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 62129722466349) (lf 129755190755336) (lf 62129722466349) (lf 62129722466349)) (node (lf 3522875) (lf 107758045659144) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1171595) (lf 3408249) (lf 8707709969688055742500) (lf 1171595)) (node (lf 30239992635415) (lf 819740899189112860) (lf 30239992635415) (lf 30239992635415)) (node (lf 138003542139035) (lf 13422395444) (lf 138003542139035) (lf 138003542139035)) (node (lf 112434676557187076642734132) (lf 860288695843356722) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 1810589) (lf 1008898686447255592) (lf 882796792335859750) (lf 1810589)) (node (lf 4094009373) (lf 9150368779262130241576) (lf 4094009373) (lf 4094009373)) (node (lf 876645) (lf 116561655005260) (lf 876645) (lf 876645)) (node (lf 9298289549712696230074) (lf 909835989198389318) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1384489) (lf 123156241842228) (lf 8560280139982768406578) (lf 1384489)) (node (lf 127556839325892) (lf 109962705928236) (lf 127556839325892) (lf 127556839325892)) (node (lf 108807751488355205487820840) (lf 8043744303011894837332) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3227913) (lf 882795691481792520) (lf 3227913) (lf 3227913))) (node (node (lf 12684992683) (lf 1080980471888609364) (lf 9002920942854914785348) (lf 12684992683)) (node (lf 102158438020455122562727954) (lf 9298239971626505338924) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1080994218402152620) (lf 891817740586237988) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3211591) (lf 1062963868517138440) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1597575) (lf 3342675) (lf 7674593222366639472676) (lf 1597575)) (node (lf 1071961176664260750) (lf 1135043458626453624) (lf 8117504250012521594950) (lf 1071961176664260750)) (node (lf 64327135158341) (lf 8043618181331607306286) (lf 64327135158341) (lf 64327135158341)) (node (lf 7584211053) (lf 860288695038050342) (lf 7584211053) (lf 7584211053))) (node (node (lf 14161436819) (lf 3539327) (lf 8117477209723059650596) (lf 14161436819)) (node (lf 66524279136309) (lf 954848888547278876) (lf 66524279136309) (lf 66524279136309)) (node (lf 68725718605853) (lf 1135020364117164084) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712130791) (lf 882810542673657912) (lf 16712130791) (lf 16712130791))) (node (node (lf 6509830173) (lf 107213927055404) (lf 7453331375972059414570) (lf 6509830173)) (node (lf 1441222253529727008) (lf 927851485676027944) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 8929278100447367282850) (lf 1117010368754810966) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 139104664527069) (lf 1062960575552520266) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 128104447402149) (lf 927843788759089210) (lf 8707800052675719594040) (lf 128104447402149)) (node (lf 59929625469003) (lf 900822191598682156) (lf 59929625469003) (lf 59929625469003)) (node (lf 9150666052579048063176) (lf 9298276037806919712880) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227943) (lf 1044928579017981960) (lf 3227943) (lf 3227943)))) (node (node (node (lf 11208417415) (lf 3539297) (lf 8707628904894762926116) (lf 11208417415)) (node (lf 63225878454323) (lf 6862963500321660567580) (lf 8117513262709334491216) (lf 63225878454323)) (node (lf 1761367) (lf 1116988373153185838) (lf 1761367) (lf 1761367)) (node (lf 132506990739664) (lf 1004423674323501094) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 1515671) (lf 963877533110681628) (lf 1044925280483475492) (lf 1515671)) (node (lf 67623924949035) (lf 9298140883638609985564) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 1135039055815114804) (lf 139103322218653) (lf 139103322218653)) (node (lf 113643749955258445950943320) (lf 891817742196850748) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 88255274414894044026257412) (lf 1135001675037114412) (lf 8707800044979138199594) (lf 88255274414894044026257412)) (node (lf 97926681115943859833552900) (lf 8265096200508301541416) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443613413) (lf 1080977167783411788) (lf 16443613413) (lf 16443613413)) (node (lf 2056383) (lf 1062972121699680338) (lf 2056383) (lf 2056383))) (node (node (lf 90068884532266470469812234) (lf 123158725419104) (lf 8707746011679214305340) (lf 90068884532266470469812234)) (node (lf 131405666967751) (lf 1135017068803883052) (lf 131405666967751) (lf 131405666967751)) (node (lf 16846250187) (lf 108864469516296) (lf 16846250187) (lf 16846250187)) (node (lf 3375413) (lf 1062950674377408520) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1400971) (lf 3285391) (lf 828752497295687716) (lf 1400971)) (node (lf 33538661834789) (lf 9297942725255005323292) (lf 1062977062656868440) (lf 33538661834789)) (node (lf 66526963769429) (lf 9298239972726016966702) (lf 66526963769429) (lf 66526963769429)) (node (lf 66528306159701) (lf 1004413778987139114) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1286173) (lf 819747502097350696) (lf 8560118003799113007142) (lf 1286173)) (node (lf 1548349) (lf 8264916056523206393896) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 1080973874214862906) (lf 1827023) (lf 1827023)) (node (lf 8389615675) (lf 1004411581708681284) (lf 8389615675) (lf 8389615675))) (node (node (lf 127005338443943) (lf 1080971124630487086) (lf 882803389405626418) (lf 127005338443943)) (node (lf 127008023044231) (lf 6862972516317008347180) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040927463) (lf 1117015860944044108) (lf 16040927463) (lf 16040927463)) (node (lf 1056881) (lf 1099000919389798492) (lf 1056881) (lf 1056881))) (node (node (lf 4094009387) (lf 136352529055820) (lf 1044938474623008828) (lf 4094009387)) (node (lf 16174948559) (lf 8265105209906579554348) (lf 16174948559) (lf 16174948559)) (node (lf 110016382146554406048989228) (lf 860278799299035172) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3408193) (lf 1098986069003108360) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11745222795) (lf 3506553) (lf 7674728330355460833316) (lf 11745222795)) (node (lf 11437512781245968695318) (lf 900822190524940316) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003407790235) (lf 119860189937716) (lf 138003407790235) (lf 138003407790235)) (node (lf 139104933028069) (lf 1004410480989077554) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 270359) (lf 1116985074618228776) (lf 936839987864404006) (lf 270359)) (node (lf 68723570810909) (lf 109962437492776) (lf 68723570810909) (lf 68723570810909)) (node (lf 843843) (lf 131954818023500) (lf 843843) (lf 843843)) (node (lf 68727731888189) (lf 1004418178912763974) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 57727112241189) (lf 136350381572148) (lf 7453331383668640809016) (lf 57727112241189)) (node (lf 50033081294923) (lf 963864884029063212) (lf 50033081294923) (lf 50033081294923)) (node (lf 136905372803303) (lf 9298140914424935563348) (lf 136905372803303) (lf 136905372803303)) (node (lf 3375389) (lf 90165859352584) (lf 3375389) (lf 3375389))) (node (node (lf 130304812884133) (lf 1008923977362178134) (lf 945863679793578052) (lf 130304812884133)) (node (lf 133605361361107) (lf 109962840145966) (lf 133605361361107) (lf 133605361361107)) (node (lf 1957999) (lf 945860936114782244) (lf 1957999) (lf 1957999)) (node (lf 3162443) (lf 1098993765584617480) (lf 3162443) (lf 3162443)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 1044956066809085960) (lf 286725)) (node (lf 3154468903) (lf 1080983768276009050) (lf 1044942872669519940) (lf 3154468903)) (node (lf 8929206034056162730178) (lf 1008901980485484590) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16175194347) (lf 1004423674189283364) (lf 16175194347) (lf 16175194347))) (node (node (lf 1704078) (lf 3375485) (lf 8707745998485074772004) (lf 1704078)) (node (lf 135802102669479) (lf 9297996768450533867548) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956382669815962) (lf 113254932774964) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1135043461982863572) (lf 105015306551346) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 1269911) (lf 878297596391964716) (lf 8560280133385698639910) (lf 1269911)) (node (lf 139100905906333) (lf 1008898681950601256) (lf 139100905906333) (lf 139100905906333)) (node (lf 1876163) (lf 1080977173689270350) (lf 1876163) (lf 1876163)) (node (lf 114852675792889672658419804) (lf 1044957722384859206) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 57727112241161) (lf 107214598144054) (lf 7748515317645549535288) (lf 57727112241161)) (node (lf 129207314800843) (lf 1135001672419278892) (lf 129207314800843) (lf 129207314800843)) (node (lf 128108608430249) (lf 9150566962934502342742) (lf 128108608430249) (lf 128108608430249)) (node (lf 3359007) (lf 828753594659684360) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3342681) (lf 6567806592340562624548) (lf 1597587)) (node (lf 7583686701) (lf 756690504405811228) (lf 9003056051943247773766) (lf 7583686701)) (node (lf 121510330785989) (lf 954873083842953262) (lf 121510330785989) (lf 121510330785989)) (node (lf 8657969257) (lf 1004410480183771174) (lf 8657969257) (lf 8657969257))) (node (node (lf 1237015) (lf 783715955829489692) (lf 936838888352776228) (lf 1237015)) (node (lf 66524279119913) (lf 1116978477548535836) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555702301) (lf 981902372551442484) (lf 53332555702301) (lf 53332555702301)) (node (lf 16577781975) (lf 1004418177973239864) (lf 16577781975) (lf 16577781975))) (node (node (lf 417827) (lf 981879287706239020) (lf 8707709972986590625834) (lf 417827)) (node (lf 680003) (lf 1117002670025932840) (lf 680003) (lf 680003)) (node (lf 7047258149) (lf 1135026966287581274) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054703804) (lf 114362027802704) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 127554691580068) (lf 1080966176089964602) (lf 1044936275599753272) (lf 127554691580068)) (node (lf 12249124497688531386436) (lf 8855274919476792344620) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 9150666052578913616040) (lf 122606686879752) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195179) (lf 936846584397053960) (lf 3195179) (lf 3195179)))) (node (node (node (lf 145136138895364) (lf 3342691) (lf 7674647265562168016932) (lf 145136138895364)) (node (lf 102816619585683) (lf 8855211860285916020764) (lf 8707908152260916215888) (lf 102816619585683)) (node (lf 103367511432038939215052822) (lf 8855392014166615818286) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16577896691) (lf 1098983323579875366) (lf 16577896691) (lf 16577896691))) (node (node (lf 6107389979) (lf 1080971123422527516) (lf 9003001990056021557284) (lf 6107389979)) (node (lf 103916399583387) (lf 9298239962830412316700) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135030266232520860) (lf 1080973873946427446) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 113643749955257345633878072) (lf 105015977639996) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 125355601207458) (lf 109964250431534) (lf 828760193877082162) (lf 125355601207458)) (node (lf 125358554259650) (lf 8855401018067335692328) (lf 125358554259650) (lf 125358554259650)) (node (lf 15369543845) (lf 1117009263874179148) (lf 15369543845) (lf 15369543845)) (node (lf 1958079) (lf 127556167467096) (lf 1958079) (lf 1958079))) (node (node (lf 102815948431499) (lf 138551888207996) (lf 7674755365147364638780) (lf 102815948431499)) (node (lf 8781650092566125265038) (lf 1008900880974053420) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930667) (lf 122609640030216) (lf 68727060930667) (lf 68727060930667)) (node (lf 3424567) (lf 103359999082504) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13624369291) (lf 3506545) (lf 7305757420083579682852) (lf 13624369291)) (node (lf 64325255864357) (lf 963856087936040988) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133398278219) (lf 1135007169977434164) (lf 51133398278219) (lf 51133398278219)) (node (lf 66528305913909) (lf 1004423674591936554) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1279072875734867994) (lf 109964250382376) (lf 846767995316830246) (lf 1279072875734867994)) (node (lf 33539064504365) (lf 6715398561528040243240) (lf 33539064504365) (lf 33539064504365)) (node (lf 106390194929471084095537184) (lf 1116994970222952506) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 16980599003) (lf 1004423676336767044) (lf 16980599003) (lf 16980599003))) (node (node (lf 127005338427527) (lf 13423108148) (lf 8560181060790966075442) (lf 127005338427527)) (node (lf 8486466157489704943750) (lf 7895990184446622285868) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911015) (lf 8855392031758801862734) (lf 16040911015) (lf 16040911015)) (node (lf 3252619) (lf 1099008064269221996) (lf 3252619) (lf 3252619))) (node (node (lf 4094009381) (lf 1080977173353726030) (lf 9003002003250161090620) (lf 4094009381)) (node (lf 1080987069898670280) (lf 8855419034664868462636) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 132507057873069) (lf 1004400584444756004) (lf 132507057873069) (lf 132507057873069)) (node (lf 3178821) (lf 945866977925742600) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 1099008059235991560) (lf 155659)) (node (lf 61026049810471) (lf 1080987066810892384) (lf 8707908145663846449220) (lf 61026049810471)) (node (lf 8929206034056095482002) (lf 6863008546213539004462) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16040943823) (lf 1062972118612672548) (lf 16040943823) (lf 16040943823))) (node (node (lf 1269907) (lf 3539325) (lf 891802892078989348) (lf 1269907)) (node (lf 9076653869361651925158) (lf 963880281889751068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725987057755) (lf 131948912148532) (lf 68725987057755) (lf 68725987057755)) (node (lf 2023543) (lf 1044940128856637490) (lf 2023543) (lf 2023543))) (node (node (lf 1237135) (lf 819749701120606252) (lf 8707664936990316838954) (lf 1237135)) (node (lf 1135011022429847708) (lf 900819992306958376) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1892547) (lf 1008922878186094676) (lf 1892547) (lf 1892547)) (node (lf 114852565098911132447113276) (lf 1099000917913403462) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 31338833158153) (lf 1008913531129298998) (lf 7674737348549831868472) (lf 31338833158153)) (node (lf 1053962173196812426) (lf 7600878308063751618604) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 136904835899593) (lf 8855446081551400173658) (lf 136904835899593) (lf 136904835899593)) (node (lf 3195173) (lf 990883183660941320) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630814725) (lf 3318163) (lf 7305676355290286866468) (lf 4630814725)) (node (lf 7583670313) (lf 8264898035527627112476) (lf 8707809069770579001418) (lf 7583670313)) (node (lf 14295916741) (lf 1080973873409556526) (lf 14295916741) (lf 14295916741)) (node (lf 132507192107217) (lf 1004413778718703654) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1499287) (lf 837759151358033948) (lf 9002947946860493013028) (lf 1499287)) (node (lf 16711622839) (lf 8043735265026314502172) (lf 16711622839) (lf 16711622839)) (node (lf 123709890978005) (lf 1008926169741606964) (lf 123709890978005) (lf 123709890978005)) (node (lf 2039929) (lf 1004423675531460664) (lf 2039929) (lf 2039929))) (node (node (lf 1466531) (lf 1008913530458210348) (lf 8560172049193664806954) (lf 1466531)) (node (lf 1728707) (lf 981877083783921704) (lf 1728707) (lf 1728707)) (node (lf 7852564549) (lf 1117024662405972080) (lf 7852564549) (lf 7852564549)) (node (lf 1056891) (lf 1062972121565462608) (lf 1056891) (lf 1056891))) (node (node (lf 1400875) (lf 1135014320964337722) (lf 9003056044246666379320) (lf 1400875)) (node (lf 44535523139655) (lf 927851485944463404) (lf 44535523139655) (lf 44535523139655)) (node (lf 7181262891) (lf 122607492284424) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 1044932977064558600) (lf 3326251) (lf 3326251)))) (node (node (node (lf 145138219294724) (lf 3309929) (lf 8707664933691781955620) (lf 145138219294724)) (node (lf 1089973376620322978) (lf 6862972507520915324956) (lf 1098993765584666706) (lf 1089973376620322978)) (node (lf 999917328870719638) (lf 8855419035764380090414) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577880275) (lf 860290894329774122) (lf 16577880275) (lf 16577880275))) (node (node (lf 14698127515) (lf 1135014318951071772) (lf 6936741474914936373286) (lf 14698127515)) (node (lf 138001260109979) (lf 6862963506918730334248) (lf 138001260109979) (lf 138001260109979)) (node (lf 794719) (lf 1008906378532192310) (lf 794719) (lf 794719)) (node (lf 136905708437736) (lf 1044940129527726140) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 56628540203047) (lf 927848737299611694) (lf 7674692309255023198258) (lf 56628540203047)) (node (lf 12027736550504384708614) (lf 8855446054063609479208) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986815079) (lf 1080981565829988428) (lf 7986815079) (lf 7986815079)) (node (lf 8658067569) (lf 134153237332056) (lf 8658067569) (lf 8658067569))) (node (node (lf 6862972516324592599178) (lf 119857706909772) (lf 8707773033276978577468) (lf 6862972516324592599178)) (node (lf 62127843434573) (lf 8265069181109560524844) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722662989) (lf 122610311200776) (lf 62129722662989) (lf 62129722662989)) (node (lf 3391803) (lf 1098981670956531720) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1417373) (lf 3342709) (lf 846766895805202468) (lf 1417373)) (node (lf 11363716799950966136868) (lf 1116978477548339228) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 104576584825608357357895706) (lf 1080966172666970164) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 112434676557187077582258228) (lf 1062972119015325738) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 12684861595) (lf 954870334661230632) (lf 9002857875967457067046) (lf 12684861595)) (node (lf 4094074925) (lf 7600842277067709333544) (lf 4094074925) (lf 4094074925)) (node (lf 123709958095056) (lf 9298167921729048674362) (lf 123709958095056) (lf 123709958095056)) (node (lf 16846250203) (lf 1062972120760156228) (lf 16846250203) (lf 16846250203))) (node (node (lf 8486285992611741450374) (lf 117658683621428) (lf 9002947954557074407474) (lf 8486285992611741450374)) (node (lf 128107132035269) (lf 9297942734051098345516) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 9150548944137946316878) (lf 1908841) (lf 1908841)) (node (lf 3383707) (lf 801730896981164040) (lf 3383707) (lf 3383707))) (node (node (lf 103915460059301) (lf 981901280086278228) (lf 891820484265033796) (lf 103915460059301)) (node (lf 63228026216531) (lf 9150593961442522431532) (lf 63228026216531) (lf 63228026216531)) (node (lf 139104396091565) (lf 1004406082002976804) (lf 139104396091565) (lf 139104396091565)) (node (lf 3293509) (lf 114355115524104) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 7231871364596804927524) (lf 1138823)) (node (lf 131403384938639) (lf 1135030264486920288) (lf 8560199086184591867974) (lf 131403384938639)) (node (lf 64327403610195) (lf 8855256906177794457646) (lf 64327403610195) (lf 64327403610195)) (node (lf 16040714415) (lf 1004396186532397094) (lf 16040714415) (lf 16040714415))) (node (node (lf 14161207443) (lf 3441023) (lf 9002902910864219226148) (lf 14161207443)) (node (lf 1515577) (lf 1117002669220626460) (lf 1515577) (lf 1515577)) (node (lf 51133398294557) (lf 1008919572671742004) (lf 51133398294557) (lf 51133398294557)) (node (lf 8121147447) (lf 1098983324385181746) (lf 8121147447) (lf 8121147447))) (node (node (lf 1826959) (lf 109962706051116) (lf 8707691958588081111082) (lf 1826959)) (node (lf 1564855) (lf 8264979106917989695528) (lf 1564855) (lf 1564855)) (node (lf 1925283) (lf 981902379933450326) (lf 1925283) (lf 1925283)) (node (lf 139105067180253) (lf 122609103208522) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 7046897705) (lf 1135014320695902262) (lf 7748569360841078079544) (lf 7046897705)) (node (lf 59928820162635) (lf 8855256905078282829868) (lf 59928820162635) (lf 59928820162635)) (node (lf 136905372803241) (lf 9298276025712291807322) (lf 136905372803241) (lf 136905372803241)) (node (lf 3326245) (lf 882798990016725000) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 765702102512386084) (lf 4765048839)) (node (lf 1466419) (lf 6420241642551826022428) (lf 1098989367538155594) (lf 1466419)) (node (lf 16443482325) (lf 981880382318805038) (lf 16443482325) (lf 16443482325)) (node (lf 132507124990184) (lf 105014501244966) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 12282159239) (lf 89620667269148) (lf 8707809048879858073636) (lf 12282159239)) (node (lf 33539064487979) (lf 8265105201110486532124) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 1117015860944044084) (lf 139103053766813) (lf 139103053766813)) (node (lf 66528306077753) (lf 1099000916973879352) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 88255274414894044227608610) (lf 1080971124496269356) (lf 8707755008982864412714) (lf 88255274414894044227608610)) (node (lf 11953868503918561476612) (lf 8265069178910537269288) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16443580645) (lf 963883575726948428) (lf 16443580645) (lf 16443580645)) (node (lf 2056439) (lf 1044950575089516626) (lf 2056439) (lf 2056439))) (node (node (lf 90067113590792198824411146) (lf 117661167280214) (lf 882808886963765308) (lf 90067113590792198824411146)) (node (lf 100949364644900102929432590) (lf 1008916279237279788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726059) (lf 122608163454984) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 909828284765110280) (lf 3227955) (lf 3227955)))) (node (node (node (lf 5033517067) (lf 3244397) (lf 7305739405685070168100) (lf 5033517067)) (node (lf 33538930286643) (lf 8264925057125391384604) (lf 9003074072938827055186) (lf 33538930286643)) (node (lf 53332287348821) (lf 9150593962542034059310) (lf 53332287348821) (lf 53332287348821)) (node (lf 16309182643) (lf 891817740988891178) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698111115) (lf 878297596123529256) (lf 8707664934791293583398) (lf 14698111115)) (node (lf 9224227824150620029082) (lf 7822194198753371848744) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843423) (lf 109963645648954) (lf 1843423) (lf 1843423)) (node (lf 136905574121656) (lf 1098983325056270396) (lf 136905574121656) (lf 136905574121656))) (node (node (lf 88859811120682653817520134) (lf 1008901984982138926) (lf 9002857882564526833714) (lf 88859811120682653817520134)) (node (lf 127007083520135) (lf 9298239969427482083368) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798663) (lf 1117012562409111628) (lf 7986798663) (lf 7986798663)) (node (lf 8658034785) (lf 1062970471157170268) (lf 8658034785) (lf 8658034785))) (node (node (lf 8633913991695749628042) (lf 131952334995532) (lf 8707800054874742849596) (lf 8633913991695749628042)) (node (lf 132505178595529) (lf 8855392013067104190508) (lf 132505178595529) (lf 132505178595529)) (node (lf 68726792233005) (lf 129757338238984) (lf 68726792233005) (lf 68726792233005)) (node (lf 3277117) (lf 990899676335603720) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1171591) (lf 3424633) (lf 9002857874867945439268) (lf 1171591)) (node (lf 65424633258023) (lf 7896026204447548293148) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003407855819) (lf 113263120072756) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104933028083) (lf 860290894866645042) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14832607389) (lf 1008913530189774888) (lf 8707745999584586399782) (lf 14832607389)) (node (lf 8389107757) (lf 9297942731852075089960) (lf 8389107757) (lf 8389107757)) (node (lf 942181) (lf 117661166649420) (lf 942181) (lf 942181)) (node (lf 2072701) (lf 1004413780866187334) (lf 2072701) (lf 2072701))) (node (node (lf 2751782949) (lf 123158389325876) (lf 9003001997752602951730) (lf 2751782949)) (node (lf 127557309112518) (lf 94563100688428) (lf 127557309112518) (lf 127557309112518)) (node (lf 13282160193960349040680) (lf 8855401042256591503444) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3260681) (lf 891802890870751240) (lf 3260681) (lf 3260681))) (node (node (lf 130304812884139) (lf 1117009268907638868) (lf 936856480538820676) (lf 130304812884139)) (node (lf 120410953392339) (lf 9298276000423524368428) (lf 120410953392339) (lf 120410953392339)) (node (lf 1135039063399415980) (lf 1004411579561197604) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260743) (lf 1098992666072973320) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 747687704002871332) (lf 1204363)) (node (lf 1071961176664227982) (lf 6346436651858344083484) (lf 8707800060372300988486) (lf 1071961176664227982)) (node (lf 51133264076869) (lf 8264979110216524578862) (lf 51133264076869) (lf 51133264076869)) (node (lf 62129722695761) (lf 1004403883113906214) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1286291) (lf 756694358065217564) (lf 8560199067492894195748) (lf 1286291)) (node (lf 3825655849) (lf 963856087936237596) (lf 3825655849) (lf 3825655849)) (node (lf 53332555767885) (lf 963886874261880884) (lf 53332555767885) (lf 53332555767885)) (node (lf 16712130775) (lf 1004410481391730744) (lf 16712130775) (lf 16712130775))) (node (node (lf 794657) (lf 927836092177694764) (lf 7674692304856976687146) (lf 794657)) (node (lf 1597507) (lf 963880282695057448) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 1135024767264325718) (lf 1876069) (lf 1876069)) (node (lf 139104664527037) (lf 1062972121162809418) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 128105521160359) (lf 954870335869190202) (lf 9002947957855609290808) (lf 128105521160359)) (node (lf 51132727140421) (lf 837764093791649836) (lf 51132727140421) (lf 51132727140421)) (node (lf 9150666052579048063144) (lf 107764958093380) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260711) (lf 1062942977795899400) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 9002776810074652622884) (lf 13355901063)) (node (lf 63225610002451) (lf 900814493943431196) (lf 990906273405534288) (lf 63225610002451)) (node (lf 48934106587207) (lf 8265069182209072152622) (lf 48934106587207) (lf 48934106587207)) (node (lf 1990771) (lf 1044940128051331110) (lf 1990771) (lf 1990771))) (node (node (lf 1507478) (lf 981891931620196380) (lf 1062939679261392932) (lf 1507478)) (node (lf 11585104750433446281242) (lf 8855446047466539712540) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139103053717661) (lf 1135043453861691444) (lf 139103053717661) (lf 139103053717661)) (node (lf 113643749955258445950943288) (lf 1004411581171810364) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 125905692598437) (lf 1135014320024813612) (lf 1062942977796276266) (lf 125905692598437)) (node (lf 125908377215173) (lf 8855392010868080934952) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906676933) (lf 963886874261880908) (lf 15906676933) (lf 15906676933)) (node (lf 2023663) (lf 1098993770618060882) (lf 2023663) (lf 2023663))) (node (node (lf 90068884532267569981440010) (lf 123158725681248) (lf 9002893916859104002108) (lf 90068884532267569981440010)) (node (lf 131405532717199) (lf 927836086473424940) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250155) (lf 122608834625544) (lf 16846250155) (lf 16846250155)) (node (lf 3391797) (lf 1098979471933243400) (lf 3391797) (lf 3391797)))) (node (node (node (lf 1663115) (lf 3375473) (lf 8560118002699601379364) (lf 1663115)) (node (lf 64325524299827) (lf 837755296490618908) (lf 1099008059235991640) (lf 64325524299827)) (node (lf 1549291054346977364) (lf 9298276001523035996206) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 66528306159669) (lf 1004418177033715754) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1279055281669775386) (lf 878301994170105896) (lf 8707691956389057855526) (lf 1279055281669775386)) (node (lf 4094124085) (lf 8855211866882985787432) (lf 4094124085) (lf 4094124085)) (node (lf 1843297) (lf 1117002671233892410) (lf 1843297) (lf 1843297)) (node (lf 8255135803) (lf 1004413780731969604) (lf 8255135803) (lf 8255135803))) (node (node (lf 100616656707719) (lf 1116988376039227438) (lf 8117450195821876772914) (lf 100616656707719)) (node (lf 8486466157489772093634) (lf 900815594528817196) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16577798375) (lf 1135030259721961548) (lf 16577798375) (lf 16577798375)) (node (lf 1056865) (lf 1062977068226936936) (lf 1056865) (lf 1056865))) (node (node (lf 7315234859) (lf 138546787221571) (lf 1062952873400926268) (lf 7315234859)) (node (lf 132506252353737) (lf 8855401020266358947884) (lf 132506252353737) (lf 132506252353737)) (node (lf 110016824881924623630434348) (lf 1004393987374891044) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3440961) (lf 108857557303304) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11745222791) (lf 3539321) (lf 7748515306650433257508) (lf 11745222791)) (node (lf 11437512781245968597014) (lf 7822257242551085383708) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029675210) (lf 123158724870196) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139104933028053) (lf 891817741525762098) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 270351) (lf 1116999921246863400) (lf 8707800042780114944038) (lf 270351)) (node (lf 95509714816837451367415836) (lf 92364077432872) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 106994141370981130044981282) (lf 136352864600140) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 68727329366109) (lf 108864469663814) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3825541159) (lf 136352529055796) (lf 846777890921480248) (lf 3825541159)) (node (lf 58829174317131) (lf 981879282806980652) (lf 58829174317131) (lf 58829174317131)) (node (lf 132506789404873) (lf 8855446078252865290324) (lf 132506789404873) (lf 132506789404873)) (node (lf 3391773) (lf 990882084149297160) (lf 3391773) (lf 3391773))) (node (node (lf 15906218149) (lf 1080981571400237142) (lf 8117513256112264724548) (lf 15906218149)) (node (lf 120410819158163) (lf 95662612316206) (lf 120410819158163) (lf 120410819158163)) (node (lf 7584211047) (lf 1004418176631062564) (lf 7584211047) (lf 7584211047)) (node (lf 3195211) (lf 120952453791752) (lf 3195211) (lf 3195211)))))))
set_option maxRecDepth 524288 in
private def p37450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x147c284850520a21e343b18799107e055c96f82710c864b74963428b9f72153482e81930eda11dc8c9851f051614fc8d485ab03d241443c8876710ae112c37cc6210bb5112e7dc854d20ba064c3b6851f051614fc8d481e920a21e443b3885708ee464c2d592c32356141c37b86ff0e0246948bf80f90c42177422583970686132c1f091988bef0f84953444b8dfe10d48d2428b9f72153482e819302421db496191ab0a3e1424282828b089604ec13091470122094405d80be88970a2c7dc918925861db423b9193064a46ac28f87950ed61fbc19d841d0df2468422580be85173ee48c4856f0a9a4b0c2a4876d08ee464c19291ab0a3e141c28285010df201041b2836706f20ef41eb828b0f2a1dac3f7833b082210748d092db08150a2e7dc854d20ba064c090876d258646ac28f85090a0a140c7548ead20a204ec0ec826904c217dc8bf91470e320244128828b0e951be67dc91890a9a41740c981210eda11dc8c98325258646ac28f91910aa200d402487730ef21d943b5878f0fd2213c37c476f82421e343f388490df304ec19d86670af117660c38033009115367dc81990a99153e374874a8a9b15048d48eab258646ac7dc854723121db423b9193073616ac192851f06721fa43b2884b0fd61d9c42b87f32332188428f85770af617642a7854d0d621bfc33286f90e6a22443b7883109c631d464783df19191fce2a3856f0a3e0f2c30f83790af617643328c748edb00b401592cf231111de02f92c32356141c281876d06420c8c19391892322468429f91a9071e0e342388477077246948cc86ff07461c944ef476d80be3ee428f85070a064b548c485470a7e41748d48193071a4bb43c687970ec61db440e87f325d64b048cc52eda0a207640f6807101e645fa975c61f0a0e140c02f838d075a0e3c23292c32356147c284878f0f221d943b388111096215c2bb857b09f213ec2a885532322436c020802901120f541d191a508e246841fa86630bb603d40ec8070a5d34b2c3c852d580be141c281838f25d2469496191ab2572017c7dc92bf0fce1d8c3f983310ade141c2818501071a4b048cc8379073e33d421d83f725d600c401a92d4a5d715bc19892c32356017c7dc92bf0fce1d8c3f992c106f20eb43f487650ee64a247dc85070a0246441b2804121b6061c02552e9a58646ac95c805f1f724afc3f487650ee61f9c3b1881325d2119423891a10c820fd40068046a5d3017c2838503071d4ae6212841d234a468404992b8a57f147c28385030676109420e92bf071d4b9e0c99050a5cb4a5c3f352b98a0e1414208841d25714b8e0c681db20a14b864298881107d4b7e19285ab09fd4b763208643234202748a352db8f2a1dac3f78321258646ac28f80932342107419d52d9824209a40f0813ca5af0c8419e841d0126468296ac36523214b4e19c85e125a31fac965c87110ad04e609192c32356147c28485030a8e14fc82e91a902fa04e409d81d903c607b413092cb22254b3e2a3905ca59309a43808672a58f09448a352c38a7a46a496492c30a8a41742a19189005e147c963854520ba14f4966c1e923514b2e0ea917f0586451a964c54520ba150c8c4802f064214f48d4851f258a0ce42a2905d0a7a46a495b8543231200bc28f87ef0ed61e54963c18d20a14b161cd805f23254b0e3ca876b0fde1e343b187f30a8a41742a19189005e0c8429b91a70a3e141c281833907360e848c991991f720e34960c3ad077246442a8803506994afe8d2847123414af63b4886b0ce54aee35580bb05214ae68d0847108191ff63fe88810fcd4ade0f1805d22254ad628c8505068d4ace316874aa56319543798252a55f1aac05d84508f0f047408284e70f0e224c41852ad8c1618e2955c60d043d4aa63738482828714ec0a152a789ae13c2004c39700114a8e19692a28bc7158c0cf8285007a05c22efc5e309ea177a952c0bd02314a8e2e0806907194a868c1819b21d94a7e37882d4811b023c0468118a53b04a40cd8140a5070c6410e526d825e49b2004c00900064a0a1e2c4dd07894a6e93981188f471db43d147f9905e1fe294cc8810ff94a5e3b187f2a52b04a40a35293815e0462003c0070002154c0aa527d865249f23d2c8810f494a463fa87fea51f001c00185ad03754a36058811890331da440c528b80120004944c55106994a1e3b2884aa4ff14e493f47b98ed21ee23fac7650fe94a162a39276a50716ac1c1479b91061e6a940c53b0a8e1504907527f86520dbc1a2527d8a8610e41a342198632086293dc79b11061e9a93cc8810f311ede3db87a990e21ea293bc129029149d605a80b9005117ee2fd85030bed02ce05b80b3005149ce05680ab005149c637380cf090549be31c85350c752e9602081708d1b024412846878d1a14143434ba385de0b7c5d18ba509162e828c3d26f0826107c8c3526fa31210648d0526d812219341285157815e02fa8a2c0cd01964522828c12102714106095850d049205ca132c265228a49b483b825922ad0996820826504ae098c828526d84b6099c8215145a08245128a4c091005214641295041a292097c1349040a293418c12e9148a28b414c8a28261230949ae312862923d134161e983cf1a09252e4a5822b13b549a601c803d023136466c8845d08b2360a6c8cd9108ae361a933c11f0639) (ReplayFast.packedGroup 6 0x4b40e941d1825a07421a2c329068911fe26c847e86870ca41a1434786520d1a1a0c32906810e46196839087170cb41c54389865a0e22346c12f0d190f0e26e83c2878313741e043c789ba0f1a147c317051d0a4e18b8292852b0c5c14a4407865e101a16dc31505b50b5618a82d485a70c541694171825605c20b6c12b02d905ce095817283ab04b40ea424d825e0932128c12f04a1103e197840e88130cbc204416b825605aa1b2c32b06c9115626d845488a7136c229445189b61142146c31705190a4618b829084ab04bc12a424f825e093a129c12f04a5075e09681d686cf0cac1b3436386560d8a1afc32b06bd0d861958360871b0cb41c6438f865a0e3a206c32f0819113626d844c889f136c227448789b2121a241c4d90905120626c8480890b136424244ef89ae13ba9bec32b26f94dde1579376a68f15049a3533d865e4cf2993c12d264d4e6e2a29294a60f04a498352af89b64aba3b5c12f0ed54aee18b92ba8bc704ac2f153998a6e1a129cbc60d0c754e560439393807205ba10ec16b02e2159c10e40e1823a03829c8cba502e2158c1ba538f87964ada410c83b10411f1e43c87c6a71b183431b538b961608cc1148cbb181601e49c4c3e3010d051e0b68501028d4e1e338833b10db1fbc43653858a7e0d1a9c1c5e50bd614729c0c04106e94dfe3a5821702314df6020856d06cd4dee03f807d00510cee190833aa6f3143c00e816ea6ef0c5c35080af05214dd6267875f09cd13b625c84eca6e70c6403c92aaa69b02c49a6537182364dbe171936d8186038a9b5c0d726d301d408c53678a6a168a9b2c11d26c720f407187858fca1e129b0c6e905a913ae26784eaa6bf117422c8b44a6bb158c2d1535b8c12181c28e5359862e02bc1465357906a21de43c8876a6ab133c08e84a309cd4d4e2b1859ea6a31cdc392534f8bde1c9a9a6c4db0d4e0d4c2294ac1a69a2b0424f8aa6a69b128c2558d5ca6971fcc2b5851ca6930cb42e0851ca68f07fc0a2534589ae13b216bc31505ad1ebe3ec87aea687024c20650b1a16210642099080a16342c420f907ea683095401481cb01aa0b6299fc5b10e554cf626c84db080d15ae2b585670e954cee0e082d48487049c121440b865e024c20553398dd20b5a673caa705c6339a99bc32f08154cd62a88035266715e4998c04b265f213c3bcc82f0ef14cb60578292a65704ac2b1816c85b30c5416c5329862a1ba416c53278b8201a40ea53258e9a1994385421f8632087a0a4c1290a8a0522991c5250af14c8630a86110a3913c621f8460866f0c8419b43df87be13c298fc37906ea0ef41b3531d8a4a0cea98dc7370da94c666aa8d63091e356a98bc74f0e154c560588450a6270c54324864d05b54c4618a86490c9a0b52987c12500ae06f2986c12903f60522985c52b06791fbe41787eea613041c05f53078a8e051a982c53d0e3e1a12981cffb201210747eb53018a06141437a4ba58ada2e9297fc5350ac61b8a97ec45d09cd4bee3a9831ca5f30c841d0852b06714bde29d8535210d4bd6371874aa5e70cac26e84db06cd4bc6365874aa5df015c0dd47b591021ed2976d2ed0ba617546af52ed978e17445f852eba5d614c42969212a5d7421c2949088a5c3062c0c09016a5bf4b7c8fc852f24914b7e294852b23f54b7604e840ea5b700b419c92d7808e4b5622587e8a59f00b419c52cd865600ec0418366a5930a045d252c780be0e2a962c0cf01960e2a961c4db24ea4b0601480c90231038626784e901c220cc95fc88b0efd4ae605880be8dc71b94371851ca56f01e40434145825205120b7c12b02dd46ae02f838c974b04ac5d251a58b7a0e341c480210dd614727f2cfd11fea0e6c7f251a18a6e19fc2cf51998a6e1b342cf51938dce12dc39551918656021c01d807b06cd451e062846ea227017c1c750db8dd60ff42414eab8a6a16d42fa49df8fc220e641d883890af0234014484b8dbe031c15f481d862a1bc43f9c6070e951e6626b84bb09d91dce26c83150de61d2a3b6c67f0e511dae32b809d04a11da627f92e10bc11d9e293813a8ecb156c01b834e8ec705ec2ecd0510a9b012423bc78f0897220c3b9428b8c1a18e209cc51f0272469c29d853920ba4624090802f089611dc145813c88ef04e48d3853b20ba14d4966444b8f2a1dac3f78477089645fa23bc7950ed61fbc3c9876910d61e443b388570272469c29c9189064214ec82e802f0a6e46ac29a91a90a3e1c040f68477067a178495c85ab232511de09c91a70a6e46ac29c91890a6a46a429d905d0a3e141c281839b258a0e948c991a525720e3c96484710c824682225c139234e14e48c48535235211dc1cd9193258a112a23bc139234e14e48c4853b0a6e0c8482e802f2356147c19e841101e64b5c052444b8272469c29c9189064214ec82e802f0a6e4afc8d5428b8272469c29d853720ba46ac284850504c2451c048915704a104e628f85090a0a4b0c8d58fb90eda11dc8c983250a9a417409081930516436c2a98033027246243b787630f32055c138844b02760984346914688971e3c3b287730bb104e629f91a9089614fc8d48fb90516436c01985530a9a41740c981210eda142428181d903c64adc889813903a61e3410287630f320552225cfb90516436c01985530a9a41740c9812125861db423b91932356)) (q (ReplayFast.packedGroup 6 0x20c9cf52efa50e1fa2641cc83277a1e1294dc06b24e543a6078929a99773f24874817b20e1302e0848086961717041e24a6f8bde18e23c2c78514de01bc9fc4a6f8f0a4fe4537878525de32ec4bf85ef181618f411493c516154dbe06c82d6997f49cc05f4cb78a063246289868894df29bc65f82f90f0a32449538cb6992329bc65f8c910ea612b408d93eaa5df1e1411593a6996320ac4194c9b81ca31c63c187e0970b4f9419d497f8bde0a2a3c2d3d50f0925f641c84e88f0b32ec1188b8500de29bc08d8cbb0456302c03c8231170a4f2c9c88b0b19220f6c64d83e125de25fc4be8c7114de32ec1158c0b00f208c45c2875d05c632c43c293ed197d1e1617186dd095a1c343c2936e996332ec97785c50c42174465f93df19621cac39691e30e7214dc10f815d0b3932c69778489093632c29e5ccbb04622e14a0e8cbb0456302c1188b8504662c2c65b811f19221d6c25384e910664afc9b7c07925de25fc4be936f18e331c49e581c10e72086416c815b01a24f5aa0ec06f14dd4efe0d780c3277d032e06480cb0051506e0588452a77f0bb49df541985120942404c82b1011505e0669328a82b0d242b78374a8271cdc39554118d461d2aa07c37d281b18141da540b8ca21d2aa04c579280f4a1c3c754058c8620faa01c7e1280320e427553ff8de20b629fec6e709621caa9fdc4a90ea213a2658c72b0dce32c29dfc6dd05814bbe9df92ef27f32e1495b822518154fde2db81d0a5df01bc97753bfa7aa4efa946c4db25194fd643587dca7e7027c0144847901e211a9dfccbb25de08c49df53f187ee4c529f7d28710a94bbe9778c82a7db4d149efc0c3091212c40728cb10efa20a49f0536d8296069a977d36d27da0f2c9ef8cbb19220f3497753dfa7be4fb6537811d05ba1d7c64884a727d713a49f4c833257e03a29f3c219043e18440ea53e58f2e1fc2641ccb70bee320a9f1c4b126894f8636f837d08dd4f7e1e98c90876f01cc1db53dd8de6121a9edc2010c794f662f6851ca7af01b401453d587c6320a9e9c487090a0fdc26553d18d3202a422353cf815e0a429e6c077010d4f2e03c93c983824a0a9d9c5d10e9e12b406286db06fa1c349d9846ea78f1c343c2c785111d4bbe6418c9b0b324bba9e2c59919054f0e06386df05814f06063846ea77f01bc5c253bd99220f2c1e68c9b277701ec043536ba6d613a29dcc56302dd4ede25e84eea76b033c24243658ada0d929d9c7d911194ba697485e0a76301e494153af897a4d129d6c6830e494eae03c93a0a753277c27453a7a56e302a9d2c6e709094e8e03c81c127431834941539f8c2e4a0a9c8c23307ca32ea9c5c1fb02814e1e40c87eca6ff1b6c236536da716320a9b5c70d269721ac41953418f5e1e2a99dc53b25294cb629a859ea63b0414423530b8c160f1a97fc52f270d4bf629a935290cb1b6c43252ef8c1618ea971c07d04314b6e1f1863ca5b3027432b8252a5a7006405252cf90d61c42944c88d0f0603928d2c12b2695452609793408edf14bc3b7514786324dfa3c3c4cf0f0d451619092d2843b04ac10e489d82564e4244dc3172659226619092da8ec700ac3b148978eae4bf244ac12f2289224e097914889db135c276488b89b24daa3f9c02d26391b9637287f291130c6499d488382564bfa440c321261521e619092ce90e316bc977486589a2451a41dc323251120be29892d88ecf04843b3482d865a46923f2c52725c504d60908134837304940dc41bd824a06f20dfc125037d06ee09281ba89d3133c274434f86460d3a0abc12302ad054e091815282ab048c0aa4151824605421c1c325070504ee090813a826f048409b41b7824a06da09ec12102790916093824486730c8419c433586420cd219ec32106790fce19383f2869b0c8c1a6446f89a211ba1dac4d507691d863f287608fc71f943f147d58fca1f523e5c7e50f95041641d81048f0720ec3c1480590762012407c83b101d1f6641d882c8f2f1f643cb477b8fb21dea3ddc7d90f7520964178824903720bc40d486390ca218a406c86510191f0643c87c0903f21e440f486b91162222415c88b1055200e44588028f9f222c3e747bf91161efa421c893108520a64498828900f224c40347cd91261f323e1c8930f85217642e886a9047217441147d790ba1f5a370c8710dc1200643888008f6721c43d948119106204241fc881107d0056440801490272204409473591321cd2448c89d0e69221644a8734908f226c39a4845912e1cd2421c8910e691b8644286e089ff210c27f4841908213fa41fc83f09fd1e2e42384fe8f13211427f41058f1204123b0c78b020900563b080148eff047426784e91066222c3bf936ca73b10d41a3446d89a211b2222c4d30889111e2698446876f13541db4385864a0e121fac32707e9139e26784e689c7133c27144e5899e13929c2c32927094dd608f9374a6c30c549b052a989b24aa21efc4d707bd4cfe39c933ea62b136c98a5349825a4d2299cc31526714d0e1979342a5ef14e497b52c98ada4b22987c5af261d4b1619692c4a58f0cb496352dd8cae4b72889c32d22254ac609792b0828704a40a151ab865a46aa3b2c3230ec9436e26c90daa5570c64955529f862a4a7a938c4b724e1086e18c821a84430c641104141825205021e4c4dd0791073e09681ce83a7) (q (ReplayFast.packedGroup 6 0x38b4028914501e638940f88e149c4b3884721873d062a0adc07a8e3b0e561c146744051a982390c7168b191bba151420884391c4a22043f387eb0f4a1ed4965930d00a14516336811129865304721831516323774052801f06321514344851303ae38542d686870dee38b493b81d924fa3894718c52b228938b658c8ddd0a8a49dc18b8315283e3864336811124fa38941d2839b074238ec7168e3103f607c421b8e211c2a0adca6186890a1a144c8d583d907ba167471f862119b9530e15880bea9832c646ee8545297f07fc93b54af85621b522efc1ff1c8501467108b191bba151493b81d9062e0c54a0f8e1903e2385415b85ad037206f40078051297e52bc71d87050bbd52be58c8ddd0a8a0c5c18a941f1c3210dc345863f295d52fe37b85df8456177aa57cb191bba1514336831506321a1c34582b10a2638740eb82571c2a0adc1224da58a8a4c3258cc66d293e386458c82591c3a0ac46d24e338b82075a6d2d4af293e386458c82611c8e0974710866d02ea36940158e330f2a4144299852d1c4a530c72154afa93e386458c825d1c420c540ec8e3781e60c22719cda5005638dc3f794af1c4a14cc71954afa93e386458c826124fa391a58cd4a10cda52bc6d2802b293e38640ba94c1297e1abc3668e470a62190c58c813aa97f5304a5f8e250cda52bca4f8e19062a53143c9885d298e10e421a80a31c8e38ec29886430ce61bdc381830d1c41531e29c831918020d04115859919455316a5f8e250cda36940158175027604d4298852d03ce391c7218e21298710e4a6154c1a97e3894a6094aea9871c7c34354c1882214e41a354bf8cda369401581750a6604ec3ca87ef1c6e38ce719833aa97b192ca5dc5370d1138ce2088415083e38cc71d94b9812652de07a80a4a96b1c7434354b394be0b9453854b18d6a320aa57c66d0262069aa56c551006a0d3aa55c55126455276322808b07e55266051830c9c532ff41158c808cdb0c5418b866d2931306e09e8b198ce22b9e42e87928cdb2c646ee8c1b0cda0c5c18c8e2904b238741598da50056527457394a3044a4142a54c05d039d38a618b866d15f20c647144b19a7362c62a53ce21056e385258cce47062a0c5ca0f8b191c324a5412d853b1c3a529658b82b29837529472385310a5e306aa52d39b1bba14cc93e8e249c5308a45fc4c1b9bba4c1c7124b158e3e0c2a336ce291bba36940c58317062a5284a0f8e1918363694a528e3f0d9a391c3218e291bba14c40158e370d5e2c5457d813b0f262174338866d08421bdc1728e3b1c4203dc18654a59c5237740158b1503261d9ca51c7950ef2013aa50c111017d526e32593429c534e6c58a8b1898372c5418b8c8305660a8470e4b199c8e0c5c94a853b1c7e2c5c64182b30d6e387258bc7430d9d2c56a4d8c1b293e386418a83172942377412c826104ba38747238e2105661abc3668da51c7e52740158527266a38a458b8b15014619fc1864b179c6e0c5458c8721268a38ec58b841f09c238941b48e3096330c5458c830d01ee4d1471d84a1162d5286a4f8e19062e1d0c9cd8e4704b6387494a82b30b1e1b3a60dd49b062a0c6460d82291625527e18a8317283d52760c982611c7e1b34723549b862a0c5c11c9499a83e3862985c3dd2615525e17992faa92b1b74421549385ca02a434c8239053209f497d87c30fb552460178335291f4f94828548d88061152a45c5970c6d502e32a940aa9131a5c11c829d04f5521e2a18344a90b0f9427754838cf61a0c990415da506087c0e2815d0a3952061ed92a6a8ff0f94953547da6ae1b1aa06c073281951ee39f8636831f00ac0c7853104ce51e60258477027551de019802d00964b5419b547581b21bcc241547380ea01dc014547181861b7415f546f86064ca2a36c6a9052951ae34c80a904fd51a63e387d0a8cf41d40c58fcca8cb1e5c3c5546389524f12a30c53306754d2e9a58710a78b0bb49e2545fa8be06640c5905ea8bf3eec0c68f70a8b349d4229485780ba04b442b52eda8b24bb45f6545d87a22a52a2dc11d018a12449b1d36309cd169e08e85a6a8b34bb46cd85d71ab546c68d891ad0d7249928d8c6b50d7646c29b5c6db26d5515e34a86c0a8ab026c04b8118957b1294253848d15792ace25284a7093e2acaa29c5d30ba22f2aa28c01700e1513e2c6863ca89b0c540668118a897033416c54498dda1bc4937851ca8334104a0c4b0b83a6183c5854d739ae63662436c86d0cd54f1e05493c6a7870b840d893c2a88f507c132544580ba16dc0e9544380ba074aa0bc305282d5106a208d739ac20f346b9544187a633faa1fc0cd267150f699c943b8c9a1a22a1cc0c5092e038a2d3c0c30dbe12443e982c08b4b169428085a6a86f01fc0b2821ea86b0284014543387ee1142a13d42701a60932a18c1f905b150be29e868482af00cc0ab53d58c2e4f52a13c76b284e093aa16c5bf03a950ae08e83d327f550a636d870c8fa71f4c07154278caa120aa12c80d106d508e11c884aa84308e415f53f981524fe2a0fc0910499507605d8452a7f3134c34c823904fa4fb63e58890a6d71d449b553df865e0cb424053d58106087a9e5c64d26094f1e34c827c8fa71e0c3e953c581861b749e380e48eff12a43bf53bd8fb21f4a9d3d28710814e7e0ac821b04321cfc0878292a723) (ReplayFast.packedGroup 6 0x5c285850d0a960c8401681d71bc216b411f8df9071a0eb441d92970fea1f9c42088790c8a53746fe423f8b5a0c840938315062e0e6c02b83390fce20fc00a8241047e330272dd4a7062a396c79f8edb1bea3c2401794e91dea0e6c19c87f10f2e1d9c828825d03b238dc75e54e9805e529c7b38e5703c641443ca878f0ef24a1c3108317063215dc2a5817329cb00c40254f3f9e7e37c470694e729ca37e2a73c02d006a0e6ca6f54e5805a154401a8323024e3d9c6f085ad29aa1e2431f86451bfa5374a6fce6d0671537618b8319074a3814214840d88e2017c206838f0032142c0b954d5805a00d4a6d54d3805a530279fc03500563cfc2a683150ece414412e81d91c6e3ae2a5fc02b006a39b279fc02b006a0c8c79f8e6d0fe53cfe0158035062a104479f94bf29821d9c828825d03b2078c71b8e4ea98300d42a654bf805600d42a683150ece414412e81d91c6e3b4aa54c02b006a52fa79fc5510646049c18a831706323cfc52f805d03b2075c82885a90a16144c3c68173252e20fc00c834f0c8a10f499b8f3a9ecf0c5418c8e329e7f017418a8319039e07648288f218f1e4a1c738c6210aed396e18a83191de23c347088f67005e00d472d8e711cda21e41cd8f211c67017c7194e6d8fe239a63bd804a9cb700d4a6e478580a2529c18a831706321e14280851f0a0614142a385390a8614fc0b6817302ea00c400b801903ae0954a6f8e69067e396c7868f631d2e38447b38e7106461544093802b0b5a078c828878d252e20fc1a78645087a4cdc79f4e5b862a0c5c12a831903ae396c73f8de51d1e392c74983230aa2048401585ad03c641443c69297107e0d3c32094a89cb70c5418b825502221d0c09386431cb6114c99b8e6d2982534c20b8efaa9831ad418a831903ae1544a6a85791bc253844244e6d8c863c147048f370056098421f8417011604eca6083f29cb73bfc7a383230c86049c18a831903ae1544a729297107e538441d8e6d075a16ac1c68e5aa9cb1e3470094e3805609843b354e18aa20c8ca714e6980a2529c3c2851f0a8e14e42a1853f06320c5c280816d02ea05cc18a8503002e075c282801904aa537c01883431cd23d1c77f83150632075c7308e0100563d3c09285510646538474382610ece1e34a71d297107e20ec2d785ad075a0e3478e54e18c863a1aa6fcdd91baa36f46e88da11b5236b42d683230aa204840f1864304c220fc3c681369cd30c5418c81d702ea529c7348dd91baa36f46e88da11b5236b42d683230aa21ad4090864329af4e9c2bc4e69a94e1d0c088845308220c5418c81d702ea534ca6b8e690aa21ad47088f671ce200ac31087e5280e15da734ce091ebe39a401594dd83c61762a6dc7790095535e3a186cf1a3a10fca6b842f1e6d53662d6883ea9af53542178dfca9ab00ac99a54d39e0a37d473f8f0d0056190c13086b50ce22b9c3b34785a9a61e1402854d380a2533608883170632533499543838b5e0e0aa68c19b2529533e3c6813aa99b067c05f54cb8a1a09523c2d4a7068a0d1c1bb83cb0f09532640c87f6a813149ca0487668f0b1d0ca53811108a60c5418b80bf24fa10bc367941f056605d40cd94cf0f0a3744a668dc88f0b1d0c36780350f0a3d1c7a78e871c0233ae1308cd18056532a3c2c315062e53240158e091c2237f46f286b5087e1e14675823919a1532601a804b08961e3ca648f631c123a3c29882610275532601a804b0ee24a5c2a894c9069e10fc79f54cf8e861b3ca678efea99b37646d694cd1b41533e7828df51cfe3c34a66c6b504c21e12a65c54d0ecd532629186b52669531e26a8073020953160e78e4aa987074472554c190361e52a5fc771009552a621e93371d09529e18b831927ef15b402081729d6b3ad49fb8f4f0d6e3d1a9fbc6bb0d723d8a75acea91d621ad475a51458b2a1b3a721c31706320e241c58e3f8a16005c0b94e2d81e61ca2712c5b52225388610180709c3b14e49ce4e198e4603e418744338a8610cc1a34e15862a0c5c04e865704a937762da85f296334b2c2ed47b7800600140de87b70489297e18a8319295119b618a831927ed07ce0ee82b71755014671281d914be01440018b191bba19b418a831703de07c40fd8e431c2a38842d6941f1c32095c0f982b71c3a38b40de81a10f4a38fc42985211c8f18842ee4e259632377418a8317063249dc28185050a8a15040e8824f1c86385470c8e3703e5297e58c8ddd0cda044452f81a1017d297e58c8ddd03de0c5c18a941f1c3238fc58c8ddd0e8e0c6472186370c4231bc6048225170607c40fd94a68bbf193412741ef8a8252fa028cb191bba0c5418b8319283e38640288e470bbe3894721854124ee07bc0fe8e151c42097c15b8bfb14be0be41158c730bde31ba712c5df00a2391c18b8315283e386439e85c51c4a3884393825f0e0229c471dc2e318e538962ef8315163237740fd83088bbf014418b8315283e386458c8ddd0e7a0c642ef92770a0615040e88e431c2a07cc07b87250615177e58c8ddd0bbe0c5c18a941f1c3201440f78e150cda2c646ee813f261a07ce2e28e470e7a0c54710872704be1c0415b8c7283df391c58c8ddd0cda1cf43a3831903e607bc72187271c42097c3808c0d063608ac70e8cbd034218da028c317062a507c70c8b191bba151493b94c11c86)))) (q (q (ReplayFast.packedGroup 6 0x14cc704423b8f0a08ec028465d8a1617ca206c41f1c0109062da91aa847708ec1208743081a19743c486d51c2a37c23c4c241190637c47048e151bd21aec700465d9c12384458b8c830d6a3802206c23b0482529c3a1840d0cba3c1478686cf294e320c35a8efe8cbb0c5c18c8e470cba3d8c58b878902ea05ac15980311ba2063c7584789805e04ec3ca87ef0676108c7a3465d8e861974367802f062e320c159817502761e543bc94dd1bb21ad46e4465d8e861b4475a8c82881b08ec12094a71cea1974206878902221d0c22983751e8e31ec21f8e4b1e6d1e2601a802f032651e2206c65b081a00bc190853d0482529c18a8f05032604ec3ca87ef0fe610446608e571cfe390c6de87889cff14f4a538317063239fc75e871f0d1606b4286816c9cff0c546dec2b706ea31a2660c1f90cd91976a538dd11b7a196c73a840d294e0c5418b8319198205d432e816b02da005c28581d706ea36a415b8c689983330401783210a7a048439e810b062e0c6409d878d0f2a1e3c94b87ef250e0cec19c94ab08221abc34386890e3a143431f85130c9605cc41f84830062005c1a6838f06fe370273ad4a71db6391e7748db9032637d6015803528f10eb6289868484830c54a7583ad1be239ec120825d1de220ec75c43ada9d6529c1d68df51bca391c6f48da1005a00d473a8e1104be37b411e81750ede1c8c70284251cef39b419d476f862a1dba73ac3ad29d637947238de91c2b14f4a538df51b4200d40168e090aa204443a184531c02385438e8e05083e0cec3f39297069e10fc6fe8e4b8c96024c21893369c2b3804a538df51b4200d40168e090aa2390c70a87e708624a5c6fe843f069d391e18a825b04ae38446f6883b8e3e1dbe079830c875b0c541d6840d04ba19743b7853d0f1220ec100830a9c873854208833a9c2b0c5c18c868b0d0e1434158816c907700bca538ebd1d8e36d4a5f833b08221054345864b1d851e2601794a70e3e1c7475e8ecb1d8e107c19d94bf1b691dbe32e802f294e0c547868ed71bb200d4736833b01e60c347a78723083e3d6a32ec317063205d40b685010a1a19747b181931bb1197618a818d1d9e1c7ca4c868a881b53aca538e971ebe3a3c20681931b59103632e802f081a414232ec31503b219b472581e1162a39da206c53d0f2a1e3c3f79287067652ac20886af0d121a1c325871d1d0a106474543ad805e53aca53865b04c2099c73a8e7f1d1e08f40ba83ad0f2a1e3c3f792870676199ca5543ada0a21f940ec866d1c9508f618b94a4847708f411d94eb04820eb470482611d1d0eb6a75865b294e0c5c1d68df51c1a3794321825b1bd2368470a817529490eb6a7594a7062e0c64130802f1cfe3a4ca69816b02ea53b441d42419be208fe1308e7a8477529c11d8edb1dd237c477685511b72064c0158f21027508ee11e94a70ede190c206823f1bea3c2411d819329d2538c77a879507361fbc43c423ba94e3c2411d8e471b8216b47b38e56847f103411f8e0d1baa00bc2a88643024e0c8401a8193295252fc94b883f06760ce41a68425083a0eb41bf8f571e763c742388e42847f10342a88643024e0c8418a8317063219746d08035005a38540ba816b02da005c28581d71bc216b411f87891bf21fe4120838c9c2b1544093832129ce37e47b38de10b5a53543c4465d8c860c5418b83190cba05d40c9816b02da391c00b850b0b5a075c6d4476f847a3bec7048e8f005e38543b78f3702ea530a77dc321294e3cfc6fa8e7f1e1204840178e150ede3bec0ba8641083a04ec3c687950f261fbc42e87f3110219cc66085cb107d3cfea628e150ede05d479f8e0d1e7600bca61c41d170b2e1409d4f3f8ede05d470a8315062e0c6432e8dfd0c82107479f81730a1a093a79fc321062a0c5c18c8031002e006412a8da10a261fcc0eb87e71bc20494a70476f862a0c5c18c816b02da0064a65465d805e04842a8832102761dbc3ca878f0fde4a1c19d8339295615dc32e85c9107d08f611e94c31e7d537601a804aa98b529c18b83191cf639fc6f28e93005e534c0b5817529da1d9aa61d4a7062a0c5c18c8f5f29ba53ac6f28e93005e531428594d302d605d4a76905103b2078ca6154ed82ea154479054d3a98a142c01783150632005c0eb8dad1c96064ca6981e320a153160178315062e0c640b6817302ea005c6d694d320a207640f194c4a9d70c5418b8319049e0934286801902e53d7e18a83171ebd537618a83171de2177c73d4f5f9cfe177c7864f3f862a0c5c7b185df1d1d08f611e8ee9081b10346e84e5b80ba075a206d4a71e0a00d4704802f1ebe062c0f485d884830eb41a6423d8482396c6dc8dd5047637047b3823d0b5a36a211ec23b1b82391c31f8645005e0c5c18c840d02ea05ac0b6823d002e142c6e29297071e1f9c2388339074a3732206cf67005e0c5c18c8da91b8a078c82887950fde0ce419d83a5082210346e64e47847600bc1908cc1024e21043c587f50f2e08f40ba883b83d2414211ed4a7062e0c640b5816d0062005c2858dbd1b820e341d6883a847700bc1908cc1024e0e6c2d581e9047a08ec3c487ef06713306a5385511b7908f62d5839b005e04f43c892cb1c8d08ee18a8317047a08ec6604e5b9b42090609394a7062a0c5c18c8e5b02ea064c0b5816d1be237d47088e0d0062) (ReplayFast.packedGroup 6 0x3d54a8e8eeb0a5e03d421584c703de3ce437b87231c161904768802f2a0e09a495e87ec9b7b14046de551daa1e3d82796cf612a4a3bac29f83451e9234fc78d8aab2a363ce4233843f2a3a3c1c1ca83691e5954962448d7b1ec234fc78d84d709b20cc41cc80a303de382ca929527991a298c2488c8aaa4b3d941308e912a1a10ea6bdcd7b29f63ce26bdc4d709b235ec7aa94ff81ea130a6bdd4ff1eca34fc78d8aab08ce106c6bd54ff9ec234fc78d8aab09ae1364a7f8f5508ce3d24209843f1af23c1c2708f2d1a1a0da4a9254ff89ae1364a7f55259a820e64775552388323502a90c71d09ae136421b84c09af7135c26c8d790e823d24367845b1af5547e26e84db155610fc783937d1c82048c69f8f1b064a00540198dd2aa3b135c3a084d91e921b3c6a984d908b6355aa8dc42f29f554661158c52aa2f136426e80690b820e42262c721098954563268252aa27135c26c86f7098d5446a208d2aaa1b136c26c94f8a8ef374c0bd9476aa171cec9ce80f724fa14fc3934d69822602fa555caab0e8a18ec6b483e309b633daa84c3e32a0935a63a284d709b6136426e8d3f1e3654246b58d69091a3d54a858eeb2a1a18d4a87c53f273954361f195051b21542e26e84db07263cb41f18d02aa1334fc78d84d709b613641be8d83079a3cb41f18d16aa0b14fc1a24d918e8a18da69fc4d909ba4b1a555c4d709ba2aaca828f2d07ce374c26c84db1a9613747a48d3f1dd60dd4016937d1c8200cc023877b0fe236447aa950729f635d420a8f38aa0f104421b833b0a5e3d926c8c4db09b2135c6c1849f094e35d40518ab49a7f3d2426d84d909ae360c6a5874124fa1b3c6c88d75014610d455a84a71ea92aae26b84db09b213745558d6b2a0e3532555d50909b6137455583d107a634da555d5090eb6136c26c84dd258e3c6c555837d2a16122c2488d3f01462a7aa85c4dd09b24b1c78d8aab06fa136c7aa80f52a162a7a555c4db09ba34dc2468f5501ea2aaca85c0c501c1542626d84d909ba35b46a78d852a0f0df49638f1aaa0b135c26d84d909ba360c6c283d11ad1540e08f875f0db6123c179949727ea1c2aa80c093081d53fe38e84c0a9f7136c26c94faa9fb192c99e54fb81261022a7cc32f25b953de2a09276a9eb136426e94f38b6a0e22a78c6f301b20b6277dc5ab0a563beaa77c12b025206921b2c04106c90f5e1eb83c6a9db133c2508663112e51769ab86c09517517454554eb85560a4a738c1991ce153a601b8154a9c3158ca4c54d58f9e0afaa69c56106c55336373847ea997119c6a054c58b6e07dc2fc54c38b6e17d2a5fc5b5071952a633585d10ae5529e2e0838ea94b033c24354a390361eb2a4cc28102e14e1e2a98156a6871e8c3c553418aa215e2997d4a320a14b461408250a52302c4227528b80ce01a416c4f678a0614041dc8363002e0e327b1c02f0279071e0e380d505a53c76045825d048a3c7409e479d82aa08d43d9879c9ba3014418b817502fa05ec15986cd1ba13d7e0528f5b803e01c2745cecb04ba3a2a7abc17720a13cfe3ca87ef1e7700bca304f3780a2081c7304e1984020c5470c4f21862a2c5278ec7b50f193c360fa8a5e9cef022c73b4eff862a03e4390830c9cef19141fa4e098e3a37f629e868a9bcb0e6c2d585e09bc32dcc1718a3899db003c1224cc18b6a17e257cc20703712a0677f805094ff1f8c43f4769856e3302206d49f081a37b46f2876905be37c46f6825f1c22380457c873d062a042c53f8431086e37f42418e05268a028c1798ced0e563c341788a8099db33b46778491150d29fe6f6831505e20bbc53f806f17412be62088415083e37f4a5c8e048ed30c542068ded293e37946f88af91bd21da46f082b700a237e618c8cc1840e2fea3b4cded064201440918f6714be33047618df903b238342d485030a2614ac1cd8f211e3a39dc70884110d161a2437b86cd0ed2154c7044f218c8619147088dfd0862024c9a1868b2326029278ec05102461cf418b83190cb61c043938c0d0ed2053c63347bb848a1eec3c54f0d88ca1c747128e0508ce37e2206cdf1062a38dc100840d1cef383429580511b423a1401981811ced2fe62158724881b3c346fe8411081a381407c809301492be657c8f1d17f20c54206830d01f238125fccbf91e3b0c6c6f64bf99bca01441398315062e0c642068e050e4203e4708830904b607d45fc82071bc1090e3da82429e1b10547004c13808600a257ccde515f201441398315062e0c6412b825b1bda3844079830d061207d46f0820718260a9433f8c1895f30144139829700a2052c18b81a302fe2be2784c1f114bd3c1693c81549dff05dc09d4efb867a4b442ee4ef5a70e0fca726c5351c993b6e0bb80509d870c5418c8e5a9d6b154430f85769d6315447494e9780924cbc2bb4e938c5215da004c3af00124a449454e8f8aa215da11dc13b27ca0ce2028c051299a08ea742c02f005a368273fc0f300e139d696a833a9caf00b473b4e43862e0c642b1817300624cac0ba819f033a37a474e8db10a6600bc72185d89c9b18cc2ce4e4383b2076c3c28e4c8477014411d8e4303365282723c5af26824c3a721c12b062e0c640a34e3f8a0249da70ac175009536f628585f88f0b0c5418b831903a238fc0e7423b8f0a08ec3c4c7890a4e14946f847899dd2)) (q (ReplayFast.packedGroup 6 0x3a8c6dd8e27031a00ac7354d2589ae136c26c8d0d1a42345c67c8399094a3b94693845b0cfe3492737c4191d290fc63bd87fa86ff002c1bf8e6f0d5e149c29e927d1d4606342bc88510f2e04dc0f381db1d760fc472a4e9588263b92737c37f0d5e002c26c8e25031a39ba749c4190732532a737c02f0a4e04ec3ca878f0fde4a1c19c85791da254841cc8d7a9b0f10fc6c34d9b9e6a0e64789437f983a002c2938c950a7a1364641927d1c4a366c190802f02761e343ca87ef06720cec20895210d1218fc1bf839908323c4a1bfc527024235ec78c837f107d366e26c8e25192a135c26d8edf1dc654847738467195e329c22d8ee4992b10c4a7d4c1d831a002a1c0c281049d0dfe26c84dd07020dfc64a46ff8a4e0634749444389b213741c443b383de1bfc07a84d709b2130c37f8f6100161d1426b874109ba10dc3678c1d0f0e18d41d98f411e663c9435a951087671bfc60e83b30885307621b80f50e76135c26c8c1d098e1c9c0fd930d00e2140400b92f288871d0421b86cf01ea002c3a2873b09ae136c26c84dd0f0e18d4221835f0a024c34358c727098d110e77c8f0b1e1e3c0430f86b51a5d0ece3a086ff086e1b3c07a848900161d141a48c1d070a110c21f8f511e9a1e1c31a8f290766187c3588d2e8f0f1d1426b84dd0c6e0f9a1d9cf4d00161d1426b84d909ba18d4794861f152a341c6948d23018a0ecc3c343858e8a135c26d84d909ba34745478d031a2e34643ab80c501c20f2c31a8384983b10d41ba4beb824a1484a6c46ff8e7607bc37f87251b4a1caa37fc1ef00161d1439d811709ae043426c8beb1ad2366c98c81f10c6e4a0c16c86ff1eba15143fe94d1253a3d647228ed51cde3a5410382b7183a123c60f529d821a1cec16c81170e8a4a0c94e8e8d1d9a399c71e8621056e081c610529d822e1d1494184d709b21c14711929d1ca14c660a486ff1eb94a761038621189e123c62a4f5d9ed23d743828ed88dff4a7437f87031b363b5294ecf590e023b346cdc1fb1b2b03cc1894cf184a20b6a5f5c1ef00161d1439d810d0c6e2fac6ca8d9b1eb207ec0f886211d9a0b6467882df197936563a2811709b236540f892832a31366e0ec84db09b2366c310952503f607c469f8ed51cde3c7c6298125064a0cbc96e951b1ade3a54777863f056e14947234d9b89ae13646cd4beb8e8a18dc005874102922fac368929d0c423da475986b704622fda94ed29d09ae13646ca8d9ba632366a94ecf591eba3abc31086b71b392fae0a4929d24ee050428f85030a0a151c0ba8d6f17d63d7471e8ee71b9e3cd4019952b883a395a5f5c1170e8a087c26b84d909ba0e245f58c5325da188498cc48d2631314e78f84671e792fae5f58d95044e314a2bad3a70ae9171e2e38572a647154c2a88e0aa5df4bbc99155298dfe19aa3cec2070f39549626d84dd0aa615447b2476380661d8aa8ed51d148d547e73e87fd1de5547626b84d917da12445f3550189ae1364a80550b8a8e0d1aa83c723098d003e1d7800eaa0303dc26154d78cd6174c2bd54778aa600cc0c38154a5cf149c973533389b6137401a80331ecb3c2c9be8e44898b03dc26b84d9086e13127b1c5b703a93d8621594fa9eab16bc41f4f498aa6154479ccddf26fa37da704c4371c113cb635a94d69e372a9c2488d5c9dd7135c26c8d251a56344c24880a3152d3b4626d84dd0aa61544717937d1ded3a8e26d84dd0aa61544748ce2726fa3b72735c0332665382e26d84dd1c724df47804dd3832653726cbc4db09ba39249be8f0e9adf136c26c95009aa3136c26c84dd1b0e35bc1be8d509af7136c26e85530aa2226671e937d1e05205e26b84d9092e128c6a9480188ce39da3fec64d0983024412943f59d8209747178ea31d060a0493643f18e3e53121f7c5331ec50e1626b84db1a320f4468d403787de20fa007c0370ab60d32005cd3f1e3635ec2d584c11dd60e6c0058f5507e23ce423384191002205c7b2864107ea003c00283850ffa220240bc3f11e72002c7aa8d3f1e36119c2608eeb083235ec4008e771d2249b46cb88991c1520061cd85ab102e206440087ed070a000c4404d97a736044c555c2ab017d22662608eeb00163d541f88f39083234fc78d84671af614ac1cd85ab005e22043f387eb2532204c96583851cee015c7488e6b0c9a024412982c31da21c140f685e087e3136c26c832f25ba3a440058f551af61304775852b1a7e3c6c1cd85ab29f602842188411081e3d9431f85050dfe0cd43f687eb10ba4b2c33985e104c2076493b8e0a801734fc78d83f1001635ec2608eeb0a560e6c44c8dd287e334fc78d8d7b0b561304775839b1b2e1f9c94c83851afa2aac2158f391e920fc4a8f802d1ba5365e6be84111af61304775852b1a7e3c6c1cd83349afb135c26c94fe8983135c26c8d971afa1304a8584c29e0f1cec26b84d90982130c07c87269afb365ca8d8f3924fa3d946bd85c51a7e3c6c39d84d91eaa1c9420d84670dfe35f26cbd51b1e7249f47b28d7b0b8a34fc78d8aab0e76135c3a084d91e921b3c21a8f550e4a119c37f8d9708b6364a216c42d29f939a6734878a9af735ec7968f0708723baa783cf491e5a35ec2088f611a7e3c6c55584db09ba10dc2188f5503de3ce41cc8e0b087e3c1c9be94771c813cb66bd84111ec2135c26c8f651e5a) (q (ReplayFast.packedGroup 6 0x20be2b787450c6e069c7228621167d1ede3db8c951b2d1ede3dd819309b6136419792dd169a538c3c9885d04c2190c29384fd0ce21e8e35a8e0a8dff136c26e8e9089fb135c26d84d909ba1044a7d8b4309fa4df437f8edd083253fc78146ff882253ec5a1927d0dfd13f620894fb168613f437fcd97082e382a27ec41129f62d0c26b84d909fa389c20c94ff1c7913f62088543068d0c46293818d0dfe501c09d41538aa615443dd856f02a6064c67541538a96154c2a881531c5613f45a6831109e615bc1d987a3005609743db882f03b21e5482841538aa6154427e8b4d1c360dfc9918b85062213cc26d84dd0ade4df41d987a304c209740a98d971d7e54942628d7b24fa3a8c1d281e92921386e188856f04b233aa27ec113017e15442a984f30a9615bc1d981530f46549401584fd1b2e49b41408e2b105e1e5482881d903da1eda417c54b0ef220ba27ec56f07661e8c015952526462e1427984fb09fa196c35a8e1b0fe63a8c0f490510f262174a948d7b086a3c1a70dc4f309f61fc43f687e90f2e217494394d720a12d3626d84dd16990c462a885530622382a70bc19b260d366e0c9813a99d70ecc3d143118aa6154467583111b2d33ae93e8ea3170a15442a984f30ade0ecc3d1878b03261eea5c2c5510aa610446758d9729fa2e145a184151d4533ae2a88553082e10845a18f611af52e1620885510aa653f45a18413086635ea5a6ce8126fa386a5a1c4db09ba38d49be8efc905f539497947bb89b613746df937d1b4d0c4632d85510aa61d042b783108f6f136c26e937d25e6388c00b8e7e86ff136c26e8ea126fa387a002c1210f7620fc00294ce86231b3ca588e0a8443064ca714153806e098c1d9800b0a96154c2a887a31b2e054c7158e1b25e600c40c68ceb1b4d054e005873b09b6043426e937d02a616dc0fc805d03aa39fc16b41538aa23a0413084d91c4a3b4427d84f90e76043416d8e5900ae054c75f82b703c206f43db87a50f1a20ba0a9c4d709b2080407983110e4635ec0ed8b7f1702124451c4037801600dc2a982630aa2365c2a5837f02a62d0c10080f3044238aca2892f29687149c39d810d05b2507c1408e2b1c2e388c97981e104d200c40c68da711fb04dc015854c82a7002c2a985511b2e152c29385b702a607e402e8e2b03aa4bcc16180311c4606346d382690f5f00aca3c403780160dfc13180370f5e39240be84d91c4a3c8ca868f41064e149c0908ddb005600cc0258771089649e43c78155270e4144102827103b21a34a22863f1eaa39ca3d7c4d91c4a3c8ca868f41064e002c293812102960a040a98d970d1a39cc31f85af107e376c3b881930056537201bc263006e0886140868d0a0a144ca0f84dd09b64df4048950d0e76135c08684d902a60b6410080f3014a0884a83843a844317d41a2950906ed054e0fc87af288900de1bf82630766002c3a086cf0442063401b85b7288a017410281d505862d0c0a9802b00662136025880182aa06ce93c877082a7372c4008db6806f1364712800b0a4e0484a8680371c6a38bc70b8e39064e19042d78f2c806f1364712800b0a4e0484a8680370d6a398c78b8f331b960c942d78641005600cc7344037aa1a002c26d84d90af22124426927910ba2e1413882ab270e054c5708b49169a23f46d58dc7036600da5c2c0910e760434346941f0c7e144c28282d901e60294208866b0dee17e2110c1f9022e1d14110800b09b23894100818d034e2d0c6cd82691709366e7288ec9040e1ad457a4b8589b2137457f8c83160a2c0435a837d1e2d2d0e7118e39100309a4a58478b805e2e121bfd50d04c60ecc0058745022e384c6ff85230c820dfc3d1878b288a087c3d7c05d012204bc3a082810d1a1464014815b0d9e0aca3d1c4db09ba3d223c5c4d91c4a37ec6f185af024a148ca868dff0c820dfc1938091107e1e2c42488690f5e1e8c07980a50822380c35a85730cd6186c37b85fa8f47378c26c8e251bf61cec0868def05b2507c1408ddf07eb04940ee820710e10dfe26c8e251bf654346ff83270e76043410081f905b2378ca0f81250b5e09c41408ddf0aa6060c103878b0f46054a131c3b300161cec08684d9192a098c6ff8e2524fa54846fd8df31c0e14941cc8419066a1f9c40988011bce1ff41bf83f516860804a184b438e760434a2282d90e3e36521fad26d05021d1408b821e86ff19341d98deb06fe0c6c6f7437f8e82366a131c00b0e820dfc1fa952116863abc12c82631d1a3b343268d9b8daa4c125a1d27d2a423b9c0178c951e6a149c29e8f45082a0cec3f387f124f21e5c5a1871f0fca53147334b43aa4235ec39d810d1d9a097474687fd24da0b6413882810b6e07e402e81d31cde38f21fac37f0016149c26c927d1c4a366c5a18ed11dbe00bc20c833b0fce1fc43f492790f2e4a1c72f8e9507ea3b040be825d20a23a0c0ec81e124da397413885b700ba39ac0e94e9589b2389429e871f0fca531472e4e5f9da2149c0c8825904c615e47418ec10d5e4f2a6cdc4d91c4a12240058527192a3b8c6cd802f06721fc43cb8e5e9cdf05f4735c20502a5397e64a800b1b8e4b9c72f81e71d89397e64a853d0e3e1f94a628e5e9a4b03cc0524b43a4fa119c1d98e6f1a4a002c26b84db09b213741ba937d034e06345978b4307322d2c772845b0a4e) (ReplayFast.packedGroup 6 0x405c80e839b2962406aa4dc7390e4e2fd43808f84a86341dc367906f0d6a2fca983c5030e72523456f8b330e4e07ac0ef854320ca40ac1cd83a1167a41a4a58906a86670504a18814120ea140c39c833303ba40f4991805d204a074c10293070e4e150c84394459f065076016803329354c1e0a0944920e90cce0a090750a061ce456994450e4e1a0c2a18ad71596421c1999307204a0b7c567941d29563e0aa58c73907764a2c1c654ab806601740e98205293751dca6d87a0a83b409481e82d9040e042410c8ac8a60f41d428285030e724c8c81e941d260e2b3c15b904ea88b0504a229074a92308b45e4548d95be51e659985d716ad51c61dd91aaa89308c4a0c544595c60bcc565544195c60b9456780cd27c1001e31485030a3e4d2c0038f95040a510a873c6290a3e43848778f891dea1fa4943857b0d6a439a19cc3cb0ade0de45dc40078aa615dc424884f24f21fbc0038338a86306647c1542b8a0a140c39c9323283b4c6416c828101320942a0cc2f705de32f2a07c7390a8a1c9ca075415840a084c438903ca81f4e1c5fa53fba8ee3f32991c5030a024c8a9f0cae305f2287a9e5c21328854e1e1798b82a6d72fd41728ba6a69700b477a9335806639b2999c70117e94c8e109816f002e074a98cc73905aa0b5c109930b80ca074a0e8c21303a14c1e28285010502526400c8254a60b4c140f581dd22794c168eb81df223d3c763228f1c9c8f0c94723415da6420572979c73928913abe3518eae9d2b1d3474a4efb87363bea738c5211ce14b9e247936aa5bb00f4a0c477f85d61dfa94ec4231d69386e04c8e1a8a9f0c542a74de58a563792039c073281d49c606393e0828f04a40a34897899e225a792c5331e49397e05b8e5ea4cf00ac97348178956205a8acc0af29d50f5e30583d69ecb1a8ca464f5d85da51c23f9c11d27f50c8619087f290e304944384f558ebe499a7a4c1f928893ce6218949a9e5b01ec9854e4189b249c2213c4271c813c9601783389e0f079c0ed911e9dfb089411488d09df30c4c06682da9deb149443c4eeb8a8e4c3276ad45f0312065c7c04ed19f7e065c8064eb58a5e0cea759d3e7039d3abe28d851924ea00a41aa84529d4f02340524ea58d565072751c55d0abe1d2a750c53906893a5622e94ec9d231a5c13e4e8d834614ec0d5405980ba01649414e838eb617449a5942a9d031cfc39c865926b539ce01f83609cdf15941b14e6b8e8e1cfc26d80b908a639a601d81189cbf057c1494e518da21514724c19528bd391603b81189c7b154c0aa4e35a3e209848ac4e2fa7364a5429d823c9c3f15ac93481709c370434085940b04a5374e26e807b02312a7e22d8a9e9b37366c1d2839b2395366e8dc839d236536167be8fab04ba3f1a6bdc2df05c629aa6bac2df05c6299a6a8c23904d90e3e2e08069096e0e3a6a5c63b034e18240b94d3d828206840f7863c9a2f183c28e4ceb80ce11cc1c74b3d80ba075259bc7390e492ad608e80e4953f1d5ca2b482f872e0ebc69e478789b6136425384911a95110e26b84db09b22a7c55a848d156d064693e8190870b10fc2098d7483230dfc191815309b213742b78ceb0a4a0ecc1318c9503220e147018f4d1e663a24090802f0c8a110c41f87e706720e6c2b9d2c71e2d110e2d485ab08863c5a1c2c1910ade32541bf826319d60d241ba856f07660dfc19183851bce37fc3c3843f0c8a022c20a8ef4870b15bc1d98525005e20bc3f387f10fd2204c3bd92870ae60e146e98dc71b5e187e21f949c870b1abc20f861f08b203d41c2482f89ae136419d841129fe187a3c3cda31bfe10543f945738a4a054ca5585730c422cda30fc415083e3cd20c8c37f069215bc67583b304c63254213926d05020dd43a0856f0daa149430f8e031e9a3ab401781910f0e3ca441792f88f0f15bc3c3461f8ade1e1c3a284d709b613742b786350c3e1aec68e8d2b288210fc792461f8e8a15bc31a84db1d4e3acc752843f0c3e346a59dcb3b08b62cf2675cee506fe1d1426d84d90ade0ecc1318df3192a3bbc771843f19d610dc7738d3f1dbe119c31b86211b0933ae2938ee506fe0d2426b84db0ade36ec1ba819300563464685845d26692e169638ede966f383c0c98dd6905f1fa49438eb4884f38e41bf8427105e389c26d84d909ba546c69f8e351c5e10fc6818d1706fa33da417c42706fe054c3a0856f0a4a2cdc5c28e3529f63d8421884111c7a1b3c4178eea970b10fc20a833b0fce4a5c1a780351b4d2cde01783b31bbd109e213941506fd109e69f8e2f06fe1d042b78b371c7a10cc367882f084e2d0e9c28f06966f34fc7178b37270a39141ce87410ade0d1c2828543267a1b3c724882f1c6a105c6a34b379a7e38bc1bf87410ade546c21c8e350d9e20bc21f8d50884f109c6a8843f1c6920be72486b51c711ede16192828f470f3c59b437f86fe13f42b783b289fb136c26e8f3886ff13f46cb87bb0056149c0a9856f105e1edc3d18d9b0442099c5a6803706fd1e8e27e8d970f76064c29381530f1e4a1c3d18578905f00ac2938e7103d221443cb92e68f6f136c26e8f6489fb1edc5a183270f7600ac0c9852702a615bc27e8263105e10e437f87f30fe21fa43bd92871ce24ccc024482f8ade1d143dd819309fa098c31b813109b61374417937d24fa3c2c1ba86211a21))))) (q (q (q (ReplayFast.packedGroup 6 0x512a330c5450e7e14ec3688381071f1c0418d91ae870314ec8c0838117ee0a945c343818ba21514a29838116ed0cce19985370a8a41cc0f58b9f0a8a14dc8398543210a1ce49c38bf50e562e0c971866105e2291c1c78d9d17912e7e7e283330a6e151431290ab20e607ac2a190850a0651c484f839b034e2ddc0f982df173d3f1619985370a8a41cc0f58543210a140c71ec625215651c44988d9d8736427a2bdc59317710cce2bd833298bb1a5c36245cb8b96420c1ce907a8b970e6c1d2909c8af71ce439381eb0af50cce19987390e4e140c28f90730a7241942e581df205601740e98213202a31740ba85931ee600cc1188d310bae358e01694de98bb08c4116948c8b97172c2c98bab97722ef45aac5d11759172e2e58bf5161708cc57145cb8a72276428185cb179127662e8893184662b4a199c53b126207ac0ef8333224924c639c87270af614ec8f5873f12622fd45c186650d9e2fca498c53b0282066c115893116de0ccc49a4931a3d61cfc2e88b770cca1b3ca2943338a0624c20d2c007034a2c2c4ec83330a760c6c8d64b0b8a6e151486449d9800e069439c87272892001c0d282150e721c9c2ba49d58c561b1443b8860926b01e410c4931842a2cf22bdc2150ae90a4e41b81d190c618aa0d2d1e90a7641d2003c5030ade001c0e88621126207ac0ef82930a8a414c815805d032e074c10981a5260d0a4e0e880071262077c0f586210ade140c39c873f0e4e1b44149907720a640ac02e86b7032e074c5aa821303490a4e2b7873f0da2077c0f586210a3e151c1498935044a27547468175042615ea4eacc5b18ba0e04604457b9f2a44a488c86b70af6367442785d70fde3bd249ac29303be07ac281911100ba0efc0e942938ade1cfc36881df03d6188449a819716aa0a8435b8b11225202bc9918292926b077c0f5862122224c8c86c818328f124c6310856f0a0624c42a2893520a627540d292e317064f2c33049d58a8a24d48298adf0306404c99192e30cc22e0a49ac5450ade065c0d68ade926318842b787390e7e1c9c3688bf517e624c418d8701281e418a498c6210b9b2e0c1c0c665054a46120e8c0070a0607441c085430a8a421c83a906103ba065c81e805d03a60814109944520490e060e880070e721c9ca248380877f084c74643818ade1cfc36885070a0a1ce48f691830d6e065c19c8c8304b6455404884c104a2397c01480d505b2072c118822518b50ce61188b5483a3001c0e8907506670c6c83041d18ade1cfc2a286d103a20efca078e8d0e721c9c2ba822b06660bcc2e643338e722e1c5ac82f90426512c51c41d18ade1cfc2a286d10e721c9c0e8833306720e04570831b236246a22e6c2f116de292c109944a8aeb526c1fac2f305be2eaa1dfd1ed23061adc5f98c8304560a645b68b9902b2226a1c0c183032e437a19cc5450ade1cfc36881d10e721c9c99182d92882065c0cc8fbc86674dac1198ae305ca2b3a0e8d1ed23061adc0cb8ae0800f15bc281833303a20ce40f581df000e43fc8154007866605d40e883390a8e15140cd82150e721c9c0ef81eb0a060e0400383f522d20efc1cd8b3d22390efe2818381167a3e549a590ce800f0e840034381967a4462003c1df03d6188428f8d6313aa276464785cd21ce001c2ba43398c4215bc19c8381077d198639c944b05e2291a1dfcbc90a060efc2a192e30b9741941cd83a120d251c483543bf8ade1ce439f872726d650c219cc621126224d45e481750a06147c39c85470a8a066ca07872717062fd42e585751f8a198494594b1071a0ce430b83bf1615198628f8621179224d449887390e4e2fd42e585751f8a45a471e4575a37e438433086650aa615d27e2c5cb0736438c7e191d10aa619849d38e709c7b140c28f8b3d0673172c3108931126a0ce47e290e523b2447c01985530cc2081c9a18e3c83a30ccc2b7850303a2406c2a290d6a1ff01740e98213034d406e0e883330ade140c39c87272036435e83a81dd207a2cf486b81a6a037085480d504fa3f23fd4a0e90fea037066c2a38175052e140c80d81dd2832089c59e90d1226250747cf501b8a8e05d428191bd25423f3459e901b224d0fd659e930483a30ccc2b783f5221607441c0c1a703e7141428185010e724c641408251003203440b9821305b107461fa856f034e41d428285030e72074481e8381209e07cca15c72b0d064c9e07a8f5e83e7526c17981f2a5c72e0c16f8ba6a4732f341728b9ea2170ccc1fa856f2216069a8b6c22b146d442e1fa90cd0e721c9c282850321ae41d4a4d825f0982413a86bc739279652aa1fac545033650aca07862921ae0fd410ac5050a061ce43a2821487eb1ce439385052936442c1fa900f04be13047d851698a0614041dd93270c324b8c1c643f58a0a140c59e947122d20fd48a1825f0982443a1fac20707ea49eca3b5169a472097c2609168a217492412f84c122d9435e39c87270a0a140c3a2910b21ae0856a55805d03a601c410a80cd05ae513414194cb812a0942a55c2d92896035403850d7a936097c26090d6a9372e1c1728b72a857151c0ba8297237a4a847e685032036449c02e81d3040a507280dc20728390cce0a083330c424c1c0c181992922406c0f581df202a4c8c815501b9ee6526c2a1901b07423dd280dc5430a062e0c16f8ba72856) (ReplayFast.packedGroup 6 0x14143a2830b06260e04449cfbf2899189e1f0897c8777001c0cb8627209e0b7428185010e8e1cfc8c5859103460eec43d918d1cbe4f3c0ac80af0c32374c02d82c511254636152829917310eee2c883bb20c1462e31385070a0227648bcc0bf015a3efc0578170a2d308cc565504f835a413c11989d900f21d1439f8acb054a0a646ce90df0da219f4057830b289a0c4a400d4dd0ab6200270fc7470e721d1486b8e1ea2ab0e6c43c511f9cde0d7c00b807f1cd64f9c16382188ff349ec0aa47a18f421fe43b250e7850a05c282ad0e70c4a4152873d0c90c5242b2313c0070e8e1d14313911f0b26163c4ec82b300f2439a88fc627179a415e0cf9056a0c70e6c7bc5057845619845af4e318fc21e0ca1c4627800e065c28285030a02415c31381a720c643247c0862521560f6430c821302b240ec71e85ad22161bdc8648549210a1c8401690c3074a38c2831c627034e141428185010c4218a47c190ad07b2186488581750a06421c0169063009d38f628283808c4f276403c829705ba140c3a387450e7e189c8648e3d210a150c36782b321cf02bc87346278e72188431486271f0642b40cc83e115ba24c408f8f550fc220e42748489094a127c57190ffa75a2b5a82bc007032e415c3108f81179a43fc0d35115823e3f1287fc50504562d7c87f910b8a862d5287fc6210a3e152487f9084a2130ef40208362a1ff05d4310822b16be185c0ad8e6f212600d46b185d1074a2ef439090c2a1cf046486bc05b01de01c282bd0c920ae069c86b908721ce185c80d50e78a86069c28285030a022d5430c50d79f060664281802d04562d7c30b815b1cde425401a804920c71dc43d2941520b746ac8505057a1923e0c0cc8ad0a0ab188485545cd977608ac15090d716bd0eee311853920aa14dc831859302ea147c0d18f7117760eec30b815b0b9a534c211905720b300d472b43bb8c4a416c281851f0a0218641dd83bd20b2539c82b45cd829615bc86b86970b9a1b12872c22b16c1435e0ac8b8aa0bf08ac5b6504fa0c2188482f4bcd84662b424bec5030a02435a2e6c87310fe1f0c3f1827f01fa0c720d2c2c700ca4f9a0cbd04f032e069429d85450a8e001c16e87390e7e2e0c2e686d117e60a943ac91af231619945e68bf517da1c9408f8f55179212243f083a112f917368278141033617325e6c7391799413e82781a50c4a065c29d85450a8e001c873814121fe0a942818501235e462c8cd866521ca3eec30c9443005a0eec88a91950b5a0e6c71850ff845643945ac50e78a76151439f86d11b3a08ac5b690e58a0a2d5474650df84662b32127c7470e8a094412782c5012a0462827c141033608ac33085030a02186403d808707b22d7a7dfc10f24e63b4602e821893b308ac1198ac8832f069429d85450a8e001c16e873f0c4227643688bf3032e2e0c1528ed1054a413c7df50d98d2e1b02768c1750c42147c768918d209f1ad409c4ed1805a2ee402785f70ef62fb43f8811f06764be422e8fc4832f14ec2a2873f0da22fcc16e8adf032e06645dc822916d601e42fb8bed1da2021c08f86b507963f125e6c6670cca2f5c5cf8bf493b306940a0819b0c42173628185010cc2186403d808707b22ee212dc725097e291a0d2c53b0a8a001c39f81a50b9a1b448d6825b17e60a945c1425b8a7617348d685450e7e1b449328505028221ec12d91790122455c128487b990608ac1508b59077e2dc22e6c53b0282402c0cd9109006605d42a292810a0e140c28f85010e721d14330861900f617343928e5708224c9a0e8c1d110f506964ec81a50a8a14ec39f86d1179a2fca0d2c9d90a0215140a0819b0a06069482783cb21af4adc84fd3bb0c31413e5f98759052e001c16e85070a06140439c87450cc2186403d85cd0e4a122407c8a4702360c743f088390f0613a40728bed018a12c45f349dfa6ea277c7aa4fc58ebe500c7aa4b9f89721c924ecc00713b21cfc29d85450da218a428285030a024e2c7468fc5173e2d5430c83d9203708ac5af4b558e722d527e2c73904562db45aac15904260e0439280f906122d540384d9d84662b82678c0351ac52f368d881390d6e497a5cfd19d0d6e49225aac01f00b633c21c0c2130e721d1439f830b062603341c091468dc31b8427f49d98282066c0ba86290a8e140c28086610c3208ac5af83d9209d173618585cd0625198628385030e8a24d403c8b3d00ba01c42e6d29b28990e3e28285030e8e1ce41858313019a374c03581d30703532c16d4333a8aa103a0d2c5450a7605fe39f86ce800f140c00381a506660e040f581df071e414c815805d03a6084c1188e8d03d6077c815850300ba074c109901502fe4c1a1c7c1df03d6140c29d912500ba074c1098e8d02810e0600381a506661ce41c0838f0b9a0c6c82f85370e4e4ccc83145cd8e7241cc29b872717ea198456f85910b9a2fca330d0530e7e0aa43698bf2871f0ccc2818739071e198429b85390e4e2764115831b16de415430b8bcd073646ac82c49d98a6e1c0418d90628cc30e3c199831b20bd0e3e19987390e7e41cc82985370e4e0e3c585859104562fdc5b782a117360efe0ac9158871f27642c98b5487031ce439f85450a761c9c368838117ea2fcc1c785450b990e062a2873f0a761b4439c83810cc22c2c1158b870aea2dbc1788a4b077e)) (q (ReplayFast.packedGroup 6 0x19f42448bd717e61174a3e88968753001c04b8177031208cc5f6822916d6185c5e8875f023e2fd428383a9148e0be4254831d0fc220e4401c4e90fe70f345e443a984522dac30b8bd100f21d7c08f8bf50e8a01ac0649491172e0f3425284e9106a20f43e387e328d63d545ef936b24ea513204bc00715be025c1d493af0fe612e47af47f38e721c943418f5e8753001c56f8b0b012e276430b8ad500f2141428187470e721d1457183a9143e4f843f9830f126246ac9d98adb01b2121c2429455095e4a3499b47f395be442c08d89d90c2e2b5403c875d0a0a140c3a387390e8a24c48d585d127664f148f28adb159e12bc06c848702325154058933687532b8c4ec861715aa01e428385010e8e1d1403580c9126217441e787f3100603bc1d4480393b201e403580c921be460c14c91688fe70c6c8ce83e11799025e4ec861715aa1d7456e811f012e200c50f90ff0fe620cc95f916905e2039a401c9d900f2141c28087470e8a01ac064880301de0c1408c911fa0b24f9a401c9d90a0e14043a387390e8a1cac07883a9823241647df409793b2185c56a8add07a2047c0988ae3012e287c9f08b56812f276430b8ad507a2047c03c875d0a0e141428187470e721d142fe806b126246ac2e884a509d220cc41b880310c60eac1d4862b06620df42b78adb0a92033c2438119090a025c2149275266d039e07380fb01d1442e2568ad2a1ff1ce424484a321fd2c2e14b8adf13b21d7430b8ad516160b746918313143e046c18e87e110721e0c3f98add22161c849a2510ba2f22cda3f9c3d109d21fcc251868315ad348e03c85070a021d1c3a280ef1a463efc08c4b0ba2162b7c3ae89d9052e141c39c911f143e046c178831d0fc21e0c498914716161cac8bcc48901d1451e25680e8a23f01e43a3874500d649cc0758118a21745a456f47f387a213a43f98489166e2b8a064c7470e8a02cca26811927ce03240b28028a0b70d242294d238e721d1439f90e7228d2d5e25493e90fe51dfe3a8877e95e74df49668218871f0a8458841978f8651aa003c38f032e001c88581751d1a447c2c9905b173e1404884853b0a7214dc28f82132516348c5ab80351cae4c6457984232541416e2c9853b0a72140c2809249213e05d4281851f0a02185c0ad821306c64a2c6918b57006a358c1d0839320b5447e0d685451d1a141428185010e8e2d5430c90d71ba602b40578172a2170e3c0cb85070a0245e411750dd96724fe45a75059807a05c27ddd0591f76060c7c350598332060486e4339845a0ce2718c2251875348e691908696af40bc0ef9094967f4b6414a438f832e001c5ab8b3f0b260e3c5cf4d2383be40b25cfc23126950e3e0038197071e2d5c95b8b3f033e16442c98175052e2e7a2e9c5d30baa34025cfc3cb034a01e429b82dd0a021d1c1188d2f0eb241646949345223e33f407c8af30bae2a54698811b173e12c418e8d111c62348a82ccd2f222a116c9468d1a967f38f44be82310796189c14b8b3e95e714dc28f92f71f06433485f909508464162117c23115e5088e1178b25044630ba117c227045e2baa71ec231270d2d5e1c78197000e2d5c0d385030a02500c118897d07b21864109931907b2140c8d581a70a0218640ac86270a0a442c2a493ad1c7a172c341867d1ab6358422e8d44a80708c49a581a702b2185c4be850507ce4d145aa93ad8e4238f29a5c225185d4be606c82da96af0e3c0cb85030a024d2c5ab861912fa510c1ec92f896af4d2c14b8197000e01e4a018627010e0f2c59fc2dd045a1ce45a78b331eaa1d7c08f87e1107213a4244849f094a2cfc9d68b56a81f34c42eb8cfca807065c116934b1649172e2e590a1210e0e6486253f9879a2cca97ccb252516066497c90c895e708b41128af2a79701040b753a79ed6060c7c05387845a2c929a5c231032d4d0e96a804ea1cf00f487353339efa060480f5319a17e077c81b530788624c52982d0bd0c4242fa97cc1df20754a860ef903e9da301f4768528b9f06077c7b65249a79646c685681df2065413e18e8a7f0d890e3e00385030a02151c29d838f06ea0de41de904e973f1ce45cf41a58212069410c438f871e001c28185012362413e30c904f27150e3e94580070a8a050428285030a021ce4924861900f60aac127944321ae0e3c16d872501f20c22945c5030a02394484f5281844a31523c0c7c10f0149ee36e93f8a4cb466c30c52498c2e0f9a920d2410c42490a88fc617223d46c61ed897ca09f066c3304e5180f215ee30b83bb87ce021a0cbc007032e0eec827857a9c3f1cfc36a457b9c3e15ec0d64e1f95be39445f982a91ee2060480991571c3d394639f8e510a6e1b4a728c73f1ca23b523a6c74d0cca1b028d7c5e30231466e03d83d9010d413e1dd904f0af6466a8d6c4890e49466e00381970776413c28185010e8e069c1588bf30556465430c8173007a435c6e9519585562e5c0d3814b052e1ce40ad8213232a046c08f8a4717da4ebc71e51958d2e1d645c182dd0a0e0c743ef87c704f6522411b8ba705b603540688028a09f0eec0039195209e163c5dc519595be08a45b58079052e0b743a3874517e60acc3ac80af023203040778a470612046c06c831d17ce1f843c18bc909360392827c3bb15be08a45b580070e7e0abc827918b8cfa1b3a827c0790a0e) (q (ReplayFast.packedGroup 6 0x3ef60c6818320393ebe0cc81810316408a585c73f161512de25b93b49f2702ec14a4e6f85fa2d5a4eaced127cd224e9b284e887e300d4a5683f100911e863d090fe8fe71a649f6946a8c4f3e041308fae8b232fd452383a989520be44ef43818e7e0efa10bc75513a900461e8901b0c2e2eba003c2170702001c3138e3d1771001e10b80070a6a14f439f85911cde164411682170702001c0088e5100f21fcc59985fb07962d3c29e85090a0e1d1c39c8745071e0ea4518438f8ebe047c3a3874505ea129c2748833107a4afc3f180e51eaa0304949838e8fe714fc29a83788b23001c29a853d0e7e1b3c1c080110c2e2f445f6821715be01e4003853d0a12141c3a387390e8a2fcc15487f3079617ec5e48591148e0ea61d4806b21d21ca22c8c75f023e129c274883d0fc616447aa47f38a8214d43f98f93033206347bd438180220e0449a80790a12141c28187451da22cf444980709cdf1b3c19c43819cde004403c8617000e14fc29a837527020e049be40c980d603227c9d0ab03163fca737c2171c7a2f3213ccc6519a6093e1779114842f09e400880070a8214d40d3815b042e14fc2838501049d2d562538b5497131d7c5aad3a91ea909e6008800716aa09e42fd4b558a8214d40d382170af527663ad84ea90071d6c27146618e9e49ea127c24f1fc24c7a1c0cfe1049f14fc29a85090a0e14043a38fbd263d07ce0a582970bfa133c08f911509d60b7441a883103e61f1c43b824f16e20b7c5c4424f8d2e210c13d86c104be0ae45b9422196e20bc451d418f85e24452008c011012f200c11789d904522daa008c501000e14f428186190a8214d40d681a70e8e1ce415581730bf6005c01e80711ba6435c0788728800f1424003801103b607a404b81750262063c2c981a7029619847c9802b009e112c3c781e90262069c0a581db1f26084c8a081e7224e056403c85050702142428385050e8e1d14127910f0442450ca4180f31d4d19860c785030a0249920c7c509000e025c0088b550cc207a40ed818f0c2e05d428f814b033e056c1098f931cde450401591371fdb013c3bd885104623a3a0c7c617026206b40d185370296056c10991431f2639bc88b818f006a44da7f5c02f06793f6601a8c7da6623a3a5aacb9f002125f663a93b318f91ec616681188703076c0f481e7042605641c0912689ff1d6c14984ea8023142404b8175000e04c409085030a3e14042fe84ff0b26189c0d381ad16aa2fb448b82b123362fcc4be861917a21d5c8ca820500f2084c7e68235010e3e543d883cb10a600425aac509012e001c09884ff0b26069c28f8175122e141c28285030a021ce48cd861900f2056c1098fd91fc24c7c2a18b5529561c9c2ba8fcd0c423f2a7f0c5090a0e1d1c3a2928d00b64fcc7534fd98a0e140439f833f0a924c1c98f4fbda51a016ca1a4fb7a00218848014fb5813204627ced2cf0fb925f616e81f325c516461788b8289ff2ee4284897d079613fc284809702ea001c09885030a3e06b40d185390b2217341158b5f0c2e245c7da8fbd042a0e6c8d58fb6922f00ac997488185e2277a3d4c22b16d1197e1cd888089ff001c04b9057045604c40d38175213e2d7c28194710a0244240a5851f0c2e084c27f86210cbe3e747f588710f4a1e34828802f1fb20d0c1f384352689197e01590510f1a1e543d28779009200d489a8871242d13fe28194710242147c48b910b1f263f848058fed0b5e154443887a70f4a1ea4943878d09fe41440178fdb0a8615e409b865f201d442e01590510f1a1e543d28779009200d489b88712431427e2818501213e04c40d381750a06147c30b815b042639bc88592471fea487c406c02b2982499a008c5ad0022176a39ac02f02751a4e43b86bc8d233c143c640118f4a135443881bb0372004402986dd076a203439a86910d2620fa7c9cf9f04263e4a88fc5ad10a6177210ac02f04292c66015802f1f2d216e58c879090a7214c42d87a50f2e4a3c828510b8c423fcc89d802b20a21e343d28871235648aa87fc55b29d1348e3938bf49673046c17c92fa96171a04367489790561f72401c22f13b22b7a10ad48f1e49025e04b822d042a200c95383e11649213606292892851200e1188096842b025c1168007012e08bc10a82310c2e079c59c8b4f1462047c3af8b33094e0f349f54215812e08bc03c800703b607a40f385070e8e1d1403580c9042a03bc94d8118842b01e410285070a0a140c39c8745224e4c8c59e90ed289a03340bb82d7012a4524018803f238a3f342ad802b1099025e0038097031606240988503042a200c1148b6b0c2e2f248d58fbd28be3edc29c839b1f690ea603c85070a021d1c3a2806b01de0c1408c80c9223d085604b83a9100608a45b582151a460c4c13cd34509724c9a10ac739042a50ac39342159006025c1148b6b00f2001c0bb81890e8e1ce43a28bf5042a291c08d82f925f61f7c3f087c70f065244256937101ca2e9c08080c105ae046411b828304f22e5a10ac803012e08a45b5861700f2001c0c581310a0e140c3a3874500d652448d590e9112e08549b54897a8ce3f0c1ce8fc8900708cc04b43a9800e025c0c68189075208cc5f68229023e1d7c5b5861717a2225c16e8d23063a291c3f0883910061ce424484a30e4a1a0c5eb48978e721c9c395865b0d06) (ReplayFast.packedGroup 6 0x1b0416e865b0df61cc45fc8be28703047c4ec883510ee20c43ad84cf04b6183430880070bfa1cfc1c08b9917221a5442185f5127e0a9443d493f8e72445436082dd0cb61bec3938b9a92432d543ad84cf1242348c28e83d1077e2494488811f05421a644ec91150bea20d441882dd10ee210c360865b0df61c9c49f4ed580f2183430b800707761cfc30a861116aa39ac03c8c189cd7392428e444d88a2113405c83629c930cbc195844c8caf04bc19786570a39367639f859b0da9348e49c893b0a39248648f89210a39317e495892f0a3930f603c86150c2e1d1c39f928d28364d141b18017179b03c40384adf8e7e02c4367864b08a1292e1508c5c84b7183412d85f712632f345dc425b8c1a2d5403c86110c2e001c39c8931126e2f445dc8adf17da4c8426a875f010e0f2c0a28c190bea2f245ef8a4b17e631445cb829f187a2f5c33c8b83243e1ef412d8bf4987b0a7c24f845726ea277c41a82dd0f8e1cc4a35864d030236145c14a4b823e1d7c39c85fd08b61a54154911509d60b7441a883110ee210ca2b865b0df6348a498c23312611cc634c80a90e721cfc40f87c70e6124c65e68c3d00f2021c49883cb000e1cfc56e8a4b0eba317c33c86d3052e45a43de80a3143d317e3068079179a001c5258c1915b2047c3ae8145010e24c430885f5079618542fe859f1b3a116c4ec8fb7260a20dc48b88630ae2173c3154c3d8466183403c80871262001c30885f528e20f2c39c85fd15ba292c56b875d023e133c24f84e9106a20c440f87c710ee306456c8c3d08ae2b8462890df01521a64222884307d20fac56d8c5f090e0a5c9844c5f93be0b7413e823705724dbc5674c51815e0abc05f4c3d8eba30f4624c2a5159530f634a845d023e1ce44ef94571d2a0b7432d872715c530663a3873f262a4a34201805b1d5d2fe62fa8726976b2ef49d98bb496ab04b409589348e6311149e383e9046e1962363c3f926291b0e36387310d85292e46888d32641222e00385f48273392476a4007800e04e41e58b55111604e41e5800716aa30622ebc22916c904e609c80070c1a140c2eb862d0b1a14ec318944315ea2fe22ebc139000e183461e82250b16175c525863d07ca30b261ec139000e162c60c8a4b0c7a0f945db4c19800e04e43068bf9a8fe2d868858adc81db1cfc1af8363262a0064735842b01da029257bc2ab02e52bd689e91b09117001c09c85d78c1a51fc8bc4139800e182c3068bf916c208b45b08139000e18343a3875f023e089457a858d1496427c6418c3d05de175c62f888b09d220f43f18f55052e0a648ab8c189117122424f8b370d0631222ebcc8305de047c3af85090a0e175c25292e709d23144419883d10d61f8c3889497233a0a5c14c8e8d1832057c057888b28692bd6003860d16c2089409c873f15ea45242c48ae5228e462c57b514785de047c3af873f0bae12942748833107a21ac3f18711228e525a5b0c139000e183439f919302ea08a45b6858916c22d6490f918b16dd487e08f875f094a4ea48d6c2a3292d464e09c80070b16464c2c68bbb213f1cfc84f5193800e162c568509f85621b442a281aca0b71d4494550238e7e52ba5fccbf9044a162c90f4bf989be162c855413997f204e4003860d044a4a4a5fcc139000e162c5ba4139800e183409c81750b1644dc5fc437b86f612da5fcc0070c1a04e42c58ff296ab1634525863c82732d54112813894971634306854107eb18bc6a581f3855606b209cc0070c16162c26f90ab000e162c5aa87390e7e0fd42f5813908ba116c5d88bb30d062fe498a4139854a047c2f587570c161ce488a84eb05ba0bc44188727100e14dc2a28a4b034e04e40f981ac9497287c8c9928887eb001c305858b16aa183428187390bfa1cfc15283f51eaa44545d787e108b6203c5d983b70162416a1fac2dd05e60fd41788a4b2886512a399c6650eae1cca615c7570cce127c84f4b55800e182c3068b550b160a9490f8c2b0bd6408a09cc2ab0271408e3ab8739023e0bbc7aa824f0fc2117441c8c2709d21a0c8d64c2b8e7e18342c58c33054a4654332845d08b6540c6138c2927e230aa5afc07706cd2d56003860d159216348118b5e8f7b047c1788b5484d708e434b826b25361ef4080928ea53709ac3de87bf0f9a21d415f872f0d7d4a4e2c58bfca51f1f0c748528b894a138a2c5c58b2047408c1f1853f06f14a2656a8ad300e62b6a93ac6c10d2e2e2a924c49f09462902399c4e3106a20cc43b886b0d821ccc99244e5a6ca1392923c22913be2b7257bd247044a08b457b524796de08a45714d659aca199c6495139a1fa081c89c4d099a020f346844809a4e220240394b7996f201cc5bf522b985a487e61283cd184544f60f4913ca26b44d498c52178db60314944870aa33b467462486698cd2320a89ed13d03b642b28cec6650cc630028cac2f7222945e6112822d15e145261168aec9a97021c03b8d4aa28f0a5c32d86d0a2871f1c13e513b845a089457a5137845a0894575513583b607a489f510f85e6277a5b6cae104522db2885c22916d144267f98ad09f2306340bb8f90a1d344240d350ab976e2ebc1e68baca13f51742714ff384522d7a3f9c6db0fe53f867f982291fc22d827f9cff315a5415e5ac82291595408e1f1858b0c793fce56e83cd15a93f865b183cd16d1)))) (q (q (ReplayFast.packedGroup 6 0x24865ad8b8f171a2e4c1e680728f531ea44968de08f530b7430486070e7224841a587a905e222923d4c7470e721d1439f935b234a04b409787a8925b0bc416f8a3c925308a4567492184920b5498582d6922316642fc863c90f703540e9485f821e021a415c5990c791f4e488890f26b51ea642f82948df7181c39c80cd28960b5c09681d304921bea1fcc3f908a11bee011935a848b1b540a480ad0aba0912008c08b002217dc80d40118116186c04b80070e7e00441588c510daa02fc2ae92770b9b02b4122c1730345004612280a30021111643e883904b7047c27540118116096c04587a922da0474008905f088a1bec4ec88350eb617348ab82a512411bee122808b0f52186c39f845b0df6406c98a934d2336186421584310b622cda008c08b00220f448cd87d28b9b022c30d8097055620ac8b6818f0f511116045825b01161ea42e684a90cca21ea122c4450116186c1228096888b022c3d4844504b5248643b808b10561a5c30d80970e8e1ce43a286c50ade06ac2b58173100b02b405f44458116111482f845d0eb6199c402892110fa24b4045905f1252455a490c8391242200a496c82b054a4362494c61b012e0a5c15586c10d2e20aa122c245203507463aa86650ba2074435f49258a2a1862490c49f21c921ee17e8e8321c9218606182e901c5217e08382da908b19ec392482b84562d6a402c3cb07a20f4c043807b177d1f4e1158b62851f04ac097828e8f7316eca21479fa6ae1b0a3ccc82b11091bee1158b668dc351cc08c45cd84562dba2bdcf5d05da030c3e945718aba1672223c02b0a9a499a222c22b16c9096e1158b58842f16c42fa41978c26345a045c0070c1a096c0458933126e4c8410b81970c1a111c3068bf300f224cc49b93210e7e0efc3638b97010e2f7c1e5827e842f096c2228571048a085a222c60d0116096c03c8007126624dc990873f17e611145ef83bf172e021c1e5827f088f2fb42238bb884ff047c13f444580f2001c306808b126624dc99086171832021c61e83e6832f1cfc0cb427f8ebe0a8422d84eb074e20d2045c25b0c221854003873f011609fc2bd879916aa065c222457b811615c69939344888b1474187c02300e109fe045800716aa111c13f9345088a1e6425c860d0c2217d430b8919061e4c82222cc3d17662eec22c8bb084ff001c045844716aa09fc30686110bea185c48c84ed26421e64187cbad177a174451f82f9095a15c425790db23ca0364187427f8116111c13f8bba87571884904427f8c1a1854003825b0116111c2ce8b5500f21d1c3a2891904fe0ae4035815b24e64b0213fc00704b6022c3aa860d0c2a111c2ce86170e7e2ebc5d88a3f175a0efc61e84ab079e0ae45c58bb30296173434b80a904fe1f243e18821100a21cc2228a4b0d82107431083aa8ae32ebc51f8bb51759111e1f092b6874f21dc398865b28ad0d2e48689090a39085e03c8216831f0a640c742178c1a15ea0cbc2b10cf21b4a045c25b01162edc122808b176e096c03c875d0c2e2f3c26a80070c2a184462f860d0e7217f439f8bef077e30640439471172a2f741e58697054202a42fa819708b22f5410b856f06962fc4976862b10c2217c3e38877108609f435f86db046e196c5f283fd0cb10d2e39c867b0e4e2cdc16e80f9091212cc5228be50236031464d831c842f183430885f50e7e0efc5ca861518be085c15cd277034d085e5e38bdd0c2e2f3c497860d0c2a1ce40a5815b28d64c7c3e487c3066220143ed821725da19ec3938b3705ba03e418e811b1489085e1d383ab06fa12245f283fd08fd065e045825b00f2021c5e3860d000e18442fa8bef0e7e0efc5ca82a10d2e0f2c497892b02ea17f41a581971f7202fc8d489170c4241747df819d234d065e2fe808b17de2edc12d8079010e0f2c39f83bf172a1a5c1508bc70696001c30a861118be30645ee860d0bea18fc3ae8617179e13540ba873924ee065c5ea84470ade085c976867b05721c9c59b811b01f22912223cfb7122e4c121a5c5710b9e085a0cbcb8101521a5c26a8929125a065c333856f033e515c10b8ed127ce21f443985d10b92173c15a88211086111422383eb06961b820cbcb8124ee199c0d394570296065c43942b98e7217f439887df108a0c7416e872717e24bb437d82f90db61bf45228be5096a498a045c25b0c1a185c0458079010e0f9c122c2b11b39022e3ad825b0c22185400387390e7e3b5403c8b55271e022c3cf811f0f722f841df8087173251c45e5887b09d2091415c487b894e12942468a4917ee12dc5f442b98d32133c39c85fd106a20c441e87c710861f8ca3593c71eaa052c11b82b905ba3b445d482d7103f033403847b9823e2d5403c875b0c1a184439c873f08b611745e983bf1722021c15094710bea2f0c3dc84e9094e12942468a4317c612dc5ed47b9823e146441e87e31eaa1ee4a418b7d292e2f8a3dcc2dd0e721c9c5f182f316f91e7e691851d08b624921c0c3cb010d022e39f85fd0e72001c30b86150c22183412d89210702047c4ec883510621d6c267825b02ea18343088205000e17f443d8be10d32210c04582458532320a045c699103e02a422384450f8e18fc39c91150e6251ac9e382dd0c9a43fc04582b90f3e2ea43dc82d7048a03341788a4890f721dc26787390bfa1a5c1508843222a) (q (ReplayFast.packedGroup 6 0x172a07fca110e8e1d142fe87df1016100418e8abf01fe01ac1da927306fa04640678d8e84431d7c5558079010e001c00880f1046239441e586110bea2d5439f83bf24ee09e41108cd51906358499082991832093c3de8d8d158a115c0518d8084f31d7c03c808707962d5439f83bf046209e422e845b147a353c6bb8cab054a1ef40518ab884f3047c3af83cb04621ce427589d9106a0a5c43b8279049e44548ca869705ba32f4360865b0e4d2b26a0d8d2f08b6346a555c011046203c494085d7002208c411280f118b61cfc60b8aab1812466c62082a112ba256c564808700ee01d45af845d286a311a5afc2a1049e0f3461d4ac985de3d543f08839023e1d7c1e5824f09d230ec22e845b091a311c62693f1189d2aae00880f1173d2a7e08e8e6e947b1cfc60c8e49264127660d18213226924b62ae8567035503c6a3f80f08e6330446148a510e621f7c20047a988ba30aa078c5d7000e28f43d492770c6218bc30686090e8e1ce43a281a7125a05cc04280ad023203bc078872a8f53001c30687a90c0e00443a387390e8a1cfc93b8d4b2566276454f860d0c1648aa51ec007147a0dec3188a38947b001c30682ab0c1249dc5558631147a069a555c6070c16183400385f900220aac3d48a9f2456276254fc225002128f6496817300d602b451e4a4583d2449a51ec7470e8a021408c8a3b81d601c251cc087146f043c05f49d9a8862762415c3e31055139ea1284e693b349dc57a492f865e0ca421d492d834e51440b949298cae10ea490c6070bf1244601380931d012436783906b03ba40ca25ec4bd29091ea62cc87a8920f4e5414a48a59c9227fa423c5d524111e0606186671aa21e0406f46619a66337c66486611a391f4e3e981eb03ba445a3e9d11103be460a370c1df2055134625380e0848b12cc06d422184622862045c231045a23ea008c011048a022c2cb90228117091430486070022022c00382212212182430583e30b2a0ddc0438adf16bd0fee39f9144848b0044045873f012e0ac462880bf048a1b4a0f9c55d0b4100461fd81f300222fcc1a58bba87f707cc008808b0bfa0fec2769345254e12bca3f83cb16d6025c5fa8be717921d6426886db0bae0f6c5cb8bd10d2e211c03943fb83e6001c1fd86e10fa622542eb89070c62021c03b8075114a24ac4979434914b225445249078b222edc452cbb30c16246448a8b8b26b642ac13f48958c12182c39f86c701623924229935b1103006c1b147d38dc20fec04580070b3216443d4c3e313b11bee09581a68dc30fec0f9808b06964422361c36706e10fee0f980110116001c5f6809707f62ee22c8c2ab06f50fee49b89330e7e175c2c8845b17be02c49a6931508a60fec1aa927702e651cc0d3836d010d16462eb8b97054216445ef85d7172e0a848cd811f0eae1ce45c186c30ade157462e861910fa21fc2d888390fc64dd47aa949709120b743958bf48d87466c15c814b26fa51ac1bb87c9079650022c8c9330e721cfc36380b1269a4c54a198e6b01463ce421585b10e4a16422ebc0af15550d2e1f1808700ea028c03841f383e651fc1a5440182360bc418e434b869607ca1bdd27703590d2e00885f7177107ce045892d03e62db41a58bba83e724b404585d703e611745b08bb706970f8c2cc828f86f24e1431e424b825604a40d142218442147477e89048443241c11488d283e724b42eb86090c16181c04580070e7208845b4892b125e2f3c62f8b8116c2199c3ac82a503e629141258b950d2e1b0443e880f051e2f1c51e8073281a0dec5f2428f92222eda0f9c2a50eb2199c08d82f1063a1f7c3e0887704de1b0436181310d2e15bc0f98b94844324b42eb86090c0e022c0038221051e24245ac890d0696047c1148acb04962dc434b840105423a545c3440196e2001c30386090696022c5ac87570c162ddc51e849f09c609fc4188b7d100e10045bc424b8e8e1d1439f80af05560a4472f824b112a1b82147c2a5051e24b42eb866704421d5c305808b000e047c5b186fb0f5228f42758835106221dc40386c1153e1a5c3e98b91080224823d4c607000e24445de46fb925a182c003873f015e0aac1489277035a50ec31885992156467a147c92d0bae199c11087570c12182c0458007028a0a94147816d023e3f84275883510ee49d436086c307c61a5c7de8acc851f0a94045860b000e047c7f08fc505ba0b7c37d892916b908863ab892d0bae1824303808b000e1cfc51b828f069628e42519355106a21dc110829705422dc49e7824b0149088651c87570c0e1ce41d489df170e0b743d482e304422dcc34b86c10cb61ca4a2194f109850a3e15286670eae0a3c4408a3b0d2e1b0443e883924924dd2147c6670c12181c39f80af05564564148828f1cbe2204452851d0f5219348208309230928de045905701160a945648881045228da440c4a311012b2650f8ac909460bc492345d78116001c2eb8bb107c616641a383789493062c7c6492d8022001c5f98bed17ae29245238bf317ae117439c8b83054a2d8c5fa8bc9042e24b25b1c4a1221d292622e84a31706220615288809487143428986188f33135493886df0f31175e2eb8ad692230f8c4884a3d8c16022c00383cb1fc242ac2cc89d9a4ee352a49fd38506f124b65eb849f13be0b749718727019a50f2200c4011c81) (ReplayFast.packedGroup 6 0x24b449285f700de076448b87f3071d24b6492892d017e186428b9272922f05d404392431fde043c03b80bf10fa0684853852d122d1fce036919b124a290c2fb806f0bae1d1c3a280850fe60d242b2937d06da18641b381ab034e19842dd8019052e07ec08c8251253e3a9c06080db157e2ab4398c75906971cc457a834a955b17f43ab811f15592afe39c84b30e551fce036919b101624942fb806f0bae1d1c39c87450bfa296c1ba8661017e046443e927d1d4e0a5c0608043085e10d40a5856b033611fc39286190b76080c16e87590fe5296e49287470e721d1475186190a2e49cc05f808d033e304a330c0ab015a29ea0c7c0e90e7e063ca0d8279074e0eea0c7c0e90e7e296c330807b010e0f6c0c786fd8dfa164455f8ac88dfb0ae4564822b0df92b064e289bf08b626e20c7c66100f6021c1ed80c900de03a42eb818e871f0e3c51e418f9c5221fc17882b9222a063c528c2a519911986064806f01d21d1c3a28661015a01dc05f8119052e03045284ab999562bd455c4a519c5221fc57a87590eba34ba43fca9504562942330c0e916ce0324036880b124a290c03785d70e8e1ce43a285fd04420ce453d81ab03e207ec09f8297068a1a34046808f0142024c16a80850d12121c953872709862b0443f8e290cc234ba560d22923ee48ec749923e90ff21fc22c8d110456309a53bccfd0456308a43fcd1b045630a243ec339025250d4a858873a63e15941ba46fd88b630a2074c5d701921ce439f860b0c12181ca3f882b168e0a5c53b83cb010e18f4084807700ea01bc8d58b6b0ade163407489bf137a2764a3994350a3a024c32c84870d0e130c39582dd06061bf45bb8d2a8dfb2d7c6628c7f1526343c66d811b0f0103a608f875f0dfa13844398a9719060bc42008c7101d121ce22d8ac08dfb1ce456086fd152e320c1788b5e8dfb1d7c08f84cf0e7217f434a86c510fa21cc43f883910861f8c9ba831d09120b7437e872b1a112b0667b83cd1a0529de415947f019229dc6958b6b00da01bc5a3829728fe1d1c3a28759158226fc5b78b6d16ef26fc68c8459137a50d46874ac180de2d1c14b947f0e8e1d144df8b6f15822db603b811901822a4c57a8c7e9583175ca3f89bf0c0e1d1c3a282211582021c0468b6c958301b439c8109010a30b489c812d03ea075c4ec82d694ef20ac5b5806f168e0a5ca3f85d70e8e1d143af8a77190627145b789c3158201dc08c80c115ea2a5a560c60b0c0e46ac036806f105618243a3874527ae0234042944f02121d7c08f87390e7e2764a3994350a3a024c243865909861a1c39582dd1eaa1f8441c84e91582344a5b7c10f015602b40438b6d8c6229ea53bc75f052e29dc22d8cf718f61ef45474b478bae02fc08780ad010e088431881aa94ef1d6408f84eb106a21dc39c82971f8a2d1c16e934f0cb6515c360869718c60bc453b49d9812227625b5c06f0c12182c39f93152836024c07880a5010e2254318813f21d10916181824496d3159c0d3438f852e0e3c6414b6389122cda562cc31045634ba55fc22b186129ee19c812927ad296e2b2827906bd0eee2b2827901e20eea2b8c5350ae10e3e178838e947b296c1158ac48e632d8c55f427f8eb2047c27588350f8e09fc3988cab28d63192398c22b17f909fe88a87590b6228f417885f10a3a19ec13f822b0e6109fe53d827f15712d9e3a387390e8a3a8c2b88b658a0618623f9d11506962bd43f94b638456295a1fac7470e721d1439f92b307e92d861e689b096bf2a5c695875f13be516c24484a7090a355a4ecc9d928e52d1e08f911509d620f43f18b47292e0ea45304b47990a2c461788a98956f12b424e8d5294f30e6c2958d628fe72adc55d8a791586134c3f94af582360bc42008c7101bd2b1e08d82f119361002556c4eb284a44545568ac7075229341db8a64958f30341db8c9c955b0bc452e82f3076e2ab24ecc51904a10e3e88a838f13b1293e17882df149d2aae5558a6d05c631ba555c2f105be2a12492c50f124928f651e822b14bb0bc41798a5c947b0bc41798ac686731d1c39c8745067108863a387390e8a08824ecd1151b31202e2dc838c8b2336641c7c22b18ad0d2e65a822b180d0ce60d681a70556088215ccc2d045634a2147c8b505e225a2111c05b26d103fe04c82c5049903c601d836281930044118822d01e2001c07f860d00f22d5419c808b010e4c841e582230bee30645a78b47166609fc1c78b11019228c2111c60d1c7a004207fc011044a08b407887470e721d1439f8223012e45e4305860715de510c2c8880b01fe0d2c14792b305722bd207fc0f101fd202e00880970f870f8c89b4591800e051225dc05b1799088e2fb80f1002251fc111437b894e2cb215cc3cd229109e603d83bd010d03fe89b801081e30044118800701e203fc2fb85710b220dec14b82790c2230f415c85f524ee052c1098cc7190234bc3ac91351a3651ac22c87c3268a34443ed84bb08022a521d3c73f283603b6076934484f303fc07885f7173e0042076c56501d908862b5817281ff03c400880070e7e08c455586170c220efc03c8b55010e17d4a388e51044228446cc8d7119a64c8460c8d8b0d2e0a843ac80871ab60f2c39c873f24ee32d417780ff0f8e21dc1d3946b278e11640a582371afe0ae42b7836f0d7e196c13086590856))) (q (ReplayFast.packedGroup 6 0x18ea68ec67f0d9d346e2c786e29a330f749dd4d178cee1b3a202c0511c0205f47a3404f8d3e114a026c405090d0006027800100990ce61af83391a2715a43a54d079d461672682c365043e185c19c4c6b813e0c649bd80cb02312e86325840696f731ac5bd82df174131ae17782e118d5220628888809a071f1448acb7505e62ef23e2c2ef05ee321213ec915123200a207dc0fd01f61f12080c7df0fb61f1c3e6810104f933c639c8636967f02ec75292af19562cfa677c5890afa1b8a66ac0af052931f62c0858d0dc5219e0c8800a901f14d428585b325e2167a1dac0350c4214840cc8c7c82070df4300874f0ba2126436d862b10ce1f64407846f02060ed2518ca21045628c2631c53f0be52bc66318af099a734b417c8a929993025496e4c038a66300a5d4c5c517510fe635183f88ae318b42b843b78c0a0eda662c02d25392d0e2198b42896f1b9c25b46c78d461b1a655c56d279516e62dc9470993b02d47b24c3b860a50fa439cb8f10e52f8e61d8be31a56115c68e4b27964e0aa414f8cc897cb18b45f24c6f846608ac5764c4f9e36355a5f1cc3b08ba2f8a61dcd0f1a26116c68549e387a60f3c4f14c2f964a2c8c1e98b1a97bf2f7c1198229185d2cae1148c3a88f3126c2538d7880cf019c23c80da847714cc017823a8f47437459583d30f4531366278c4d032605ec8834c658ace05b2631c22904663152593cb2705422c3a149c75b052613a262fc5271be9316e1b6909496572cc41e88b2a877b15941de8618972b2e5467e438380ae0e0a627cf8f1efe05f48034c4da186061c8104c47840e2fca61ecfaf1f224e9a61ad0a310e240fa1f7cf3f07dd30ae5fa90c09853105485c4c278a5e432a3d5c7ab10e130660c58134982700b477d4c11806600d480c47ab90ba1eaa23bc02b008e11dc09e4c038a5614948644bfd8a4e14b4299920e97f301e49ca4bf78ace05ba5fac02d25fd2fce0c3941c97db19043218fa8979b05ec5e64be98c8219ca5f3cbe71f963dcc0be8f8897cf2f9c839818720292f9e0bd819321d52bbe1128aee89cb04742724be58aba14d42d04af1969e08ac57848d791ae2576119822912b9235e47d822b11ad2f8e22c8d1881e3217c60580871ba603c25efcaeb04562c925cdcb9b19f52f6e5938b2308b62c7a5ebc3cd1a0d2f4625c84ee979f14ac6784bcd80661eba5e5c5210a56481a5e4c52d0a4242f25e1c52d0f5d2efe20a84231ff92ee643c802d26852ed65da92092426105c9004bb5976a10542119256976b497c20e924c955b04bc5564baf806a00cc87d4ba98a564baa5cec4911a812e4e5c982f505c62e725c9ca3f05c229f2273c4e700e510263a3874528aa1022542c52d0ec5291e5c98a4705c22a125d3c02100e1113639f8565089a0ce25cdcd051a512e5e4628491140d08562998214972b0f446794b9385ea0b8c5d3487ba6c221ec99c4b9197220e7c1ca91b29723472c1c991b8971f0cac1948374971b0cac194837097070704181820296fb14141294b65a866131a330c0d30cc1221639f8b648fab0bcc44284008f8b1f1474840618e8e1d142dd81d70696018408c47cb8d2e0a7411c88910f961f54748810182020afa5bcc4b30e4921162598844910b12b47ce474d94fe1d323e7c239110a1f3c7ae4b778f9a4efa3e2d4d50f892dbe8bd9183073645f25b6c0c5158d0a160d68285034d2dae2d885f296d317c428e470790d61c1a556caad00512d9e3af87bc86b30d640214b65a8360ef49534b6182360bc437e4ac9a3ee490c564839b24512d7e049843a86a30d440214b478e0a0bfa564d1f72486429c2958214908b1ce44224abf937e2d844d94ab9845630fa556c7470e8a02547da434b80ca0d2a543c239199d29ee28885170c31296e3ac831c947b45bc12e90ae925b41ac8a7826123b124961728a7c922f475c31091d490fb174497346618cc2121a326c64d04a10f0e03d83c28fe70e4c6b147318a661d8a37ec759209d198624283ff0995184e03b80428a9b00ac2ec41358056153409a4591807a08821fad2410c52189492e43bba20a081c89f438fa41609848ae434b8b76075a19cc56506bd02de03b80b700850ae62808b6484ff1d7457a42799c9251620c7c2df05e20bcc543410f9af633bc54182fd18d903a606480e90b62043c0c7919b0c3215742b381ff034d063e06480e9021e063c1e5808700ee01ec0ff8b670671063e06480e9021e16c42eb87470e8a1cfc03781ff031e184c03d8279010e506c1ed8e4d0dfa06b419c81a7254a3a9c14b801d0036052c060838f04fe1cc20c7c61916ce2da2087c1ff07e903a639f80e9031e0f2c043807700ea01ec492810f10fa4d3498a86190126145c014410f831e0f2c043810f017e0a5c03d92a701d203244928a4300de01dc39c873f07762d9ca0d86fd14f60ce405081fb027e1a24393887f05720ea4684418f81d2032439f818f233624941a5934d28364c5430c83550126145c9eb434b81d20324036818f233624b414b89250bee01bc3a387450fe621f404389170cc20464060834b0b22320c3af8af5147929563ad84d086971d1c3a2811901821d641a5875908b62ae41158c3518061ef452a491786da296a43ed19b124a1d1c39c874500ee021443e8ea30b2618641b3851706e250d41a347f381d20324036818f2336) (q (ReplayFast.packedGroup 6 0x95c12c4235840e08d212cc2ff1c02527c7438ec7027a3d2c12c853d005e14cc18c8f491cc20adc0f08f1d1e62192c218868a85ff3804a4f8e871d8e097412c802f0a6604f47a583190dee3d245408e610f260adc0f087d71e3a0bfc79880dd012610c4052425984b23d3a238c5350c6617ca12cce01293e3a1c130813d1e96014418a83191e92398412b87691d8d095e18a82011c6d04f618a83171b3e3d3c09e85df1d0d04f66cf8f4f00a2044408a810b1ba6398423887a70f3604f470085451b4a3b1c12c8257252a36040d08f471b921c16103947684b3369476382b700a20c546fc413d88e21e943c68dd31cc214ac01781e304b204f2238cdd31cc2367c7a784711c02151467485ad00a2079415b8af888e3374c730852b005e078c12c813d0f261f5c23880dd01e603d47638f43056e2d1a238cdd31cc2078c295802f04b204f43c892cb0262367c7a785c508e217846f283a51e2a3d0c02f8eff1c4111c60f186f71b723b1c15b87051e3a4c3c7a18f311e2a11c479c42599ba639840f1802f1b3e3d3c2958111062a0454085825d04b23b1c6c080f31dfe0c346e88f430dee41441d28fae9ba73c347638319062a38cc78a839b00a23c24700825d02ee08ea6e7c6cd034536e618a830c9b3f367c20e8f31012610947a18411296d367e29580511b9235960198d378302395a674d30d1d8d32c6130941f1d0d31be28685050b45309e26d941090c312ac4304c178a0a17ca0d9c0d307fe12020abc0350302156c02481b302ad21f61e9887c981f01440c08da088df12341be84e9196211ba5fdc5251cad2d76632932b0c752d6e03c89352506046430a905881f70bac07d46539ba6194c6b24b2b8b2e18f2574c5170a1217e2448cc6f16562cca3b0c5110a121672348d23905ee0b84674466d9c92114408c809328e5188e2928c268b3f142c281859e8ab3491420e923a8aab143c283859e847f1444284859e8377145428385f28373142c281859c82a3165c15686d480ab4d6c31b405380a20c5418b83190cda2d6c7298d37293e39ec5ae8db90302014c0fd8eb9056e303c574827303423a72029c0511b720604019949f1cf608fc7768b5b1ca616b469b866d03b2367c18a83191be2080c2968853005603cc0dd90510d220c3402a80530f1a15642aa86f70f4a49e42ed81b902a2188c15e827504722244526811b0ec12d76a4f8e7b16b634dc11f8eed062a1d1c18b83191dd218dc3108c21182e08e46044b5b80a219b40f88df102ee3c3475c949f1cf609740ec823f1dda14b409b87950ef236e40198b5980560112336ca5f047e3bb418a83170632394c69b81df16ba2d6c5ac941f047239ea11fc315063208fc5fd866d1ca634dc0ee8b5d05be2d625fdc1ff17f607e469b4bfb847e2fec0fc8e5297f737c418a8319293e39ec15b825d17f508fe75c82011d7235b4729823f03b607bc6f8423f9d7235b469b8f211de207bc6f88315062e0c645ac941f047d35b60fb866c8377394c0288d3702ee06ea69bc051040e394a60ec0af062e1d2c14a82cf1c3522665b487268bc316b42f0482f953a35242548d4289f313e41e585d9822e021a27ccf2b09f2381c1d984f91c0e17640f78f588bb334fc78c85d91dce13e47038dcf005a14ec29591550fe21dec94a88991c29176627c8e070a8e0d141b783b289f3176460e800b09f2373c44c84468bb33b3477387f90bb23c0a3fcc4db09ba0dac81145d99d9a3b9c69f8f1924fe3cac3fc8f590bb213744178ecd1dce49fc79587f90c4a3d623fccecd1dce49fc79585d91a7e3c64a82938506d63c0c7a283af0ff210fc2178f348ff3135c26d84dd1ad634dc1e98d6c8bb3045c2ec852d0a4e3d640058633010d176627c87f91b9e00ac44c85d89d9b373c44c8533005e13e40c585d89133136c26e8033006a2262733c43f295913e627c81db1ccd1fe60c58dce89f313e40ec805d1cfd13e60f38ecc89eb14fc6ee41bb89f213d427987f9037513e682886910f1a13e43d281baa1b3149c0c99267280e4d02348c69120a103ee14e82390d2e1b7408092fb053a08e407d46818d0219e428e50a3a6b618ea84fc11d26c5408e2b0835e81af035c811505f87960dc2031c0630719417638593f514b5415e06c86f305ad29fe53f86bea09f0dac1a0502381a600a280dcc710639406603d83c49fc304242434fc58dce121a7dfc0d927b93ef637586ef0a393ee6298841b0e0609a45f443c780f60f1a7dac55f0d461472408c5b50bea34648d547ff90221ffa7d7c5ad25d13ea62d681b89f3b151c1a24f919046117a7c6c69f26293d5e2998f569ecb00ac03881d90bb13cfe29d92769e0f1d6c2744b89823e2e2276ac3170d421d2a756c5e727b13aa603494a69d2b0f7403c92ab1cd701047354e918b1215f428e4e83800e49ba737d26902e539ae2b683629ca31a9c22942c9859250b26cec60d2556367410d4e4d8a16140c2d14c1b8a62306a6fad1af255519a600b807d02e24aaa329c6630cd1193e329864f0e953786351874b0ca611526e9cd49191219946a34d9d80fa07526ccc56302e1191e32486470e95363e0cf935c9b1b1ba416d4d819d5a3aa408c4d798a6a16726bbc5ef0c7935c634e869b0a3935862f7948a96d317a45b44d4f855e226a6a5c5950da934a635083be9a37160c68d4d238796) (ReplayFast.packedGroup 6 0x12d4504848d06fa138c7f491f3245a485441a803510ee23b435e44b586560ca41ba84ff0b322e342b7859b07c228443aa8a19114a276c1e5832d065e3efc4d484eb118e12dc0678a1b096a416c4fa88350cc61a4a275c32b06520dd427f8599171a166c1f08a110eaa276c1e5811d09d620cc95f88de91db14bca9548df894e4dc2452c68f0d2a229227fcb8d09fe234c1f1808a89ff141c94a84fe91b71cdc36944ff86560ca41ba8b8d09fe23b447f88df0532236a47fc32b06520dd4628855491db2e34195832906ea13fc2ca88ff054a236a27fc3e30ade23ec1e5895307c223b447b8601222a047c16e84ff0b8a080c46b81c100de238c17188a098cf146401382ab02b24e7c9ac81c104a52026246880892a70cac19683d9078511b6196832f1f891106220846c84cf0cac19682669247248c4a988ce896312c44974b8380f21464013850703820c0c5c1821926c24a54624c15904a12786196832f13323efc4dd47558eaa284c3ad8a188eab1d543ab8a1092a7285c2488a0c925f0cb419794cc9247248c24e84a91409248e461848f117d223e2cd8b8e8e1b19fc49746178c2e0cac196808307911a2e194832f0c17492c902841d24b50efe195832f2521099e30583c0819f033c9ef4101820222ea132c32b065a17f430083c913c1040608080cf13de03344cf81090a0e008c28a8329065a09944f8806f139a248c0ea848d05c208946cd91e512a64e842fa4265a90a01bc4fa8231124504064b6810113f20bcc132934513e1099628c850702021a2c4fc93df13de0ca4196848f23ce09948f28d9b139909963a8848f0db617140f7870d20e2223c13387e31ea9040628c850702021a2413286e90e510996283851902021a2439689f7004e0cac197899f04a607bc13280bd275e113c4f889ed0d2a116c6c283bf131608e48b9915111df09a482443bf852e0aac47782df023e1bf40c9906e82034f7c4f78519004e0efc4c582511876267c36f8239065e3e349a289ed05320b7c4f8869902023d521dfc519004e1a849bb82530dd2512c39581f91e92248c1df822d11dd3016280850d0afa01521d4c3a91661300e6248ae082630be40984bff8262063c71d4bfd88f6036c1839300970f1c5c3a54b6596ca132a5c0c3b9297d2dfe1528ae48753289c1d48b3496ef0f7431e4b73823a12444494aaf891a129c24f8aae91ab23e411588d496932c241158ae4968f16c42d9874a95032a0404b465d8a02197257cc53310212a060648792935b14f4325868a8f634c8428e85b725050a2614487b0922f16c42db93b0921708b41188b4e90774f54405883a875b140c1d64899819e1bd2426c5c7013a4aba41dd2a3043520565fe8c03210e1484842467d8cee19f428e4811805e523c19d480da7aa4a8a3fad26b122d1a7e22e8457169115a62b4869f06cd100e1fd863a86a71984263406380f6018a05ac32b06a602d422884030a391f5e064863a8f4f1cfc31d42b78bde080a0dec2b719da06f23c5c5330f151e4e03c821e878b01ec30583dd0789040e1e781028ed316dc0fc8b3c8bbf02bc82c45dd802218da2e3c6ab1f2510ce9778ef4880b072437882da87e70bac11c942328d24f1a17fc2ab27ed0bb628685050b39004e21f855106461ad420b864105da004c006834f0fee4a5c3fa885d109221042e3866a85db19042a88529087e1ad41f9881510264a1c43494a884b3056410f41b58d42353a0a7c4ad278a053c2e2877d16ee080a0a7c0c305da03920a6c49d109904f60c9880c800b0c643a38051000a3b1c0a68f4b0bbe1da4700852d1e1a39840f1814f1e8604f49a28f47080a18dc103862110a631542ee84a50bb504f60a78f43029a3d2c3b48e01000a3b1c7868e61027a014c028927f1e4e0e8c0f1852d02ee081c312911e829f001476380f905fd05360028ec7027a014c0a68e0103fa4a120a6c0051d8e0c5441d83191e9e10cc0a68bff000a3b1c6b68f36829b0014763814d1c323d0a0a6cf4f086614c40028ec71ada39840288123062a0c5c24493450f261e9c12c8b8116e6242c5b8848d036a053c0a68b7f026e509c3c694051d0d096600282591d8d1e9e3c98489268a04f4029853f0e7a042c18c8c07091a301440884848f2700141008ec68ed30014763813d1dd6014a2efc315063216b42d58e611c663c52219c315062e32c217fc315000a3b1c18687211e9e1c8c7a585290612076437b813d00a6014478681fb1cc238042d68177040e214c2ed86210c4a3d1c93f8f268263063ca594005827a014c0028e010a8e4e7418a8317283e3a1c0988f4f04be001470082dd0e7a3d0c394870318e60adc7848e60826304f493e8052800b04f4029927d062a0c5ca0f8e8704ba04f402982dd0e7a3d3c0028f31085e04c49a28f430e521c0c6528cb9093e324a098c13d00a60014798842f297100167a78315062e507c743825d05ba04f4029805102221cf43a1831907d211440988f432a1e10d47a587270e0207b46398ca5195a2e1c17183eb000a29c46598e33294904c629882dd09121c0c7dc872918ce30344378c73029a1e5c1708136800b3b1c73082b7026204f4029832900a21cf418a950f086a3d2c1a392b50a5a16b421985010a1214e444c8f4f1e8e101432187010aa626b400242599ada076c730413d827a3d2c0f7813d1e96)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x185c4ac4293823a0a4a2adc5d113910a4e1e886010525145622e8a0109ff26e45c785950b3627fc11988f089d7285c22b89f889cf0ca4195859506e911c64618457117622d426a88cf096622fc455847106fa254c45c44e386560cb4197922f087e486226ac2f3115512d6194832b07c20dc2258c5f7137111c6196832f08e210fc84c8269086e48c2238c32b065a422c1348437243511ae0c594dc84fb046c06280e284cb1b6c3a9870a83fb04343a541598a661cd2098c52f0a524822072c13117fd01ce958847e804701cc4d880e500e6009c00e85070046145419481fd04fa05644e085f5108d05660118027003a01cc0fe827d06520cb407291f30a2a05644d9837d13c20ad40ea912d275606c44a341fd80e601bc45a81fd13c2030c132947f137e1d7c25382e3213d09960728329065647bc19691f300e605644d983af23ee07f44dd89c107ce12c44e481bb0ba248220acc32b02b107f6039832901ca0cb48f9832b06fa26cc0acc6171e5a251c11589c081cb01cc4d880e503fa01cc013801d00461454196815904fa08c411289c1128e0f149d589b303aa0ad44f0837d2136079c8e4415980e601bc45a815905c62784132899882b30394235817503fa008c195815884cb01cc03788b50936046c13280e508d61ba40398519004e11c44a3807903822224624821888e301cc196822b138251fc1e289bf13662afc3af84e684cb039403989c904ca12d44f089bb05ca033c2448470896b01cc4e4826501ca126423882f312d111c607a91da84cb0394235817503fa01cc011832b116a0be40acd06f23823f1c29980351ec9039603982dd02b227844cc826501e622d4187811b018a126c18180e513921df43a9814d10520e6c432415980e6056407988b482b301cc4d880c305ba01cc0ac894704562704a3f89bf0ebe129c84f415981ba0ad418480730c2e26cc26a846b02ea07f4194832d03b207d49d593b1126a270439f85fd02b21d741e782011c92261456489b907ce1a649a2848926e21e643be89bb292a12c44e4446b83fa01cc4738123046608b49bc89c112324eac9d1806f133222d417181f5063f41bc0c58fc683fb07f4283927700e601bc147426580e626c20fec26500e60cb48e481ef03fa477a132c507261907f61cd89b082a31a840a84123a66605dc5244073971a0cac194837500e60f8c1e58515046608b449b83e100de28444ed88c70ebe129c091847103fa1ef44bd41fd832a0c6c7ff87231f8d048e5c6832900e60f8c119822d126e257403788c713b60f8450883cb065a048c0ca8fd51fd20e6c80141238ebe096c41e87e3222a2ce41718a1b170626a2039cb8d06560ca41ba84ff0b3212d40398265024606ec23585d107c2285a091c4b5171a0cac194837509fe01cc13282310456166c18f832d065e07f423585c90b9e138c8f791f323fa3f541ce8035240a1534840819d034243d48c481230ab643fc18d879b236e210439086412415138e28c850706560cb4197839b1fd248b490a80351cae104420e8689246d11ae25a832b06520dd427f82310456400c9119209006a00b40248771089649e43c790ff220a067485f84458a6641420fec4b506560ca41ba84ff0b3208c411585070a2a0cb42fa844523de47cc7ea803503fa420401580490ee21e9443881f9225907f60d081fd23120c6c8db44458a0e0cac194837509fe166428a85f508d607fc5c6832b00e60994196909b1efa423c1cc803521761c74222846d89c64302235c4b5171a0cac0398265046200bc299905110221e543bc844508d63ffca6e922088d70cb41978399083248b2222c411069b009ca5b426587c2274a039c4b506560ca41ba84ff0b32166c2b78b8d07961d6c03989dd04ca20d443b8a4b0462252c4c38c67123909963ad825a80e712d43ad832b06520dd427f859b0ade2e341e58265069a200c41b8863088a18ac03985d1143901ce195832906ea13fc2cd8265096a15bc5c683cb069a200c41b88630eb620cc95f832d065e11ac0398a0b1f7e12cc72089ab13ee232c08e8861190501ce1a688031062201c236896100e6254c4f4446d869a200c41b88630eb6111431585d51276171441888290c2e2e0c4f49271135511163018601088911ae194832d24664814497839b141618ac1be8603088b27a430b8960869b1224252848d143a24bc5054265896a1d6c5c683cb088a13fc132868f0d2e1a5472485d71319099625a875b171a0f2c12d832b06520dd42b784b50eb61af432d86c509be20c41328411093e1a2ca7f829706560ca41ba8b8d0a2a0cbc2758bb508e24c242364265906e218c41884b50eb60cac19483750ade1b1435e846b09d612d4195832906ea13fc2cc856f171a0f2c31586010bfe09940dd90032446482401a802d0a5e0d34972833a84cb11b449784b302120992275c297096a1d6c267832d065e187442186d92612121a235c32b06520dd42b784b50eb61af436284eb106e218c41992bf1062133c19786630ba20e6c1ce91fd240a1874421846b13de283425f88bf0636039a331c32b06520dd42b784b50eb613fc5c683cb0c5617f4301860112a6253c3c98a4b02b22622275c32b06520cb47f491f3242a00d4271c52f1cad12d6195832906ea13fc2cc859b0ade2e341e5832d065e276c50c88a512a60f844f387551422) (ReplayFast.packedGroup 6 0x4bc09592fb052e0a649ac894289ab04a409682b689a7129c4a4428f81b20a3a25ac01d00d64fca258cd3507a23512238c01d010e01dc9eb44418e221cbc3874413901a24d21f5c24705b50f0e3ab8c5c877f14cc5e6434d85ae0b4c2df944280770074043803b00ea50d2197c01d0a8618f4851867927090cb60ef879c86574d7c59d43299a5a2a4c24e8d2082fb154c293817d0af10c3e6868cd91a2a342c1f98cc285fb007437686f11d210b265f68fb30c8a3ff215fc26118350a9e211841723fd0a6e210841f0826480a147c12f025a1bcc16d427d890e120437384ca84cf14d42f9426583ea0b220e8c5970da106ee94c838282a31ce439441018dd20c0c9a740f58e6e1ca2067cd9b239e46f41cc91e481170f34404402385e60a947aa401d803a008a013c707106500761df808b06520cbc00e810101ea4d1446181bb0876054432d8977142e0bf40138923140a09f43c1888d04c9009e080808b01ea4d140678a110376054450b801d118625dc17e832f065210ec32d8519004e0cb47df847f134a094c9bb898f04723d743e887c11aa20a5c14d931b0b2e23da067c101011603d49a281bb02a2285c4bb801d1186033c2698519004e0cb419785c90e9e07447df847f134a094c36c9377131e1a643e741d18202022c07a93450376054450b874f0b920074461897705fa0cbc194843b0cb6033c2698923140a031436d9317111a221c3ec8441108503d608081d101ea25da0e8c0cf04ce116408081d1051e033c1338695020200740458329065e10ec07a865b11862b045c7856f0b321d5408d82f1054a29fc52d428f84ce040400e808b0a32141c194832f051e10ec07a8685118623dc4978a05054e046c1788a5b0fc21e0c13e849b13a50a3e0678459020207460e8834c84cf040407a8a128203033c00e808b0a32141c194832f09be115c22d810113ee2b04465843b19061a144978a0b05e20314194832b0ebe417c5b94101819e115c00e808b06520cbc08088b51176223c21d81511142196c45588cf09aa0cb4197811f235a0a8c3ef95030f8222fc1368fbf046e22c49bb823911590406067845702020be4178898302a225b2080c08b06520cbc0808267051e10ec32d82bf13920404045832f06520a3c21d865b057e12440628ab5257e20cc133811d061e138c50d430f9e0e0f444a989ea857f124408e8751242d0a3e0808267023a033c22b84df136a13ac27389f510fa2732133c151037700742e7415181161c32080c11d02a21d7c0804151819e115c26f808b06520cb4197843b13de3efc497847f133e13ac46d82af12da524c4c54101819e115c0458101125e19fc4f74101819e022c196832f02023efc9ef847f02a21ff406086d909524ddc4e48983135e265c447823901521a6448182bf0536450c3e84101823a26ec506810116ad054632d832d065e3efc9ef847f0ffa030436c9377156a1df43c187cd111a1c2c4c189af2842265a067c01d01160ca4196832f117a033c4f6843b0cb625c407a89fd023a054433f8a0309521d4417e921713f63efc4d087fd0af64ddc11c898c82a3007445e80cf13da03d44fe811d065e022c1948971087614642838a010d0a2b043ab892f13f60314248810105e2224a080c3290656417a07ac08b2689033e045851501e9007600e81510146022c9a281011372223c28789fd019e27ec4f6848b18a205c44788507252a31342ca823313fd040604593450146033c06e81010116141c194832f08ae28144bb89bf07d6223c47b929503760abc1519187234506ee47b808b003a143c1978171037642cc880817b1ff506ee194832f083e42c4879817b1fa505460518151069a17fc0dd81d1896a27c20ddc5ff011611649a28a12820303cc0804151811617f407ad34513f9022e0dd808b137e03d40dd83bf01162b042588457136a05440e883cb04ce2afa0a8c9690c060a8c0a888e683a312243af811f09d220f43f189691712525c14784bf139103d61df81bb01162b0425881d108ae26d44e0830f046608ac4738947056203d4694860309fd0c3e195832d07960f441e189b283a306ec04589be81eb0ac42ea873f086e1b4a045c1bb077e12c424484e3011628442e4830f0eaa284c22c869513e22e341e589d3171e15bc2aa85d701ea25dc4c788c3053a074450b84b316da2812187c88f046623da045c4e303760efc25884890a0e115c22d808b13ea2864447897b252a23ec5c68c510796264c4ed829b17122d9c90f8471097e286a045c3bf0962116c04589dd111e08cc475408b861e138c2ad888f011608cc450806f11a5156e1df84b108b603d4465430f87a61d6c1df84b108b6138c24480dd023a0c3c7838833171a2e3c95f80850ab615542eb8c83132a0a643de455b803a143c4478c5102e2235c10c93710466070447144ff86560cbc8c7843f232d138e194832b07c60dc20ddd47f03750d364e28459136906ee27f83bf09620d3425c84af0bee52044d989bb037627041be855b09c5173e01380a489ff12d44d844b1891225c425889fd0ebe13fc2fe8a01054a03d445e8617158e173c501461785e619941528759065a0cbc08d8ac720ba030406286d9090e27ea301c969053226122ffc45708b627da2fec9ed08ba28022eac32b065a17461f3807b0791173e06284b313f51726300860313ca)) (q (ReplayFast.packedGroup 6 0x26da213c051084e0462210c7390c7507f608581fc854f1084153446f8ab62352223c6e716f111160178f5687d70f8c74a420f83c6083a1d3c0d107d50df6017844484b71d7c12d43519db6303a12cc60d04b10c76299862285cb14e4827404d81a6013215ec69b1a2d099602e82648577007410280df26f50a7614e8780823b0474449426b853a09aa15bc885074d0a361528b6084ef04bc4ec42758326111a107c52d10a508360928e46836312ac23c414d8326317a082c08106a1030e9c88af2814f1b34342402181be08940828d19020a0534094812d056e0534053851700420e3425b80c301be04ac096891b123e249c1be911d040e438a082c105014e01bc1078932820b030c09680df020a06c4094902b014e01bc28485170bea2912082c12f025a05349b080a701be01bc11289128187029c097812d029a4d8406183cb276e083417081051a3209ce4d1899d079a266a106c20d1236029c0a680c307964edc106892b07a60f344998d19123d083e11580de81870834097812d029a4d8406185071225030e2a1814f041a029c097812d029a4d8406f80210a2e244c49984bd1a3224ac48f838d123612dc40480c2841b01bc053420993c627441e889ca820b269c4cd83d31345030e1048926814f2e9c0538209020a4a9c06181290a1204ac28883e10b3a0ac40d14105820a2e9c10480df040a2354105c1290df504165d38175014e0824094812b187a030e28485110b91029e053812f025a05349b080c3115e0b7c45440c3825e04b40a69361014e0b8c1788964814f030c096814d0252082c05382b701be08ac4c840a7818615ec097812b014e434c11c80c301be08ac1048978814f029c0618105023e175406f820d041e133c0a68129025a0aec11c8277056e1d6c4bc41058186037c10481048417082c15585188417030c2ad80df040a2354104c4d50299030e05380c303ba076c2fe40c381be029c104812f025a05349b081290256244c49584cf1dfa11bc3af85d5057a068c15582b1121e24243e58938814f029c06f8efd029a04a409682030bde029c2f9820b01860b8c2e7420b814e037c1028af0814f0b940a680df025204b4053892b040617bc082c22b141d029e2f9814d025204b405382030bde037c06182e304562312061c75f029a037c284812d045623144eb80c30b4e129c5039123213e1c74259912913e60d1c2119118814f0b942f984cf025e04b40a6936101be04ac451846f023e1d7c06190cf221a082c05381050fc20c7414b82730a32243a053c12f0256029c13a890f05560a322f9c2e5025e04b40a69361122615ee097812d029a4d8406f8129040617bc11589a685cb07645d3414d829a053e11280de829b04bc096814d127a053c17282f905a60334451414f8af605342ff82b10a3614244848685029e17ca2ffc24b0af505362bd8129025605340d145fd81be04a4095812d0c2d053628d8509029a260403788cd05e2053c2f982b10d0917ce06f812b025a17ca0a6c06f0299053e2ea80df025204ac096861c829b1d4c14b81290c0617f408d814d0bfe25cc1478965029e25aa2ffc5d5025204b410180df025617fc30ec2610c2f40ac10390148bff2ce43ee886b0ea617143ea85ff0e1117f630182b11152037c28d8509025604b434285fd1191180e17982f9115117fe097812d0db21b7416a899a8bfb19942f9d0ef040e44a22eac0df025e04ac096910d040e434a2bdc0df045215ec48088d111c21d4c094806f11d2227c08d814e8b9f037c114806f113d17262fb85a08af715ec2ad89008af704bc09682d3019a15ec2e482f31151172617c857b8aaa156c097812d05a6033414788f3113e1d4c08d814c8ab708a406f45559dfa037a2a1c22701bf2d5406f4519825e04ac9ac404f8162013a28ac1290a1f04ac61e4277857a09d413b931c8a0f0b7c48444eb9b1a0c22273cb97141d0b96172891288df11bc45182e3122511be17082f5115d038e36e849906fa4f0206fc0df120a038c118895a81c7139c071846f01be2e9c07c948512ae141c2758b888a0f038c06f8ba701f252144ab89490042145c252848d12c6255468c838d096d139e4a480e301be0f2c5d380f909de255c1e68d191299038e23780df120a04b407184e703b62912273c129025a12e6370907481c7037c284851701c617d2237c0df120a0bbc4a040e381be04bc010851701c6229c4a48ae910f612f468c894512ae25341c6875f023e0f3425b8955018e1b7c23740e381be03745d340df825201bc453811b01c6037c4b1875305f205344aa8949051e053c4a240df81be038c26a414d825204b410185c50299038e4a4806f01c6037c2738957290a01bc01284b90149139e283806f114e1d7c287896309c625144a080c309ce2b1a287c06f0dee038e4b188a712820c34071828f12a9141e03788a701be1224253948512ad13fe1e98b8889a7479c838826122a5037e06f806f114d037e06f84e309a62512271c12f025a0c0c9b044d392820bc408d895b0eba139c18e87e10f064dc4269895712820bc408d895b0eba139c18e87e10f06037c4a4886109da254206fc96300de229c08d894109c61f843c180e312aa0a3c06f894481c7046c27187e10f060be4062849d01c5037e17c811b0186037a275c94109cf04ac152829912be06d44a144e385e6) (q (ReplayFast.packedGroup 6 0x634015804907e21dec21f88511e821ad49a041919c0604f40ec94c30321151e69f83eb07320e7402a84890e76135c26e83a31dde0f9c1b48f4d1e1649f439287552a363cf21f5c00b00aa0fac39a8edf1e3e14946e181990a8e39742db8f4903f208142fa8bf30a7a0dfc7918035084a395a2a3c00b0e0a0ecc6fd43eb80aa135c26e83eb07ce54141d143eb8a8e0fac2db8e5d1b86002c382878383de37ea1f5c00b07463c7c1b48dc31dee18840cc83ea8a8f002c02a85470f060da477b879d0c423c7a3cecdc30a7e17d40ec813d03fe37ea3c1c6291e21151e6e1800b02a601542a38dfb0a4e064c2bb88510f2e499c0ec879d0a7e17d22a3c00b00aa151c0cc87830f3b0e8c1f583691ded1e0e0ff85f487d7002c78f852107d63c5a02ac7450f06015431b43eb8016054c2bb8849252e399ca8d8f1280ab1e0c3a2863b07d6137426c805507121e74a848ede8f3b0fac26e84d900aa0e243c1800b02a6186c2928dc3005a06642bb884f0ef21e6e0248799806600d41bf478387d6137426c805507121e0439a8edf1e3e0e7c3198f108f03045c3aed27f010d0fae1ca839d07321d741f587810c663a8477747818e8a18e43bed5051dc10fae3ae8399072a1d1431b800b2a0a3b841f581ef1be50fae6dd819902a6186c293802b0e0a39547a483eb1dba00d474b47058056076c3f2813d0f1a1c141bf475d822e4e22381cf0106d23b920c8ce6303b6380a02ac5d900aa16dc2da850b0a26145c30b851d09ae18cc0c88e5d0eba1df41d980f304c637ec7608f2303b61c0c5f8477d89b2129424683e31a4d1d7628585170a26015428e84d709b22af41f183288eab135c26d84d90ea9064602a950903211d56233843f1b1212946c14705a4f21c123a6c5230a4e384a0c8c39900aa18cc00581170b6e4e8428585130a2e14742d4861b1caa0f8c0928399064a054c26b84db09ba0d7c76e8dbb03321d3410381911de6148c7478849107e1d3e32086431dc6543473e474d985a129461940559a7e0e8c02a87351e3e0e647774735874a0e7476f43a38e6a0e8c1ce8f108e6b3c7c1ca8f2e80ab140c28b851324fe0152397c4d709b21cbc5588aa309262aea397c4d709b2205c0d88d428d371e1c221420b8b2e1b5436b820b035a052434e869b0e7e185ca45440388ba4d52197c3e3065e100a391c4a517111c066558ea4889f14ec22741bd8c8614a438085ad0ce621a43d287b503791c8621793848e2304a40958dcf034d1c3e24e86f08417165c105470d98f631fc22b8c788b8300fc73445838b1e160c25b41d38cf60ff421d406980d217040e9470b829615ac2b188668e130b6c08c821127251bee03584bc8de303149bf889716711b1e0c6852700561a3e01a93311d6111ce0f483a10429113e0d09294889310c4a5e426f8a2214242d1420f8a22158c2b08043005107262c482fd0d7a036a098c44701b501160849309033e4aac0d0805b011e302c93f86310c660f9468c85990b2e16042c681070ade186c09881c90212042c08680eb05560f2c0ba81071d4e011436384b71102506c2278737085610c439288b3137a271c54f896683930d7c23c86130051011608580eb021a04247538411052e1b8c0ec808f00b6041c2d485130a2e1a34014803100860d7c022826f03ea1c1c0e481fd01b6112423f84b3086e0394107847320ca41a483a8c131ee511ce57c8fc125d61d8a107c20f21da4384871839b042909be28b82030b86133c135c2cb0619011621e841103b220b496392a303fa036423983f704061a3c186843b0dee196c022820f15f243dc87990d50a5a176ca4e881b10b1083e8128f6b202e14ac72b404584060b740ec820f008a1d7c7aa87df0f8221dc13786bf1905011610182dd008a40b41038c07183e315c1358c14808b1bc401680451f221dda378cf831eda1c2c7bf420f95f21bc43b18f971fb6081c10785da8de313cc296879d226104c6084810b021a03ac0cf81a1052e1b8c0ec927f079605d43788ea7082204c410182dd222a1bec416870923551bee37d870d24122a147ea470d8a6600bc3b18fe91df6400a37dc6fb21011c262d485c3258e0364239830d0dee1c248409037217e42ec385c207074a30e2384c7090a6614b490447098ec63f54801885b06f904c608580eb021a042475386e303b2023c02d8107025a07d42e492a30e0e010c0fe835f08921a640e480db08fe12cc21b80e523c23f1c83781310ec51c1e35e82d101b51bee7be802d217e3bec84d46f18dc60764075810d021604240ba8ea721ea407c2088af88dc7016c51d46e1a3563efa368c73f0da115962b28d128dbb0a943a69496803b00743d8467d803a19f236dc01d16d11b1600e8c048d03007434046bd803a3ef234cc01d1f69015600e805481af007406b4693803a428a345c01d2585032e00e80ca8cf3007463e4663803a346a315c01d19dd188e00e8d708c3b00746354617803a3ab2301c01d197d17fe00e8aac832f00740cb45fd803a3a022f9c01d28e5057600e815c8bab00749f945cf803a50d22e4c01d10ad169e00e93208af700749794543803a4f5a28ec01d2705146600e935a8a0f007444144d5803a4bd2267c01d0dc502ce00e80b2897b00749394029803a00a225bc01d0a39110617c8b3927ea110215fc643057d11e64e189bd08b6) (ReplayFast.packedGroup 6 0x392c0548149014e135c26c805501ba354c5e384dd258e314c15181ed0472119c0798ec4847303cc76040a989ae037402a83a3093a19fc6ae84d709b2015406e8d53154603141528468814f135c02a80dd178e151c26c84dd29e602a429e825905f60e2467282e7014e144c32585f90e3e19ec9c282ee814f135c4e880a70472333a1c4c73b021a30ec16b94c505b5029e29e87490e76044c3a08291052a052c38588670a3a029a11cc4d7178e33941738239162a39e217dc2590152135c02a80dd13a22f1c2a387490e76044c086874107461274551867b0e3e147417d8e7905ae1c2c6728295150d096605484d909ba53cc26b805501ba354c5e385470e76045c26d810d29f253dc3fe926d054604cc59882590712127438f8f4905b10e262a3811704b2028c24a8f49282d0a8e6fd84671bfd02a605481d1893a03f605184948153015406e854701520a5c26b874105460a9459881d11ab902a626b805501ba13646a9873b09121ca421982dd178e151c08b83b101fa02a41828ce507121b7c3ed87cd27860b0461c81af274102a602a84d701ba136c6a683b10152333c26c8d530e76122439484330a8e17ac2f289d1178e2a8c2218b31028a04cc6f582af1aba11a63ac8af48887045c089874104b20aac8ac8e5f02c20c241489041096d0ec626b805501ba13646a9873b09121ca421982dd0a8e110c551811b0761110e39d84891c5910ce06280c715460c1467243b189ae137469d8bc709b6353408b83890fbe1f843e394c718724dcc0a5946b199e09641168b308713135c3a08a5b1aba08b459882b103a10e067648e0304d23d42146cc95049f3c5c2338f3281bb0e04051824f01ba0154520822d144d093e1c0828d01ba151c05180550e8a045c26b84d9032212742218aa1049e181478d8a5308b6096410f8a7502960a84a3587c91072208412d83b127a10e062a3861b00aa122426c83a3091e1764234817507021664005875502a610cc1c4848b0a4e15dc42787790fde3c946dd802b0f35122e6c881ef29f61cd21c4c73b09b21374a7a8389196e1c92234c4d900aa11a424784dd09161c140a094fb258e1cd2382c4890ea90a3602a84890e761364382848f0e5e136402a8705051a123c3be846889171e0c2458bc502662cba3c1cbc102662cb23bec4890e8a1cec26b84d909ba4b1ca7d80f305de008439587291746505c61d8f4900ba49b4a1b85d48eab1cec397d38524fa1c921c0c117068610cc1c0872e886705d435785970562002c74f8db302a610ca397c73b0e5e03cc395872903de18cc9b688668e5f135c26d8be31e511c16051828c8bb30a5c2a380550e82136405184690e0a122c15282990546351c66585d916591c1614b874109b20a9414c82a31aae333459785d983a206d42cb814b10cd11a6645848b19110bbe26c8ec11d763a4c762428d81ba151c02a83a3093a093c553828d054a107a146c0dd00aa151c520828d05de107a146c11f088601541d1849d049e2a9c34a875708b613645508745099a137437e91151eaa15bc1e587db0c6a210ca7984691e2d093e3a0867f228a2a2206ec54700aa1d0426c80dd085a12443c383a3049e355c33f914519f1093e26c845b0d2a322c26c8bc50e8a0a94146824f0ade348a2a3c05509b2151c2ec84910e09125602a84d709b2123c6a98d5f092a350a2a3c72f0a8d1cd626c8dff1be63a4c6fd472f814601542ec872f178208c46a2472f80aa136424587059aaa08c45e245d989ae356c26b8231178d123e24784a109163562247cd49091e35022a3c055148208c4552449d80aa135c26c84e11abe354c24e8aa289c310b4554848f154110b624884a91ab1107e02a84d709b2549a1f5c3d1154a12446aa43a380aa13643978385870a128c5ce43859542122c54e42638a2614142fa419180aa135c26c84dd1a7234ec2488a9a80ab135c26e80551a7e064413183850e6a3b7c78f839f1e220f9c1b68ef71b863c5c01a802d083e011c3bd87f128c21e0a1c2c263032234fc02a84d709b613743fc8ef7070a0dbc1d18f111e2e13843908f13087e35ac1e78d8a870b3a840c842639a7e015426b84dd072a0e6413183e70efa0e8a131c399073a0e540c8873b021a098c1f58eef1dc236ec1b68edd006a0e140ec820103fe3aec16c8df3031604d4134825d2a3d0e161cc83eb03220e547708ee506da3b741ce8eef0a6a015426d84d90bea144c216933d1dc6119c1c2442d83220e741cc83eb1dde14d402a85f50a26142c2fd8dbb072a3b841b68edd006a1d1413181172506122439d810d085a468438f817503de3aec16c8df303ce028ca8e81350456293a216cd6f08750fae0c8836f0bb1098e1cc839d0322015408b826306de021a131ceef0a6a16dc0fc85f4832334fc02a84d709ba0fac1ca83990a8e064477083e71b76002c3a2811709b613741ba937d043e3d2472a8705076637ca0c8c54700aa06442ec800b06fe052c3a2811709ae13741f383691b7e087c7a48e590e0a0ecc6fb41918a8e34fc1f58745022e136c26c81911b96098c433842d0296371c10f8467087e3d2462582071b55098e6e5800b0e82376c36786b504c6546c6e3426389b613643ce41918a8e098c2a3853f1a7e0fac00580550e820ecc390874d0d9e06443aa84db09b2384c6ff86b50f3b119c6c34755806a)))) (q (q (ReplayFast.packedGroup 6 0x35a41468036824f188419640f7830607da01dc0552a2613e201bc13305f60c8402a84f90722104421a803b01ee00dc7098dff1be6368c297802d06761f9c3f892970ef608e41f9403780aa13e421a8411024e36ec771802b006e13c40e88826806f00d4015803703a21fea01bc3211de61ad4005843f006e35a43a2811704720d3c713854b0502067c0b687b7283d049e2088321006e0b7409382ef005e14cc19d87e70fda4a5c411824f1e8209b46ed843f1cce13c43df803508be1d5c43a834f0aae1afa127c4110a6600bc19d87ed10461f9c94b80371ad21d1408b82a31b8e093c27882810d6a507c346800b058614340cf928302d90a8e2088533005e0cec3f881d18ef611aa07bc05509f20e4421a803b02660c840938e991bce0a8c73e802b006a4b5c662403b80aa13e41c88435082204cc190812703a2012c01d82a31cfa0e045a6404b9de6376c1c08d96807704bc02a84f9086a012c6dd8edd0dfe10043bd885101ee09641b6803a809714c42088d69005e0cec3f4928700960c9c1c0837f00160b5c1d98e2a864f1eec6df82d701ef002c35a817c80971044017833b0fe21e5c3bd8031005e00dc02a84f901ee0c9c1d8818b00950ec66eb87bb03d211120e8c05509f20e4421a81330642136c26e8e131be637dc6d184fd005a4df466280330fe21dec0e84391806e0154a8084f8826700dc02a84f909ae136470180f70986372c02a84f9082210d477281331c160e06015838128c104ce02a84f9086a3b942088dcb0056049c74480371ad2136426e94610fce1fc43d2877b29ba10040ba8193026638e400582810766507c346932b002e0b0c28982051cc60e444388f1687034b542004321806e015426284f8806f0e240ac805509f20c841c08e131db23d4401b81e71bb60ec420f8e1d1de5107e20a8af887630e040ac818b1c2500de0938e99012235a402a84f9001652dc20884351de6376c0c9803715f207b47b4438187023b241c0805509f2107c1d88eba883f0e046db8cc50fe21dec0ac8def0056136c26e84011c464df42358ebe880300ac019817b00950ece0cf94e0870309a40ac83b31be60e041d1cda3198a1fc43bd802d07460fce27e8035008d0ece02a84f9076310d45a1432182b20bec6ff8f4104d23b1217dc0551ec213e20fbd335064105661468d68824f0bbc093825f04ba0e2470982fb0765049e11b81f705de049c0ac83b11bd60fae29d930c87630bbc02a84f9098a049c0ac82fb089e380c02a84f9089e0ec470e8df28763368c02a84f91ec237fc20b802d198a1f9c3f888130ef6187c27e83a3829600cc0e8c1d100950bee75b844f1c250566130805509f2131411b82a300aa13e426280f7064e3da402a84f909ae13640f4818b05f6130a093c237024e098402a84f901ee0c9c2628158864f015427c84d709b2541a0acc00b02a63da40f482a324ce501c738412780aa13e41d98f61024e37fc3228e0300aa13e426283b31c26002c3a68da30332015427c8f611bfe0c9c0a986b50af22124427883f0fde05646628e0f2a1e37ca0fbc2ef1d360e240fb828d1bdd0e2602a84f9086e35f2183c69f16a10c066ff843f09f90bee02a84f9082210d457c8ef285df0a5c6b442e783c6178216bc4db09ba0b062b08366854b10fc11c94c9293907de0fb8ed904ba3a62151cddb04c236ba148c5630b410a3622783b284b3136c26e9022849f372c6d38dc7047310fc3b241f784c209a473c41d1835e368c0bb8da6835f06040c58dde8323116c68f410d8c82190c0868dfe82b316ac2d68dfb2a2e378a089c64325790436a868de681fb249454c40dd82b214cc9f28fea818f06340c38da281530ebc78b40a7823e116c34a86dc80ab029c02a806f0745015624480c703a21cec3b680a301ba02a402a84d709b21a6c22d8c4e81bb136402a80dd03a21cec06384890e56107c26e94f30e523b24178828d1541037605184d909ba1cec063848903a21caca79872900aa53f49c2824f1e66548c77240c7814e031c18380fc818f031c05480a700aa12243a2873b022e13641d1849d0cfe1c942f781f7250603742488aa50456294a06ecd55045630da063c2dd00aa135c26c80dd189e02a408f841f0d3612740c880a700aa1d1426c845b0d2a0a9437e91150ade0f2c1f585ef0c6902a6053806f00aa135c0868ce5191a029c24487450e76045c1d1849d1546046c05480c704723572063c2df09b6135c6a68695054a1d6452d80c70fb502a626b8055191a043467282df015213646a984890e761374762872b08ce53cc760410d89ae01540548c8d09b2354c053810d01ba1274551830328de0bc4a8b8ec508ce3b0206ec06f014d02a626b80552a1a03746728c8d09b6353405380a905be044c6ae86950eb2031c3ed840100de2a8a063c4d709b2354c06386df09ba34ec08b84cd0f9a210c16086010c0a06bc6ad93a11871044ea8680a900aa135c06e8ce5191a122439d84db09b2044c6af82590e521db45d0425989ae01540538c8d2a1a037467280a90226357c24487450e76045c18383a3047319fc39285ef03ee356c941822b1871044e26b84d91aa6136c6a683f326ee333a06ec0a70e76043416b830306021272054c0550226135c3a082970522333c14c8c8c814f015426b80dd191a029c39d848901521c940e840a989b6) (ReplayFast.packedGroup 6 0x39ac8e280350c03358c72b839908224c9c8f245e183b201a47a491cf0f72475c80c8e6b238a174e1d78225184916f62958bb8807b076414685bd03461e1451c8085017e00f412745bd845e0f8c51c4573a88601742858573039d0a3614685772056077c83a85bd0aae06b42e98b9e8377419c79681bb048241a22dec28d0aee37b42ab85bd035906ee1c985251d620ebc0dd8848851b155c2bb81950042076c0f48e4f224e176429a86012a0a446429981a31f2a158c5cf862d0c6624342f08e6b06ca4fdc1e292bb0b6a0a3425b46018bb215dc0ed8e4f0b7a155a2f0c3c72236090401a87f3223917660d685568b93089461845c1872608ea2abd1370aee08bc2e081950aae16542e4913a8af715ec16c45c1a26e08bc1f185c11c3e18ea2e9c633147117261128b7e8b8308bc0ec87d68b7b161c0d180bf020e175c19045ad8b2a44da2d5c1af02e515e63e186388aef0c6c2ab4573804200a40b980d1048e0d322abc55703ce07740f590291e9241822b5c091005115963e1822e832b155c0c481951ee5155e82981db03d244447a49182886746342198b708a9f1af423f454b8e7e18e2242c73d0909151e57384428a3b429c922826122d513f614682508393006400d80170afa072227cc641041911ee23d81fc836b06d426285a30abe0e8a270c2d103a9137635e8484818f1af406342fd862a0bf408e44db823a1c946dc44d997762ecc22d8bb689af034401444d5aa0a3a8431e44cd87ba4ab2262c317015e046224ecef905a9125603c811889231a6413c4387870e1bbc7f083c8891f00f401c81188917066499a446b85f603ac08c4469886e52da233cbab0ba6503a22fc38d071616f42414445886226b206ac6ab01762cfc42680290be6035408c44438a5a04da219c2a11905002e0058708883f002c2b2440180162d1a1f9c00b170d0a2600582888767002c33643b180162d6a1d1c00b18390e460058de08713002c6834381801618721bfc00b1be9088e00582228673002c32743338016191a193c00b06710c860058e6e860f002c407430180163b5217dc00b1d4d0bbe0058e4485af002c75142a38016153a146c00b28150966005944c849f002c2e441f7801651520e8c00b0dc906be005856a82b3002c97841538016135209dc00b103904ce00592a4811b002c046411d80161d2a08cc00b0231045e1838b40821b046c171901b26e1032e005806b097a01bc18c807902325134065815b13a9031e005864f066502a658e8b1b15d62c8c589808b1641015600585c106c5012e02081f100ba04b4038808507b21a2c9be403b957a138201bcc7f08b631ea005c1170076021c0258dcb02b2380c01b80551dca1c0c1b7814d001501566e581591c0600dc2998bcd1c1600d4054404b9b96056470180370096002c12c8f01006a015493f8ee50a6602a60c587ae80ab3ca40ac8e031b96012c00582591e023a84772805509b2137496380a919e5015626c84dd072615ca025c0370f32064c668403b9ad2043402a8ddb0076135c26d80c700962f8a063c1591b4600dc35786cd0016031c0a99409005e04ec6dd40558cb600ec02a84f91ec2371c3208417023a04cc09dc055168613e2099c1591b4636ec0178132823b015427c8f611b8e105c09d403b82b2368c01b805509f2104408e8531035e36ec01794610fda21747b08dc717d2028c01d41af80aa10d427c411d80aa13e421b8dda818f056400580c710cd04366b481f7021a0474025c159006e015427c84d709b613646418f61035e04ec0518437086a384c7a08ef300960fbc1a4843f06e2329c6548a6703ce0f2c3ab80c5818a2dca0d7c03709ae136c22e8459195104766b481f7021a00dc02a84f919061ad40058e1d09b6135c01b8d6903ee043464186b50016196c0ac82d70276028c0e8811d035e067c583845b160506be32d82d7006e06bc2988bcd051906be6f98ddf005a4cd4662411d82b206bc16e84db006e0434641865b05ae04ec051805509f23d84359815909ba052c9be8371079604740c58300823b00dc02a84d709b613646538ca914ce031408e41d19ad207dc086803719061ad4005865b05ae136c1278531179a0a8c0e8818b16050a8e01b8175033e0a363c58e2683a300dc6b481f7021a135c641845b0d6a002c32d805509f21cec26c81d10d61093e0ac83a31be5074601b84d7160e056426d84dd03a24cb4319837126fa06ba0e8c1590ac606ba09dc03709ae136c650845b193d04363578037049e1b342c7810d00560a3416b81d10a620a8c3a7867110de1e5c0c5813a83a300dc0e88ef285af015427c82d71de610547b08f4085af015427c8423082e3d84771428d80aa4e7427c410d82b200dc02a84f91c2604347b08dff082e2fd43c08df2849f1d041c486ce83ef015427c874105ae093c0fb828d086e1b3a16bc03709ae136c208870c83ef35a417d81f7006a0b5c17783af06410bbe0ac82ef006e135c26e8ea11dc20f9c3198c1903d23bba190c4d909ba3a845c242fb806e137463b42ef9d4237ca16bcd69051a1b343578159006e00b41518e13021a4bfa151c03703a10a3601b84d709b609b663d8c7f08b6320a127c03718f107de12c8159006e37dc7508edd03a2096426b84db0822108c5f186cd1e1d07460c5878a830714343444133806e36ec97f8dda806f)) (q (ReplayFast.packedGroup 6 0xf40cf817503b23d2409281dd1eda4044019815f06de17ec14690371d56055401690310732012481c877b0e3a1fc4662903e82bf003411780091e9204940ee81d9181624340af902d270a3aac2fd815520624ca41ca9039046212fc523415f9e9207647559031072605561188e30824b00340048f4903b2166c064803d033e05d47b99015205600cc103812506de0db41469067005a2002092d06b024a41941b593851d56419c1e0855720de17ec5e887a11886116c61f4125806600b402487710ef649e43f8815509e621e41c98eab20d1005601683930092358c3bd852f0fe2433419b84112975002600681d9002a002409281dd03d640f43dc8637173d0496006801503b241d40ef902b2886140c034906920e63dcc004834520ca0e6c0168ef5076a122c5cf9067202a2ddc7354009801a00540ec812503ba07ac81e94430a1601740e78e0d001206540d38217010a07ac70681dd207a057c127421782e60c840ddc0cd28a10496006801503b241d40ef902b2886140c034906920e6188400483e31c620e6c1ce9065273a41c2004c00d002a00f40ec863d181600240ee81eb207a510c02e81cf0a160d3409281a7045d0496706828106410026605800d002a415431e803d03b241cc7b9907520d600240cc81df205601a402e81cf20d20d341cb8243034e2cca004c015001a07648398f7320ea41ac83381df076a40ac004839e811307740f5903c802b00347a480152a0a0a34206812503ba40ec7b68525033200b45cf91370c36069c04483dd1cd63f648174089801a07747b68199121a1a3c044902e824b00347a480152a0a0a348398f73205614940cc802d188e2e7c80a861b024a0f747358fd920cd04960068f731e920054a82828d20e640ac62390150332103448681bb011315b4078400f801e40c200acf49001a00f40ec8217010a0f8c0ca8263034e052c028801503ba40ec7b68311205e049429f9385206e17d420885b329561c8481a8e67087e1fdc40c949d0112409a092c03d042e06540d3831106e9005610b81d9032a069c0a5805102ea0f6412083e304c602147a4800d007a41cc7b9902b20d204941928057065e419c00a90650a7e4e1483785f5082216cca55872120da399c21f87f7103252748218089811a0a0412a4015806a149401683f11cae012421e84110ee2005404483ed266e41b2197c19505fe00f210bc02103b2085c197837885c314042868692842f3d24486800d042e077481d8629181607642fd9329044a0b846104217801a00840ec821706624194197c32f0fad085e7a4890d001a41cc31481d90bf638c419890650a7e4e142fa821717a216d480c822518820f3462a43d79e92003411783d7048208b42ab81dd205e0ebc8184557a0d20ebc833439f80d241a2116c22d15dd0a3683281dd205900ae0198553033200b42928e96801b00f40ec81e703b607a4006839f051a449c76980690f72510c8e7850b0a0616fc0ac8d8f0b4643b40ba8fcd006600ac93f91bd0a661802015c1e703d2475c7e680330056076c89381d92886142c03491cf1da601243b89297001e03c48e2428d873e00340ed81e7007a3d24a8291190aae067c7ca90cf173e18cc2cb890d051a17222abc00d226d0e7e0f381e90aae47a41cf8fcd001a00ac2939467173e44dc30d83dd034e39ac7ec91c48aaf076c0f38f49224a0034a82839f1f2a149c0c68b19173e44dc30d83dd034e39ac7ec911a873f00341cf8f490c7a2e7a1cfc00d007a44dc0d382ff073d13ee873816f04b251421dfc2a31b790e7e0ed81e7121a44947ca86c7223500360f481db03ce00f40ec800d032a05d41cf819f0b2616642cd836f06da0efc7a494431f9a46f48ef8513175e14cc72b841108461a248f643bfa24e3e5486791192242098c01985331cae1044211868922510e7e006819502ea07a40f3803d034e0e7c7a48fcd23d200ac29383111fda47121cfc19502ea076c0f391251f2a149c01583111fda446a188c2ff032b0f8c117400d83d2079c01e81d9001a0c440ba819f0b320e7c0348f49239e3f348eb90ed005600cc02487710ef64a5c3f8800f238a0dac0ca91bc873f07a40ed81e703b2449c4868f95219e00ac01980490ee21dec94b87f1073e4464755836b223a003c88d439f9e4a0e4c755911c862300340ec822f0b2a032489d83111e9218e2188c57f0b2a07a40ed81e7224e24347ca802b03164e54867803300921dc494b828d22320dac796911b0482003c88e428d831600ac01980490ef61fc429983bf1a6e3c942088667073e44a4a5a9122801b07a40ed81e7007a076414681a7181600348938fcd23ae47a402e86c7039e47141a6824385024fda006c1a702ea076c0f3803d1e9224348928f950a4e00ac363911b27ee09c4140910d0aae1d9c18887af0f1a13ec00682428aaf0984894927d06f10cc61988378851b076c0f3822f0c3618f47a4890d224a3e540c6852700561b1c88d8cab219e00cc2a98e96832b0e4c792403d83b215dc0ca828d00d200f42f090691ee63d2483a85d90aae068c2e9927f20ca0e6c30f83c51cd62f3c833461f807a2e7a2e9c5570346076414687b90bc215dc0349069007a41ac80c8e6b0ba6419a30ec2251845178601e81d9051a01a42bb819503d23d247e691cf0bb244dc0d185e124fe46f42998b9f078a) (q (ReplayFast.packedGroup 6 0x360ec8009001a0894116c3190459032e18c821b250600e4065422da1ae0ec2113c07f0b9d08960ec800900ba01c410fc20501be03bc0f54217974a0dd20bec60d040a037c18c86230239032e0d7817080971bb425b4049984e1a9c25b400d83b2003402580492761012e006800903b201e4065804b02fa0c22025c30500964c32065c1d9040a037c00480cb062508460fb9336839b0c2418984fd1b19072e35486a5096d05f610280df0632072c163817c82af081406f86150c221a040bf415594c23214640897d18ed012e2818b3c801b00340d681d905620322015c6c90239003600493b1034e056c0d6807903b2081406f8319017a0e0408c82c706110026006800903b20502006c02b03b2002493b85030422510c29d81ef250a05d40068021173e186c5bb80bb0c3a46ac74687c5009639ac0e6815502ae077c8e2402b83b2002493b85030422510c29d81ef250a066c015421183b2002493b800700b2140c01087932762056c59e802901a207ae18c84bd0929045608a808683d3021c08a80f083bb07740f491eb0d7247720f4c6b70d7647820f3c7470c6d077e01685251fb1054e01683b4801b00240ec814102a6003400481d91d1a49da0eed18523021ad48bf415383b2002494281a1001a49dc0f78503000e054c3c99442833b06841bc4153801a00ae0ce815302ae055401581cda24a077c8f4419d83ba07ac86891411f3e00ac89841579f9a077c7ca4155a232077c8de402b97e6089c0154153a19e077c87640bb8c6e001c06485190cee1b42025c1df22320e6c88e400d801207640ce81d90042012c00683d9001202140a992850175054e02f838d00e2142c9628088817700341f1804b02aa02141ec8157029601440ec8153019e12ec08c81cd0176076e9be8374839b012c9fb8374824b2e4409291b482af00240ec8157033b06740a14157801207640a0800d010a012c004819b02a6055c03580eb02960144010817d897a04620abc1d928a215cc18d87d282a707bc00440898296014408c80b30641012e0ec8009001a4a140a5805100924ec402583748093001c93b400d801207649428378801301240ab81d9001201e4044821f000e0d142dc80c90e724dcc006817d040a38f40ba81a703461b3439387c51ee641d480a906920ca0e6c0a94089801a0764004831900f2085c04441bb85ee0bd454c404980920f8c0ab408982fa022425c4049801200840ec81db009201e449a89d5043e021c0e6873f000e032430a927f0d9e1a041a34153805a00cc0dd404982a600240ed93d502fa08140ec8079043e03242fb8413009207ac7b99065202a41a4019818114f101268438f83204a00cc0c0802d17e6012486487710b3649e43d190ff18b642b20edc00900f205f418c81d902a6076c83a81df042e40aa0edc153001201e40be831903b207740f58217207906ee0248d630ee213cc782417d801207640f381db03d20034893817d042243b40bb8079044a01e410f861500ba3acc87693d506320814299802f1f9a00cc6b180490ee220ec93c91cf21fe0e4c8e291d706da06ea112c75d237905f60f481e7001a002410281d923d208448768079043e032435793fb24f221240be421183d2079c0ed800d224e00240ec82110632085e12781958dc6123a006c15300124dcc0ec800d00ba1da440f8009001a084418c848f049d04965c8812482af4adc0044153801201e400685b703b2054c445821e82a7003400480790632054c0ad824e82a700343b4800900f216dc18c81d90bf617d42808153020e4164144933882a701740ec825900e104968e98399238d01a60c6818b1f9500f62ce80158c46054a007c1592659003600493ab0012076448b888b2761002609280150012003401e81d9001e06540ee81eb207a383403487b9288601740e785bf02b20f1410b850b0a06168c7c1802d1b1e409401981750a2638340248771252e04ec0dd909502ae1d94138843d0d5906eea6981bb00a9085e7509086832b00340078015001200f40ec8ded20ea077c81580690f72510c834850b0a0616fc0ac85a31b1e05d480a8f73006629e47509064801f049400a8009001a00f40ec86331e925414486828d081a06540ee8c0b1eda00b489b8175033e1604808803300921dc494b8217172601ac68c80f1297e003c8174217804215ea0cac00d002a54142068f49051a00240928633007a40ac7b9802d226e05d40cf8581202a00cc10380490ee249e487f80f120cd04965cf8015802a00241f181d90b2a032431c801507c600242cc800d1e922434092815f078a08b40ca81dd1eda40448188181075e40bc1b5828d072608945764195802a00242cc83e3024a057c1e2822d1e9224340068f73205640540c0820715da41a41c9906506d6155a0afd19b0481049600a83e31e9224340048599277232ac01c83d6802b0024006803d03b208bc0ba819f0b3604940af81dd03d63e0c81e90251c1a01a4a21805d039e00cc8508513002a0dbc1b68085210e42fc84a8155005a172c02487710ef64a5c3f887650472331421e90b7219a07dc2149336802b3e0c8128033004242b442f8c0b069a0054843836b0c2615aa0afc125001200340ec907503be40ac034906902be0dbc832839b02a9057e006812520ea077c81581d900d241a4835839702a90496006822f0012) (ReplayFast.packedGroup 6 0x1cdc02444138c460a14389811c878b123c25d90d70e5901ae0358028865300247c781771efd0a2e00380110c75002e0958b5d275618341458917272e49bc194800a84b30f1466092ac83ab1404281866920b209640ea4403a75601e49b9866920b209647b143fb947e0bc45ba427b8d2e1f1c43b827b04be1b021f6c7570cce1e7c20143eb97622edc22e8bba86c72ef417c8a3e851b1cdc146417b82f60d8c5f7845917b90d8e1f6845717c105ee5ec83eb17a9035618b80d481d701446da817b1bd901562ca857d06c6056402a80eb03910aa695c84d8830b13ac189417980a20fec0c281791b410a7e154829f17310fee0288db102f637a21f8c051035d0fb622e83eb88b62f4a1eace7307a90f5e88a8bb687ab32aca36835e87831b2c17e43b58e462eb21d7c7010b8d0e7e5948b23095228920c9cfc12376064c832439d82161212167d0711f92064c8f14255859e026412a4397862e02cc014811901320a521cac029297e01321c8cb2915d62c3c58e8afd16262c8c58f87510c0a49ea1c2c37906370c6c9c243838702354c6a1849715450e06557838486630d341988b3086f712ac517434d869a289c24f8a2a869b128c1bd43319696126c517408b95fe2bec5808b0715ca022c582432b99ee0cac67f432f8722394425b432b88b633ea194c62305f907b6010867d0e4d07860f08f82807f00fc058836683c307847cf41e383c63db40f28f7283c7078c0f68f94864b0e5c19241e183c23f32192c3af07aa1ffc1c1431b814603e2188c49527290c2e895907d03c647e2152d01d208e423485790a5082e0a92182c5450d9d0bde0428805049d061e8768fcd030e47a2163c2d102390b0e2e38e6b1d490536801925d217e05349114265964e2c6c5948723164508be2af86ac845b111c141416182c2087e2f285eb099e08920f9d47b0da9073633e817e834b00ec194414f94c2129c63f40c999ee340463a8cff014e33ea006c5350bf1002e0ea8d9d0ac619a2004c18b03024082003c1a5052e0764006814f00120734117807900161b3415782f7000e18440f980870bee08b41e5805d043e0c4c48580c90bea2d8a064c00905ba2e22005c3190192167c54093b1167a158c2f18265058e0b0c00541cd801a0c1431992b7001203cc0a783051e92003431686330a6a07642aa80091eb60732182c1a5029e003400481d9060a0c6403c93ab0c1a0dfc02e82f7058e075414583e31c990c160a7800d0b5a07640a780c90af10bde18c93b104ca056205aceaf016a327217ad19106e10b869ae946c834b053c006800903b20b840d285630bbe02fa0d2c555034a3b440f541f3800e07ca170c14f03b2155411782e107c60bbe043807700ea17542e78f5e85c3053c89b41cd98160c2418a81cc857b17cc04342a38a5e14cc5d490cc829f00240ec814f017a03cc184831501f1053e0a7800d0012076407983eb0346052c02882a302b601e4127808d276200a439f80070192169c184805b26261b4a151c009001a0fac0d1856305450ab62b183208547175c2e680be82770e6491a40c7818e0472025c315023a04ec025428d8b861a62142c6230d9d09c618a8308839f1bcc97c40f9844601c2077c333285d0336303868107f5022619c9336801b033404481e70c7a0a34004806b01de08e400681290979003600680cd051a0224035800901de18f40f382390f86069c09584bc8113033404482bd019a0a3468c8241001203e421093b503b203bc08a885f05de0224a42800d03de1554170816f187a073c38f83050c761f5c1fd80a8839f0764156408980120a34077800d1e9207bc03580cd03b2069c0d6812b02960144247802904e2021411c8089050a073c6de427182960144095800d0012076421082e1064209c41d3830a851b033414682a30c7a0af61f1800d226d0ab631d8e8312410a8e004828d019a076418985550bd60a8c34982bd0fad0a8e0068564839b0c4c18481cd0bca072c151428d83b200240669451051a18dc003930d06120334006800903b2069c0d682f5050e0ab418980c905450bd61108636851b0764a28800d001207bc0d381ad02960144189871904e216aa08bc32b022d0a2605882230b9e02920b5c48f02d50a0e11c822301b5073e0a580510e32435c0e742718012076413840cd801a03345cf42718e320a220e7c1af06410336006822f001207641388129050606ac0a5805121ae4c347758501019a01ac19080b305e903360ec827100123bac00690d7045e0a0c0d5814b00a203340e783091b1a332417a4283819a00241388da50252003411781d903364c340f78eeb0a020a3418b90d7050601ac18280f9233602cc9a882ef04720a541b992d9255e0d9a141c00903b209c486b828d062e3bac06681cf0612363414182f584720de2146c27100124c3428280cd039e076486b80f306123d6c1288d8c819b0764004827106263bac035830b019a1dbc0948379097a08e2138c00901e6003411781ad0556003411781a704e2052c028800903b20c2437494510b550a260a58051050e0ab4064811c84e300240ec8d9484871c6c08e41cf83b20034117800900ba297ca2181cf0a16140c163930d034e06b415583208473021408c423187c213ba112c1cb023900360068225040a037c00481d927621ce400380c90b4e0af418582490939))))) (q (q (q (ReplayFast.packedGroup 6 0x2c2f7863719e20acc303860903d903ee36286370c0e0732078c489007606cc02a40e18eae038405d8a7d153203ec53940cd952e34cc3bf8cde8177320c3ab80e114c102a66808cd70efe2a22045c06503ad015626f8ab30175002600482b2803f137c5f140098012007c2ca804f81be08a4472401f80420b74094812b052e30f4480801107961c8c4744011a7b6002a004c2970016004436685890afa1b2c68c816f001218c4319804b061a021493f806d097a4a54101941f2546013c2e780a1003e0c640f587070239007ea0f86cb0afa165426f932b00860d7c02a943316ca0d44206803b003d013e26f84cb05f60c641a8840d073a0d3400fce8b011500260b78d190afa16242ca84df001611c4043885f18160454078801f003201e40bd8ea1009e4a542e782770126132c2fe845f09ba012c01d80a902461c340049303061d004600880a7a68e18dc9cd817e8023033400886370c0e079ca3d86c500161b3c340808500da12f42354011819a0a5c008402394c20be464240118016179c2f686230c5e17141f183dd0796137c142865b02de0214036820103f20904a8284bd275649b42228f8d014e10dc00886d9023a0b541a88390802305e401187730021008e01d811f004608a4619401183120394034819300220e64834418981ca0b3a0bcc4df023e0e44a78803b00462c3451a8b671669029e26f8dfd014a132c23586490cc2014c01d80a682df01bc00540cd89be0a5c00580cd1a324e5c31e84210c7605e42f68519252a2b7c6058c3d040207e416c839082c3478c83890d9238502ee41784a109462aa2053c0511b9a3d4c6238e64813b062c8614027860a4a52011c751004e13a2008cb1b0452308a005c00b0bae001c00881890865002e00580070022027460180070046002c3508d4b15a10276005800700222b3414c8aca8023001c008809d0b32029c1f285d7176e001c008809d0b32008c0c480a707ca0aa41e5856f17762e2c12d93570785029e011809d04960bba04ec00b000e029c003800b15a2002c0c4800715c2008c46880110ade0f7c95c8087279a2b7456c8075096a116c2e78a1f15960fb456b4011813a001c0b7802329de06ac0d6819507ca06241f182a90796052c5dd8bb707ae096c3ac8835002202ec0b08b8b04f62dd204ec00702de008c0d6809d032b53dc31e41898016001c0c485970b2a2b420c4c023041605ba0bcd3970c760514110416f8016001c053828a82874f34a69414187f60f5a011c007052e050c01183e307960f9415582b1028105860a5805102560582024c0490239050e003800b014e008e011814b00a205140a1819f0556021c21080790b55050e01181430ac6178c0bd4143800e002c0a18ad0828b052c0288c0b091d038e0a58051272a4ee421081ae80470a5c005800700460f2c1f183e501c62b44155814197762dd45db8b8b175a1a5c0a240e385622b42011d47f0046001c5db80e300460aac0a082971a32001c5dd8b7517161a5c5d690ab028b1ea45b38bb1014628fa071c0230016001c56840238286166401181430afe0504005800711a20acc00880e28287217c08a83850c79050600580070562234456880d58b2a0332053c3e315a1008e14b8007004602761e583e307ca2edc5de89150769008e0a18297000e027405382ab0b3251fc2b78bb717762e2c5de8b750eb21a5c3328a7f0045029e0a1800b000e2b8c1598ae115a2001c0058acb11a24dcc1ef93cd15ba029c06a8ad8813b027469e81a6813b050c005800715960acc568800b000e2b8c31e85c508424dcc1ef8f49013a302c56e8313023e0b640a04143852e002c003947f05622b745658ae305e6050c14585950b12001c0058add15c6050c569825921561c8a0a1c00b000e0f2c3918ad2819b18ec304863d019a24fa071c317043e18e204ec00b000e346456a88d126e6217c31e84210f4e021c7a48241052a17cc5698237074e027456794a505d62b6c07193bd109505065718add143e2b3c3a99462801b188c68e400b82ea0504006814302f2002c2b186e30bbe123c24a816e801700340ba81410286002c003807122ae0a7a038c1891ee20604809400d8282002c0ba800d0296158c2f1805100e20a1c0a2935d18de39349b3853702f618c408e8195275601e41bf805d09c106560a580510ac64ee403b848f09f651441e2889882f7052c0288c0b062105161f18bf9010d01c60958141001605d46cc932b002e006403b93ab057a0f8c03881d526b9003600393731fe6065418b80af028205d40a1800d0e7e0a540978144801b0f8c0068638828b088c1f18c0b279a0f7c00580070246173c1d9817a801b0f8c0a0857f279a05d40ca80af062e346418d8555043e003420086ab0d8505060ba8141028a052c0288195015e0a1c15793ab0c1a12549c682c70ed10abe0ca80af028a05d4655845d028a052c02883e325b60c6c1b94195801605d41594171800e0042005c17508ae002c2be85df017e05d422b800b0296014415781951b31002e0ba800b0283050409c400b88ae05d4157800b0c1a3192005c2af0c6e002c0ba84572756245c59e81710d3a0efa0b8c17108065142005c17508ae0abc00583e308bb001c7f9418982ee062c0c48f8688b3184c2e74457828a001c9b985951fe505160038c3d02ea05142a085dc8853) (ReplayFast.packedGroup 6 0x5846bd82f118d905866bd8a82809f013c0228b39023612b464d4123985a08a4591405582361b72027c22918b1011652b8229145d0026005804f00aa17bc09181610b1a067c0d081af010a002401082030cf201149a7872b1d8610dc6484009a8fe013c02a800b0bde05840cf882b1d4206bc04281a10012001c30d81f503be26f4022410f952634ac66d875902190156027947f00120a5c00580550b3201bc07dcd2d19f62a4c6698b39095a31c40734055809e51fc0048297001603ec010816f00da12f4087882b0c7a079c02a8238821f013c005816f056251fc00482970b8a07fc0fc93ab046e34b463f8d2b0cca073207dd47f00120a5c005801107c608d40f3806f010a04cc02ac0c100aa31fa06ac26d00ab34b4549875315e9013e005805501aa062406a800b00aa51fc00480070c360acc2ca857d0d961b342c481f503f63a84027863103be074410f801481ab002c02a85ef00120acc11080fa80ab00240058055021e05bc036933b01aa18cc04286311c4205f415941d596622d4c12c8a2e82fb002c010806d267605bca3f857d0d9616240ea8319038a07ac0be808d0e0d035602a810f00424cec00480871816045403c816b0566035413d410fa8fe0024005810f025604a450a88f513a201bc46084ad0652131c147830c821f015411a8009001605bc03681f503f64eac995876f04b609ec318810e84f705bca3f800b08e202842658d0f19f62a4c59184ab0651096e25e805507c6162c2bf93cd0a96302c2e783b3068e0bd211ac2010015043e15983c10619029e1148c3880ab043c96d80a700aa521c31b817f05650156087863d001601b402a8021097a079c11c8b7700de51fc0048203254608d43068c65069630f406c8b3116a628bc263825985f2033a11ac637021f0154005806f28fe00242f385ed268e07e468c8241021e0f8c11a41df86a2077a11ac2b30b8a008414b82850cb60732087d3ab0042002c2108c0b022a11c416c816b01420d4c0878c3d270a04945984055801601b4037947f001207d40fd8201275618f45bb8cf103ce4b6c02a8085097a023417d86370a863194309844d064e10bc21885491129029e05382b2844351fc0948054843f037c11488f483ab00842ca82fd1cb616fc08e8351164507366968a9319f612b42204055825630f447a40098012002c02a85ef00da20ac2668297024605840cf81a1035e02140ea8021097a19e4022934f0e86001422484510399075600585ef10563a840d783cb024605d4003861b05ba07d40ef81d522290116005806d097a011408c41df80a2014c2068e850a6641443b187911b521ecc11a41afa6e6002c09180e914dd0586005806d0bde35dc67881e7010a0584010934f0e5612f421b846a82c3002c6bb80850bde18dc9c681e700de0c0c0fd81a7025608842c8801908d60a0c42284470d061462091c5ef1ac2165c091871102fd048e2cb80fa81e311d426340cd82c23f2202ac05500420024005812300de01b40ef882b097a34640788085019a06840cd81f1027e51ec67881e708d6173c3098327010a023401083f928660d7425b868d03234a7c14140cd80120154091800b00de01b40ef80f1010a0f2c01084bd1a3220ac14b8007019a001408c8045034e39ac105911501b20392066c00b0012077c68c805504064a8c091806f00da03c401084bd1056137c14b8007019a067c7508045039a07543a1873d00a2014c2068b6527a614cc01d87631b9903360058085079601b401084bd1a3220ac03784df28f6079c0d381191cd60304a0d826d019a06bc070c2f1151e116c54b40cd89be09b407080c989be09b406480cd094a0642078cd19004220ac26f800b0c7a13540d081b301e24a8c101420b89be082a0efc00b00de048c02a8021001205d414b861b0bce07fc0fc93ab046e541468c91ab043e03c41e58633034e4fdc0ef911529e20392078c4df057a028407886870996496c9199205247e0e4c329421f801601b401084bd03fe07e49d582372a0a17b42f3806f09be087c1e58633010a18bc0d3814b27ee0144197823908d603bc13680c10b9e058c30b83390876122426394f101c30384066421f810e045415e827701260284343801f0bfa087a0efc4df098e00ec7ff92052442077c92c423787c616641bb93f7034d087e21493148417131c01d81eda4b242ec910813d1ffd03f65c480fd05f20b8c67041438796445202ac0090016080441581fb00de0b7414b80551a320c343b781af033e07540f680b10286011411c41ed89be445468489df094a03220eac82b0016346403684df036602140e680452519073626f902308f2007c25e845883673464043814300ee2f8c23c85ce835f002c036806f0c7a069c1e5812b097a08e40cac0d902f300ec5c4414390be152c0a1845280ab002c004820103f601bc16e82970b2e2caca4581a70796181c304817f02561a0402a8b8882470ac4004c00b001205e409181898566008431586cd269d05e6005806d00de00242f78297060607d49c582b3275605e42ca86cd0b12013c1e580850c6206240ca835111c9065601281590dce064e06d813283131b3436582dd052e18ac26d84891711013e005808714de01dc027854304ee24420bcc00b00de17bc6bb86370796319461e817911d2227c5b388d882f3002c2f780fa8247)) (q (ReplayFast.packedGroup 6 0x572053c60f070d026618c849480c3195412a404d8dd6013202ac14b07e1013e04d8bfc80970c641d840138a46004a022c2e90539009e2d88306801351fc004401582720bcc17c8a6a801709a412f904a80130024013937700120c5c005806f015e01142f780150c7a33c431b8085047211ac2dc808f016e0a0c0808303018d005600580450bde00240578027002a015402583e30afe013a02ac00b008a17bc00480af00de0c5c28085370202018404280550471018600580450bde0024057804f92fe029a022c009015e009c00a800b00c2179c2f681f904024eac01081cb052a32ac04c804507c60dda022c015001202bc030800b03f24eac01385e70bda080401081cb052a026402783af268e01bc5ed826d0152038402240998c6605ea030c04f001202bc005806f004e005418b80610c7a2ddc96d8cf1017e0f2c11c82c3052e03045ed826d01aa026407080a903e20b5406480fc815301a47b9819920e5026616e81950619018600480af00c20f8c043857f00f2029a030c009015e002c0138015062e012c29d8061040602a41ee808504720bdc31882c301320474811824f050e010a054c00b009e01b40d94061802a09bc00480af001601bc013831703ea07449d583dd010a08e41d783d5017e023c18685430596048a027c009015e0c5c00580e30472013c03085ef011e02a4678934f018f11a439540a98016013c0108009062e02bc0718239011e150c03085ef07c6009c00a8631009650dc0e44061809e00840048317015e038c11c808507c60f74005806f004e0b0c047854308d601842f385ed0c5e54140e580ef03fa07140788169018e10ea030c00b009e00840048317015e038c11c808f0a864c2414b80c107c60f2c0378027002a050ca3d8cf1052a059403081f105aa039405440618016013c0108009062e02bc0718239011e150c013814328f60a540b283dd07c639ac0378015000e0624022800701c6013c0a183dd07c60024057802728f60a54735800b0406008418b8239011e150c0b2806f04160364030863683133f1c8e091dd027a41ba0a1c00b009e00840048317015e038c11c808f0a86009c1f183dd05864c2404280150c62408c04c8123836a010a054c0a902450266025853b040631bc726802105a21bd40c4943701ad013e0048317015e038c042800b00de009c00a820103ea4eac0278303013251ec6788637052a16e45fb8019050611ac05bc447096610c423f40998016013c181820100120c5c05780e3047202141f1806f004e0054025853700ab023c116846a809f002c0fa93ab04020b740048317015e038c11c80c107c60f2c0378027002a02dca3d93cf052e050c02783af01322d145178b5116a61a5402a404f98ea013c58340b7801607d49d58009062e02bc071823907c60f740378027002a09bc98483af011e0f541868543059602dc0dac2870369038e00480af0016009c00a81d1004211c400c81d50bce17b40fc81cb2756038c14a41d5801202bc01380150c7a152c14a817b8ac605ea0e8c009015e009c00a800b040207d431e854b27560a540a293b88393062429b8100836b18c40fe41899c9a012c045853b040502ce7f8818b215102a603880a9094e129454c40a989ca298454c8733152d029e01380150012152c4834099809e029a038cc75015233ea025c2e10b45009e0c4804b00e2002418b86a1001601bc042806d025e02cc08c80990a86072400a802703ce02640da41c98c62072408e41b58d4254543674071809604bc00a8009062e002c057818907960f741f181b503a23e740f993a3048e01bc11c81fb0a864a5406080d90a0215149638101098e4c2414b8281016e0d7c95783e9046e01c40ea8b2f166a289c01d86f080e3131c0388045007608d2038c1a500e108de26380cf008a08dc0be4045808a04e211bcabd046b02ec1148a5c83e702bc18b823901322df494a41d183120024057804b062e002c0f9804b036a51ec0c483e307ba0024057812f002a0c5c00582390132150c129850d26120a049b980b7167e0d7a0dac18907c6012c00a8009001618c40e8853b26ba02140da41d1815e0c5c0e881f38472079e16282cd0405074605783171c3608e2025c009001604bc2f685e703960c5c0e8889b0122150c23881690c5e012a0e8c00b001201b409780b30bda179c0e582810312071618b862f074608e20c4c00b025e0244238404585f2011209ccac305e232e2038cfc90332478a00ac5d70011004614c8a508013002c0048011049601b430140118022002c004806d0272079c0c440118022002c03681d1001208dc51c401183a200442be858900e20c645aa860d038a0052038c1d12656002c0e88589252a1654036800900e208d20e8c00b002217bc004938d0c6e4b6c632806d1f7608d2008c00903e6002c036801103a208de1f1826f0c05088604c811880970474042800b00da01bc02586bd044107ce0f98011001616540368009046b23943014221897a087e046828283e7002c004806d03cf156c30141df873e2e2459141d1801228e20e2c00b038a4eaa008c011004204e6005806d0012180a008c00b00120b74100801103f64b6c1e5813904ca0024005820103e5073601085f2835f289417c8b288313236414c88dc82fb2bf45128b671645029e88a80a682df00cc2a9832c82c3) (q (ReplayFast.packedGroup 6 0x8d60268470842f0dc405a80c2829f06c40a741eb842e30f20cac15b005106360cc818d1efd05ce7eb83ef1efd040680380e3218502de3098542807300e45448cf5092e33e201cc0391a1a126c5464039892612ac5484015802a00e405b81011c124d1205bc71d268900e61008015032a00e45ef81730202197401c802100da12f40fc8015126a01e49d8801d016e2c2c2e781cb82ca0aca0b9c039004201b425e801509da02de11e846b010a4a9a01cc02100da12f403781ff002a06540ec81750556069c0a58051016e19740808023039605cc018801900724b4471482a7063a11ac20882530579072e0a58051256e056c0e540b783fe069c0a58051004201b40fc85f109da07ac25e809900f24ec40ad80d7016e1cfc39c85ff056e102432c41eb89da4d149d7871725a60bf20f1cd31045630ca0d7caf9071d06561f08378828b321463a84ad14c1047e35a8f84802b07e400a4091973606541e98bd6802b01bc14b81ff040202440a281a7187a005461781ae802b07fc0a28c3d034e0244100837906ea0f2c49a834903c6039400a94f10ebe00ec8cd811f09d220c440382c705e208920f1c20103fe07641e580bd010a0c3c08c80c115e2048c448875f09a1053e63a8c8118fe053c27f41458122078c32e829701f61d7c0f592b7272a051457b41eb817a052c02883cb07ce08e49c880c114ee134443f41e3840200841bc938102960144042808d0a85072e01080bd0472023c2a141b198d20b8c5304091836207fc14b81cb049206c40e585e90be2080401081ff029601440f58bdf05620aac9fb823508e2302c050809101260c84024850d17c6078c7144235840200840a5805107ce021404682fb0622150a0f1c68905b1072e2f485f1040200840ff837906ea0bfc0d38c3d126a0ef40368085097a2e040e580a508d602440478093062a1cf4206823d090e078c38e83311d15072e00685cf05660d5c18b81cb052a08d41f9892885ff0dd40f582ff195507ae9c881ea857b395c7b94249834e30f4617817d82fa2c6a0d8c1d903fe080418781b10bd20a5c12482bd014a0bec0478093010a018c13e84c3024a29da15ec201004201b40ff80a10b9e0af42f983cb07ce29dc18d81a7187a05f218dc5f1040200842f4800d00822f7c188c0e902c60f2436d80c71c490926100806d03b207fc1878379010a092417d430f80a21e246f687631b6909261ba85e90be200840ec8411001a02842e780eb02664e041ab81a70db60acc063824901b506c69c881eb126901861c08061036107ae100802100f201b40f58087011e0f9c9c08542860f0bfc0d34305987208ac6ad42fd834e0aac2d542f98db6133c32c42f79f9e47ac5fd91be82af055c15d9282844f0584673845b1aea338a03ec21900fa089a17ac31501c90b9e215931481d703ac17341af835e008c5f342df85be29f2179d36128de0344326424984924d82177c0770b9d094e57c82a715f2094a175ccd505650ba675a852f10d907f60fe892c85cf014c57c8dec85c3108c76b42cf804217c42678728854f41948a58261237d0a6e3299077042a46fa0c4c2cf20e22be48dc409b8312026a142c7290a0e1b3a0c4c29b0312109414241898536062490541b1870206c41c1416b9f1a4abc159404981620124228409b8c160a9c906841524a101861c1849309562aea024c7370e7e0122005c00b09a501560b6816b00c20152033c09b00cd097e7c2825f1edd009e013826683fb07f451e400b8016431c12e917685430a8416cc2d904be23ba16cd17304ba4302150d1e122a209848374285883647f20f1cafb05c6288a0efc6bd090d06be0d781de83c3133c39340118022320c1508c60802f005c06d41bb83760d8a05cc1e303c1020605c808106b1008e1428022859719ec34184b6858f28a41db8a20839f073c26342c38a720d02044c4c3011209f2128c09504a1017643982c28097012c02e42c3853e0dd202ec05d0012528451b8805017e02bc10e8a808193487421f923c80970174004930918a2012a04bc0f30191012e025809680bb04b405f805d09790abe5818c8308b62c1a154c75b01890a7e08e841f0d590a7600b80db091d0a66016804685271ba4a55428f859a036a145c67509ee19ba143c09109f90a161798b1082870bc40a1427b871e420212dc25b210506c60d88ab084df0f4c1e78c9684cb47ec130915a84b74834130915e84b3429420e90ae84ab29ac657870f1971091e123825384d209748b14247a112097c82241c58bd2071211bd0892102105c83f42358e260742116c5b519d508a606b84868443002404b81710f25025604a8220820729a45388a6514da040c531422583e62d22015c02b0d0108363218bea83e708cc0f941c990160722105cc87191e0f4464641fd84be09a482341f3845230220f3ccb5079a32620eaca2316022c241498b06805716fc2dd802a83a706f413341d1862e08920e4c82d023907162f884128247048c1198a30837b142c28185a0836b0f9c1e481b39d52415c7194195972a33ea0c4c419249d05ee1fe854e82bb2c6c1198cfc82872a2c549413996aa11ba091ca3104522962080c513182d03f6321820c81e3204c73b40ef84be06f2027c2cb009d00765aa801c81c7001c60c40e18a5a0b9a06ac4a70859032601086fa818f12cc0e940b796aa) (ReplayFast.packedGroup 6 0x7920f3c20b04de079a0e7c65d09ea073a0c3d04b20724314863820d0ee104f692e9003217e04f491140898112061a097c315025e0b1410dc5f30265085ea4f821702660196032828e842f51d4260850506890846313900c83ff424c913826122cd07de7d182611fc503f60ce81df0aa204f48259039218e03f484e41e5a1864984130917483bf459484882612449076e8b8925b04c242ea0ead1031ffe1d8c85d41d3a0061ad4807411f823e3df20e8c00709b1061e5358caf093632320bbd2e11eea05dc7c540ef830e03bc1cd8fc3033247320e7c54f001d03be0778fdd03324842077c0ef033245840e791ba81df3f6c7d08fc101de3e5a0e7d12f01de483a0dfc53d037d071e12382a6823b3f548408bcd21e9017608e805d053e08bc9c0804280bb08bc02e404d809a13f20e1d08920f241fc83d902d0aa213e20dfc2630d1106de0e7830c833b3dfc80482611f5906068028fab04c23df204ec09d200d00eea85819c801f003c01d8aa31586126455d410f85a6071c26b40f78302043a07ac02d01ed035609680f4801f035400740ef83ca03ba0cac12f0ad5064e0048a0e82df0024462415f8012275a0a8c00911f1050e39f828c821f18840b740f580ca1c1a06bc1db0355034e2118c2881a30aec2d392828197070c0ca40c7812a0932007cab7001d02d68a691d104c241a2044d527091a129c5344083945e28cc22d8a2c80ff1a8c98a407981ea0be202bc15116d50156132907c809b0c54126404781ae077a00fc30d062a007a01ec22b1801007e08c826b0239007621d8b5f081d0056682807f01060d82001c06f0402005400182670b6614d45b581d9003e074c0dc81a10039009e7ee82611f41000e00a85350006007c0444003856201b41008021003e00540d081750bd2000c29a81d90b3a15c428685610abe14d49a293e309da124438e83f3080e0144029840d000a2be42998763177d007e2fb8003802a14d40ec800303fe0804037826716d616cc00f81b9003b1b3400e8158803f000c32e806f040207fc00a81d9003e005400182670b6614d46ee806f00da080401081f903fe07640ba819f0b360eb40138c0b08e24ffc1a980e5024a2d7c14d4027804212f4042836d003a184c2e7846a803f4664013801d80a60bd400282e101d5003e6af849b1b25000e0378003040200840fc801f002a003c36686cb0e520544142866304362f7a007c201004201b497e932d0b4a12f42b0855f0c260dc404283970565000e0fc801f002a1c5c00185a517ca0c040658bde80071c5c38e84890402008403681f903fe007c2f486f7002a14d42b781d90b8a003c15a8315007a51bc16a94f105ae4d4c605822d05025264964865709861b6c357805507b200c4208863f040a0074001831f008e41940c58fc08007013402380d1000640b483f907b20f2015c03c81b6800709a460d828b0006031c58c4047808e02d4174852f000600b43358f6d018f21a43d281b6808f00bc79d82e90fe21fb43bd8823008e11847fe843f1fc50136026908103163f52026c04d018e3df4860802d05d1031e134818b200901361f78c2b1ef900760ea801d009a031c8df90651f8214c47b2404d83ee46da00ec01d018e0344134902d20fe41ec026907881a3480c8f8913323ea013627880570b5e01340df40c795f202d4174852f005a19ac7bc87ab1ed902d685c9097186a01e6278804d904a1eb200ec1f70492482c1349080801f17a400e800f0aba4992007c717040200842f4853503a24cac026811505ae003a026c20100421c5c29a85e903a21c7403683d906da090424882b30d9605642c1949f009a10ac32c401d8e2e0804010806d03f217a429a831900f24ec449a82d7003a1cfc2f18217016a031c10f40b5863211aa044cbe505221e4c5ef401f802a067c00f803d8606138c18a85e90a6a07e40369329126a041c0848c0b01a2150c107861306da0ef401e401f80de00540d0819f02ea0764044801f040201b401080d30ae235e405a85610abe302c42f8115078e184c1208543274a050c010827916be043a0a1c5350e260e22087c06117c6476c91992052176064c0a185c081a71b342c282ce816b0f9c0428201004201b400a85711af215841e48e25016a4aa42af85610a1a0214036827901a60ffc2a180ad041d034e5f18005042102d608380d3041d007e04480150a6a1c5c00f81150169007e00a80890e3a1c5c0368489034205d40ec8297010a0ac429a8d79071215842af811100a2014c206820f01262be4299810f08aa10443b1801f046902d615883888113022400a8587033e14d40af8371022a080401086db03f224d403685e92336186419980f5016a0d9c00c847082bf022400a85870402008436d8535099e067c0fc8935034217a41ec808506da18640af82cb059d09260fb920b21023f5429887ae83ef2be42368f7c82bf057c056861282bf0804010806d03b2150c1ca806102be01440298e050e6237320afc33303ee025407a86588113057c0444235a00a10747fc4193a1fa429c7f7873123ed022600a85870402008436d8535099e067c0fc893500da06840ba85e903b208d41b8849107b218640268411011202360298af9081902260638085011a064a026c4c3009a0e5430981070222022211ac0150b0e080401086db06da08d426180a108e1)))) (q (q (ReplayFast.packedGroup 6 0x284084820f01fe302c0ba81fb03b2002c20880090ec216742e7851f0a0a14dc01886131ece00bc18680db09da12cc373847f07ee019c05385cb065601d2033c26d00d100be0368009006e1d842e78031181603fc0fa89350ade05d40fd81d905ba002c20882b50606036403383db00e610f49a28489085600bc0408e571f063de41cd8a76805f0024017810301ce4afc3ee8b3901e1020683f907b205a411498794a3293900be04e837d005e1e343ca88130ef21fbc5ac81450cbe3f9ca4e8fa480d3075403485cb1efa02ac8404069826e1e543bc8b591faa03741d2813a80cf0f9c040801c806f05d405081f503f601b40ec800b034e04ac0a585cf08e20144018848f2702056c0b1804101fe019c18682b501b201a41ed838b006e10dc9a240378016205420880091c524d142158a77014e00dc72b90631f05029e57c809c80eb09ec0d78e571ef901a618680d901820f2c0ba800b001206dc0078069075a444c07485d080d310ec1f4806901760952033c0a108e201b4005800909da0c0c1f380db0966019c21880a70595019e004843b166e019c2e8405b80b6042403a807704ee173c096818480b739fc02d8271026502ae0168e6d067902762a68026812b015419a8bb90fd63fd47bd8f9925960382045c27b17720602039c3652046069a02bc05705ce1cb2026c2511486013200ec4c7003900a6050805700ca0acc17584c500520b3496c84b300e5005e181867f1a3a08f42238569002e04ca03ccdad1bb20afc6d040659a3a015e39b9413086e1c9a01bc1c32109002e051800a80530c5c262809500c9002e00592850051002e00580bf015a02ac08380090a86145c284834510be466c93f83e1273a46ac2178481002500a6005804b001602fc42f927f0359002e0518439001202f40508435085e002c27780871816045403a807700f617cc0ca812b0a2e14240948021235612041a280f903b20804009836b252200a402b8329001200dc0f380c912dd015e06f80438456139a01bc129025604b40ce81df006a00dc15290c5207242741048324806f1534045852d24c500a6014808903ce48fa014c1290a3a076c10484e68027008416e81290256069c61e88f502a2227c3d180368017028405e801306d200a4010800b250a385c05b400b814200a401085f300260da41b78435067e02f421c800900f204cc11180f9001606540218281283e0b341018057050d022e298854c80f301449b6823c8017028401480210be6004c1b4836f233610d4118833f079610bc05e8439001204cc11180f90182173c0ec80430116002c0f680790226063404e4079801600c4010800902ea0ac40b18c83020209040fc80790a9e0644631408b80420024045850b02c6059c2b3816901aa1cb4710800f28ea396a06ac009039e0714159408b81161cb4710800f01aa4a8c23f408b804201e40e7402980260da405080bd1dd600a4042949f025e088ca0f81950502010a014c01306d20dbc21a8231067e0f2c05080bd08720024042808b047a04cc11180f9018200a40898c3d0256173c61e81f5001207cc0ab81ca82272c1c57f8b0914aa288a014c0f9005207d400480e3033a06640f2402984460f2c0898031005223d40a8889f14aa23a2089c0f9040207d40ec800900d2038e03880cd01a3048c44884a715e103365aa93b101a218542dc817a8117028421a842f002608c48cd836f06d20cfc05e8439082205d415881a70256052c028822301f2173c0ec82010062058c0668c830116040404494750a9e0c348d586f70b52044c0bf811f01c614c4806411f82fe432429490ca8227047c089900d20163e0416485470ce5044e00081350eee413408990ca823f1ad409e82c91fc6047c0e983230aa20484a3284428203053435a8100829b40248638bc324c503c6606822b1979022e0f6814d01122f24a3a854f061a46ac37b85a9011642f40719000819b08040fa81d900d201c423294750a9e0c348d586f70b52033407884f302fe08440ff80010ee24a5c1a7843f24aa14a4929417f8a4e148c29090cc81e305fc10880011eca1dc482680f1216905fe09e81f7028a18842ed93ef1d1d05167d88f8304c2403a09ec0011eca1dc43ba929725961be484a8e67216d033609e8bc9011608447b290bc811718842ed885910aa1de494380011d1e3f7a038c2830606003a034c19d03ca077c0008275064615440c34037855223ca009c42f086a028405e9505041600842f98f9d0026527c10b820301f1004e050820b00420d1428185011f3a49fc2f98439086a5414396842f017a069411e8133044603e471085cf002601a4948814503b200240f6934503b209b401b817f019a03949e4822480d30104045832915f9004e1a285030a023e7493f872d07960a84005808b268a002c396800f073e51d4072807100d2519c833906d20ee004c839408b8012010410683e7001e4f54a3a808a834b028401085f3017a069c0a580510266088c07c8e210196022ca3a81a5001238a20d2c72d00164d140d2420baa0a10d421780bd087249fc77583450a02140c2828509041608f407c81f500124d1410fc3e727222f7a106c3db02d60d7a105c085017a175c15881a70296014409982230b9e056c02092910d5a4d14042800904160f9a0fbc1f71eed082e07483c9222611f426d40fd81fa) (q (ReplayFast.packedGroup 6 0x16e36686cb26560704109829d02b211ec23a843a80830064008800d004201b405085cf006217cc004800b0c06000c25e81d9008207c402d82b300ca008a02dc815082203ac08c805901522c6c512805d086e062406784a7095a3aa459193fd1651010600c801100da003401080a10012002c30180030406015c0a3804080af055c1594041801a0024010801900fa2f7a00cc01100da003401085cf014211c4004800b0c06000c25e82b1008204fc0f8819b00fa015c21b8431009e00641f384ed00460eb41c6805a8033184c01083b90032016c39e872b0045015e008806d001a00842e784bd0c0601040cd8613027e028423880090016000c02b802309da0f9c1ad804280cf0eac9034057802201b400680210b9e12f430180410336184c0f8807d089e04fc15881750062028423880090016000c14b841105ee019c276805680cf38a40f186651589015e1e5800907ce0ee41ad805b0912010c5c480fa808700840f04041801a0084008806d0c060ac40ba85cf006202842f980090016000c14b84bd03b21044101808d0232016402081b905da083c25b851f0a6e017401184ed00ae071c02a804280bb017457c80551ee50106004800b004201b43018003040605d42e78031014211c42f981d90822069c40a8041019606cc033843700b6008c27686830cf60f9c0cb81b480b7002402d4067801238a402fc253038e01540218f7280bb3f04832809d11f9016e0678a7680b30b3406340579c5207040a740198032184c1ad82830772153a027c2f326221a12025c72d26c212cc1414035a3763f0487080f7223100460068021001600d495c93092942012c30180112336015c06b4011801a00d4a508a37100a093c027803529424c24025800d0042180c02f800b0022015e79f81a3055a05c402c4011809606b40f781490dae07740088b6f19fd013e5c98293037500d60068021006a217c043811504460bba021c25f04ba09a47d9403f95fa2c8c51280378ebe2bd201ac00b006a00dca28889d044100de01a8009000e24c201ac085001a00840058411056200dc79f81ef029249dc0cd8501006a466c1ba8f5b28a21b8c01f83670512109c02b805305ea36d407a8ece806b05240f78009006a02c402b8042806b07bc1e58297001202f401a84ed0087008c2338ed301f100d60e88034806f05d40058411017a03e4029840d000e2be201ac007028100360068009006a01b4301824b027100d61848315062600340058805146e4c2412781850ed60944936843b0ca205c4121400d801600240068003017a095c07c4033969e09fc517400f9fee3dec1308fa6801b028402d81fb03b20024007800d006a0d4401940358142002c2088009011a00ce09981390be5007e05e8099002f00245ef4013811a239410d400d801e0acc05080bd00b607d40fd806d00160024084810b181603fc00685f7233601a400981eb0d961b34107858f06da072400f85cb002e08cc647401783ea07ec2088017006600b419b87f10ef60a64018821d182100ce0fa81fb04b605dc03880cd2655007e0fd81eb03ea0764208801f07de05dc975932b113a0334018807108ee05ca00fc18b002f07d40fd800901c60672009c06d03ea02842fb80692336302c1e5810b0212030405e81fb03b20a5c00584110012044c00986cb0d9a083c2c7836d0392005c2e58b33144e2cc43ad8af4802f2be401a80668027466c2fb8c0b0216042405080bd03ea07ec03681d900161044004881502ae0dd400b830d01b2004c038838b0b9e00c400f85cb1121007e57c854d1fad003607f805b1816042400782b30d5e028405e81f503f601b40ec82dd001610440048037001a06f436586cd041e168428f85090b9e00c401984df09da0f6c9a284af061a007c8d5842b056a0ae4226820502aa010c02780551f063de41cd815c80ab0a640168e74809f41fc83c9081087e0202021c0431e761f9c3f887ed0f4a1dec411829908c6400c7d48f9a8087062c013400d82120acc61e8157025605b463285010a161a74006801e806f0304007829700122bf4512827f164900ce15986cd001206f407f8c0b02160f9c034939108764cac0278613005f0ef40ac400f814202f402d81f503f6076414b800b082200240ba82b1006e067c007802f23360234099823900ee09dc2f983710a2e146c06f82c100c600cc21b843127321c5427784830606010c02a8af923f23f4454290f080ab40cc103901c80870824273807480670b7400584110012010c244842b262a1cdc95382db090e06dc02e86f700ea4b7c02a809515f23f9480e803300e501d6104827302de064c3af810c80e74b7c72b8f7a8087104400484ef08760fdc02e804315f2172c4e888b702be273c4e5875f07a20312021c0df0086096a02ec08912ea079c5c4402f814202f403681d90016104400487610b9e17cc23886130266083c02880531d0a10342ce837d0a663d9c3ca87630fde375432f8dc0801f07d449a803702ea02840fd806d00160024084810b181603fc1e5802f07c20f641b686130b9e146c53d8069001e10c49cc871525220172034c245036d003e050841108760fa40078131061900d671a8035004d019e0538af925d5003e0ec82dd06060364007806903be067401a806680d305e412a406784b6067457c8e5717524312017c03700da) (ReplayFast.packedGroup 6 0x102ca50873d0e520c54158801501362dec0674015862a1a443298ed6802303cc000400d8002002c006400f800201bc0f48e3f060d003604f809708d634940e6400380de000600b81150002005c95b4001805a0034000853900160d1a000c0171472003400b800b00120a5c0008003037a4a9c99d80a505f6024c047807b00c609f404884c300c202cc0be40038012005c00585d7056206843b082ed010e11c4a5d868d00ee01ec04994d325224a9c5f180910a3a38a2000c001002e0dc4006800b000600940524003802e466c9e6847100360b02000c00d002e0dc42b0800900060a5c0ec800b02ea175c15881a1033e164c043885f1816466c9e6806d04ee0b04052802501260ecc024807f080a1a2495380112692117c101848905ba004c00b800900020c1400781e70031003e009801700160024045800f004e12c2000c013002e002c00480230052079c00e801500022efa014c01700160024007802700520f4c1e78ab88053359c1e68d7e804f004c0048bb5005e18942398d73004e199c3b190f8801f004c00a8001001d008e009802303ce00742ac811c8047147413d83a113be0eec5da8c4480231cdc0238143098601840fa872501ca0042006c02d002e28e40068023002e002495b8bde8047003400b837906ee002c8cd93cd068e1404284836708e2006e049816a801b005c00580090bae0ac404392b7181601dc03d8277014a0094049801b0686000c01581a7060e0c84948850b001a46ac40a8c0b001229dc71480290dc200e4019802303fa071c1c980b480670ad40ec81f50606132407e4029801238a401483f5254e2f8a015c1fb03e2008c0878e290fea00a66888a95198e3374697811b0089006e01d830706ed005e0168009001600a40888017017e113c015801b006a000c0ec8032806b02fc366800d233100ce08880bf089e014c742949f000a014400980330d5e00d42118d6500f100d60288dd90ec63842019c3170565006e02981d9000a01440058175014a024c20685330ec6371420a808c802f00a408880bf006638bc0ec800500a20d4400b83e1006a0da40298789081a023400d8763084610546ec8dc5012611a200bc319002d00d63a1941b000a002c1f08375022e49f458b40338052044405f949f00a2052c002874300160ac405281a725a607bc036950b012607ec98a8033006a2f8c1ed8360806b009439e83e107b20d9c285800d071a1c9c11482f506a60184765403380a6042c1ba80231da636d476781531d7900ae1b782c28047008c99c802a805f034c11b402d80163d7a015c1b105e20b7a014c00b010a0bea00fc2ed2975006e02980510f12103404682150ec6006c6e64001805a00043bd844b0fe21e3c19d837d04b1007601e8ca28037127c1bd40119976004200cc015177208ec7bd4015861641f47e8876321e1004e15192ea802347948dc8fc9024a16f2006c5010305002e051800d015e0c5c111800900223144005823f0b4a173c05f8297279a0f2c1f0836d0c26059400f400b802a003400880af062e088c005800900260dd405f8379052e0f2c1ec83e1003a006c9c0801903e201f400fc89115e2048c5b382248033002c0098375001a02bc18b8223002200541bc83d9003a0d549c0801b047203041f08085079602fc0048003052e314461e81130066007c10192a3005200641d4875f09a2048c0e0818f2229007e16e81f500fa03445c4401d8b9e06542888b55075e0d9a009c00d015e02fc050801500220034057831704460024009812903e2173c2f98bdf02ca0862009c0a1002a0764008800b0822007460584710a2a004a00ec01d002200340578317044600241ed813917be173c0b2879301da184a00ec009002a0284008801d025207c410f8470803b028400a81d9002200340058411003a1314009850f0be500760048297001a004405783170446030401f8c3d0256173c0b28bde80330abc04180370065005600680af062e03e2008c5d7001b0034010800b0012004403684bd002a180c14b80030142173c238801906da113c3098203033e4cac721809900b60aca00cc01500220034010806d014211c41f083cb0b9e00c42f980090016180c00184bd03b210441ba8357003e00640f8881503d6023408c80c100b2044c02f802b0565006600f801100da003401080150b9e002c1ba8355014211c41f080090c06000c25e8203252a4e6c71785050d1a012c00c80e5001600340088015004201b405085cf0c06007c004800304064e6c94a85050d1a466c281838d00ae4e040188411003a03bc448401f802201b40068021002a173c005837506ae0d549c080a108e20f841e580310012180c001919b082205d415881a7027e07c4061801d003e10dc218804f01ca2aac16584cf267e170c22f80c1005e019c7db805517962fec92e402f82c21d6c11384d10456293c526401f8822002c006801500120044010806d0c06000c2e78031270205d40d381f1003a0dd41aa8357018604fc050847107c217cc8cd801f293e013200fc0430032039200ec01d003e395c5fd852b23d1007e7c48fcb1f2a3f342a98126803b00d48de4019a9e20b54376801c802b0044036800d004212f400580090c06000c05085cf08e20064020933b0b4a06f400f82030d963b0c02d8613005e075c1419433002900be16881c1005d))) (q (ReplayFast.packedGroup 3 0x1440a5873d001600240d482b10d0e52dc0df872a800b004401081750002027c00680510296044439e8315062e002c004800f00de297ca5b806b1e7e1ca401886130bf60b94009840d000a511c3d78db5017215d2002c00100de0044006800b013e52dc0888051029600840358613001e0ac40029345022a001c1b683ea801f0034028814b034e0034028814b0356005c000806f24ee4a140048011001a1cf4005809f296e1ca42fd811100a2052c010806b0c260c64158800f002a3d9c68180ce802f000403792770a0a140c94280090022003439e800b013e52dc39485fb022201440a5802100d6184c08283552356) (q (ReplayFast.packedGroup 1 0x52c037822080070034a50800d022201440a58001013e0044010806b0c26000c002800b00120ac400f836d0229000e002800302920044000809f001a) (ReplayFast.packedGroup 0 0xc000800d00a2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37450 : (runProg 6 (evenMask 217) (s37450,get4 s37450 0) p37450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H3 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h68 h70 h72 h74 h76 h88 h90 h96 h102 h108 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u74 (R u70 (R u65 Z66 65) 70) 74)
  have u6 := (R u70 Z247 70)
  have u8 := (R u72 Z353 72)
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u79 (R u76 (R u72 Z789 72) 76) 79)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3665,(R (R Z6875 u68 68) u108 108),(R u1 Z3 1)⟩,⟨(R u70 Z1122 70),Z4688,Z7757,(R u70 Z1122 70)⟩,⟨Z2121,(R Z5424 u90 90),Z2121,Z2121⟩,⟨(R u63 Z2814 63),(R Z6214 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3866,(R Z7252 u108 108),(R u79 Z344 79)⟩,⟨Z1369,Z5133,Z1369,Z1369⟩,⟨Z2343,(R (R Z5548 u36 36) u90 90),Z2343,Z2343⟩,⟨Z3005,Z6416,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z731 15),Z4250,Z7384,(R u15 Z731 15)⟩,⟨Z1534,(R Z5227 u90 90),Z1534,Z1534⟩,⟨(R u113 Z2525 113),(R (R Z5760 u36 36) u102 102),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3195,(R Z6584 u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u24 Z976 24),(R Z4418 u90 90),Z7640,(R u24 Z976 24)⟩,⟨Z1879,(R Z5336 u90 90),Z1879,Z1879⟩,⟨Z2680,Z5850,Z2680,Z2680⟩,⟨Z3454,(R Z6761 u68 68),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3722,Z7184,(R u65 Z29 65)⟩,⟨Z1181,Z5058,(R Z7787 u108 108),Z1181⟩,⟨Z2148,Z5451,Z2148,Z2148⟩,⟨(R u24 Z2872 24),Z6250,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4124,Z7270,(R u76 (R u74 Z489 74) 76)⟩,⟨(R u32 Z1401 32),(R Z5160 u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2360,(R Z5568 u90 90),Z2360,Z2360⟩,⟨(R u127 Z3051 127),Z6460,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4284,(R Z7439 u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5272 u36 36),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2542 49),(R Z5779 u36 36),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3222,Z6626,Z3222,Z3222⟩⟩,⟨⟨Z1011,Z4492,(R Z7673 u108 108),Z1011⟩,⟨Z1936,Z5356,Z1936,Z1936⟩,⟨Z2696,(R Z5962 u68 68),Z2696,Z2696⟩,⟨Z3505,(R Z6808 u68 68),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3767,Z7215,(R u65 Z130 65)⟩,⟨Z1254,(R Z5079 u102 102),(R Z7824 u108 108),Z1254⟩,⟨Z2192,Z5485,Z2192,Z2192⟩,⟨(R u49 Z2920 49),Z6284,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z618,Z4174,(R Z7286 u108 108),Z618⟩,⟨(R Z1471 u31 31),Z5188,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R Z2395 u102 102),(R Z5589 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3094,Z6504,Z3094,Z3094⟩⟩,⟨⟨(R (R Z911 u66 66) u90 90),(R Z4314 u90 90),Z7486,(R (R Z911 u66 66) u90 90)⟩,⟨(R Z1759 u102 102),Z5296,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u113 Z2574 113),(R Z5797 u102 102),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u127 Z3258 127),Z6672,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z1051,(R Z4580 u36 36),(R Z7700 u108 108),Z1051⟩,⟨Z2024,(R Z5383 u102 102),Z2024,Z2024⟩,⟨(R u113 Z2745 113),(R Z5998 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3566,(R Z6829 u68 68),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3828,Z7236,(R u65 Z232 65)⟩,⟨Z1297,(R (R Z5105 u36 36) u90 90),Z7850,Z1297⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z5511 u36 36) u90 90),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z2972,(R Z6330 u108 108),Z2972,Z2972⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4206,Z7343,(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1502 32),Z5206,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2465,(R Z5671 u36 36),Z2465,Z2465⟩,⟨Z3149,Z6544,Z3149,Z3149⟩⟩,⟨⟨Z952,Z4364,Z7594,Z952⟩,⟨Z1813,(R Z5318 u102 102),Z1813,Z1813⟩,⟨(R u113 Z2623 113),(R Z5814 u102 102),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,Z6704,Z3317,Z3317⟩⟩,⟨⟨Z1081,Z4624,(R Z7726 u108 108),Z1081⟩,⟨(R u72 Z2074 72),Z5406,(R u72 Z2074 72),(R u72 Z2074 72)⟩,⟨Z2778,Z6174,Z2778,Z2778⟩,⟨Z3618,(R Z6854 u68 68),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3682,(R Z6880 u68 68),(R u1 Z7 1)⟩,⟨(R u24 Z1133 24),Z4700,(R Z7761 u108 108),(R u24 Z1133 24)⟩,⟨Z2131,(R Z5428 u90 90),Z2131,Z2131⟩,⟨(R u127 Z2837 127),Z6222,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z406,Z3874,Z7256,Z406⟩,⟨Z1381,(R (R Z5148 u36 36) u102 102),Z1381,Z1381⟩,⟨Z2348,(R (R Z5552 u90 90) u102 102),Z2348,Z2348⟩,⟨(R Z3015 u90 90),(R Z6432 u108 108),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z748 79),(R Z4258 u90 90),Z7395,(R u79 Z748 79)⟩,⟨(R (R Z1547 u90 90) u96 96),(R Z5232 u90 90),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2529 113),(R Z5767 u36 36),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3199,Z6594,Z3199,Z3199⟩⟩,⟨⟨(R u24 Z981 24),Z4440,(R Z7647 u108 108),(R u24 Z981 24)⟩,⟨(R Z1918 u102 102),Z5340,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2684,Z5856,Z2684,Z2684⟩,⟨Z3465,(R Z6768 u68 68),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3733,Z7190,(R (R u65 Z34 65) u66 66)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5065,(R Z7798 u108 108),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2168,(R Z5467 u36 36),Z2168,Z2168⟩,⟨(R u24 Z2878 24),Z6258,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4134 u90 90),Z7274,(R u15 Z531 15)⟩,⟨(R u32 Z1412 32),(R Z5164 u102 102),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2364,(R Z5573 u90 90),Z2364,Z2364⟩,⟨(R u127 Z3062 127),(R Z6474 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4297,Z7443,(R u113 (R u65 Z847 65) 113)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5276 u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2546 49),(R Z5783 u36 36),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R Z3226 u128 128),(R Z6636 u108 108),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R Z1020 u68 68),Z4504,(R Z7680 u108 108),(R Z1020 u68 68)⟩,⟨(R Z1948 u6 6),Z5361,(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2700,(R Z5970 u68 68),Z2700,Z2700⟩,⟨Z3521,(R Z6812 u68 68),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3793,(R Z7222 u108 108),(R (R Z164 u8 8) u36 36)⟩,⟨Z1274,Z5086,Z7832,Z1274⟩,⟨Z2229,Z5492,Z2229,Z2229⟩,⟨(R u113 Z2943 113),Z6292,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z645 79),Z4182,Z7290,(R u79 Z645 79)⟩,⟨Z1482,Z5193,Z1482,Z1482⟩,⟨(R Z2399 u102 102),(R Z5615 u36 36),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3101,(R Z6516 u108 108),Z3101,Z3101⟩⟩,⟨⟨(R (R Z915 u66 66) u90 90),(R Z4334 u102 102),Z7577,(R (R Z915 u66 66) u90 90)⟩,⟨Z1765,Z5301,Z1765,Z1765⟩,⟨Z2593,(R Z5801 u102 102),Z2593,Z2593⟩,⟨(R u127 Z3262 127),(R Z6680 u108 108),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z1058,(R Z4588 u36 36),(R Z7707 u108 108),Z1058⟩,⟨Z2029,(R Z5387 u102 102),Z2029,Z2029⟩,⟨Z2756,(R (R Z6010 u68 68) u108 108),Z2756,Z2756⟩,⟨Z3578,(R Z6835 u68 68),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3842,Z7240,(R u65 Z239 65)⟩,⟨Z1306,(R Z5110 u90 90),Z1306,Z1306⟩,⟨Z2303,(R (R Z5522 u36 36) u90 90),Z2303,Z2303⟩,⟨Z2984,Z6338,Z2984,Z2984⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),(R Z4218 u102 102),Z7349,(R (R Z697 u6 6) u10 10)⟩,⟨Z1506,Z5210,Z1506,Z1506⟩,⟨Z2478,(R Z5679 u102 102),Z2478,Z2478⟩,⟨(R u127 Z3154 127),Z6558,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z963,(R (R Z4384 u36 36) u90 90),Z7610,Z963⟩,⟨Z1845,Z5323,Z1845,Z1845⟩,⟨(R u113 Z2634 113),Z5823,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3324,Z6712,Z3324,Z3324⟩⟩,⟨⟨(R u24 Z1089 24),Z4644,Z7730,(R u24 Z1089 24)⟩,⟨Z2083,Z5410,Z2083,Z2083⟩,⟨Z2788,Z6186,Z2788,Z2788⟩,⟨Z3633,(R (R Z6858 u68 68) u108 108),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3690,Z7173,(R u1 Z14 1)⟩,⟨Z1167,Z4712,Z7767,Z1167⟩,⟨Z2136,(R Z5433 u36 36),Z2136,Z2136⟩,⟨(R u127 Z2847 127),Z6230,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3880,Z7261,(R u74 (R u65 Z440 65) 74)⟩,⟨Z1390,(R Z5152 u36 36),Z1390,Z1390⟩,⟨Z2352,(R (R Z5557 u90 90) u102 102),Z2352,Z2352⟩,⟨(R u63 Z3019 63),Z6440,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4264,Z7423,(R u79 Z752 79)⟩,⟨(R Z1551 u90 90),Z5244,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u113 Z2533 113),(R Z5771 u36 36),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3203,Z6604,Z3203,Z3203⟩⟩,⟨⟨Z985,Z4458,(R Z7655 u108 108),Z985⟩,⟨Z1923,Z5346,Z1923,Z1923⟩,⟨Z2688,Z5864,Z2688,Z2688⟩,⟨Z3491,(R Z6776 u68 68),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3758,Z7194,Z88⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5070,Z7807,(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u74 Z2172 74),(R Z5471 u36 36),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2891,Z6266,Z2891,Z2891⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4144,(R Z7278 u108 108),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u76 Z1440 76),Z5174,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2377,(R Z5579 u90 90),Z2377,Z2377⟩,⟨Z3082,Z6482,Z3082,Z3082⟩⟩,⟨⟨Z864,Z4301,Z7451,Z864⟩,⟨Z1712,(R Z5281 u102 102),Z1712,Z1712⟩,⟨(R u49 Z2550 49),(R Z5787 u36 36),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3233 63),(R Z6654 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z1025,(R (R Z4556 u36 36) u102 102),Z7687,Z1025⟩,⟨Z1983,(R Z5375 u36 36),Z1983,Z1983⟩,⟨(R u113 Z2727 113),(R Z5982 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3545,(R Z6816 u68 68),Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z194,Z3800,Z7226,Z194⟩,⟨(R Z1285 u90 90),(R Z5092 u36 36),Z7839,(R Z1285 u90 90)⟩,⟨(R Z2238 u108 108),Z5501,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u113 Z2953 113),Z6308,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4190,Z7305,(R u79 Z656 79)⟩,⟨Z1493,(R Z5198 u36 36),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5641,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3119 u128 128),Z6524,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z938,Z4342,(R Z7583 u108 108),Z938⟩,⟨Z1798,Z5308,Z1798,Z1798⟩,⟨(R u49 Z2597 49),(R Z5805 u102 102),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 Z3267 63),(R Z6688 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z1071,(R Z4606 u102 102),Z7711,Z1071⟩,⟨Z2038,Z5394,Z2038,Z2038⟩,⟨Z2767,(R Z6018 u68 68),Z2767,Z2767⟩,⟨Z3593,(R Z6841 u68 68),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R (R u70 (R Z298 u66 66) 70) u102 102),Z3854,Z7244,(R (R u70 (R Z298 u66 66) 70) u102 102)⟩,⟨Z1341,(R Z5114 u90 90),Z1341,Z1341⟩,⟨Z2326,(R Z5530 u90 90),Z2326,Z2326⟩,⟨Z2989,Z6346,Z2989,Z2989⟩⟩,⟨⟨(R u70 Z706 70),Z4232,Z7355,(R u70 Z706 70)⟩,⟨(R u32 Z1512 32),Z5218,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R (R (R Z2505 u80 80) u108 108) u128 128),Z5706,(R (R (R Z2505 u80 80) u108 108) u128 128),(R (R (R Z2505 u80 80) u108 108) u128 128)⟩,⟨(R u127 Z3165 127),Z6566,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z967,(R Z4400 u90 90),(R Z7623 u108 108),Z967⟩,⟨(R (R Z1866 u68 68) u108 108),(R Z5327 u90 90),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2658,Z5832,Z2658,Z2658⟩,⟨Z3351,(R Z6752 u68 68),Z3351,Z3351⟩⟩,⟨⟨(R u70 Z1108 70),Z4660,Z7740,(R u70 Z1108 70)⟩,⟨Z2096,Z5414,Z2096,Z2096⟩,⟨Z2797,Z6194,Z2797,Z2797⟩,⟨Z3641,(R Z6865 u68 68),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,Z7179,(R u65 Z25 65)⟩,⟨(R Z1176 u88 88),Z4724,Z7774,(R Z1176 u88 88)⟩,⟨Z2141,Z5441,Z2141,Z2141⟩,⟨Z2855,Z6242,Z2855,Z2855⟩⟩,⟨⟨(R u65 Z449 65),Z3884,Z7266,(R u65 Z449 65)⟩,⟨(R u32 Z1395 32),(R Z5156 u36 36),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2356,(R Z5563 u90 90),Z2356,Z2356⟩,⟨(R u63 Z3037 63),Z6448,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R u79 Z757 79) u80 80),(R Z4276 u36 36),Z7434,(R (R u79 Z757 79) u80 80)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5257,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2537 113),(R Z5775 u36 36),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3212,Z6616,Z3212,Z3212⟩⟩,⟨⟨(R u24 Z989 24),(R Z4476 u36 36),(R Z7668 u108 108),(R u24 Z989 24)⟩,⟨Z1929,Z5350,Z1929,Z1929⟩,⟨Z2692,Z5869,Z2692,Z2692⟩,⟨Z3498,(R Z6786 u68 68),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3762,Z7198,(R u65 Z126 65)⟩,⟨Z1236,(R Z5074 u90 90),Z7817,Z1236⟩,⟨(R u74 Z2182 74),(R Z5477 u102 102),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R (R Z2909 u88 88) u128 128),(R Z6276 u108 108),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z556 79),Z4160,Z7282,(R u79 Z556 79)⟩,⟨Z1454,Z5180,Z1454,Z1454⟩,⟨Z2386,(R Z5583 u90 90),Z2386,Z2386⟩,⟨Z3087,Z6494,Z3087,Z3087⟩⟩,⟨⟨Z887,Z4306,(R Z7469 u108 108),Z887⟩,⟨(R Z1735 u36 36),Z5289,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2570 113),(R Z5791 u102 102),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3254 127),Z6664,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z1045,(R Z4568 u36 36),Z7693,Z1045⟩,⟨Z2004,(R Z5379 u36 36),Z2004,Z2004⟩,⟨(R u113 Z2738 113),(R Z5990 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,(R (R Z6824 u68 68) u108 108),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3816,Z7230,(R u70 (R u65 Z221 65) 70)⟩,⟨Z1290,Z5099,(R Z7843 u108 108),Z1290⟩,⟨Z2245,Z5505,Z2245,Z2245⟩,⟨Z2961,Z6316,Z2961,Z2961⟩⟩,⟨⟨(R u79 Z660 79),(R Z4198 u90 90),Z7332,(R u79 Z660 79)⟩,⟨Z1497,Z5202,Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5665 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3124,Z6532,Z3124,Z3124⟩⟩,⟨⟨Z948,Z4356,Z7588,Z948⟩,⟨Z1809,(R Z5313 u90 90),Z1809,Z1809⟩,⟨(R u49 Z2609 49),(R Z5810 u102 102),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6696,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z1076,(R Z4611 u102 102),Z7717,Z1076⟩,⟨(R u72 Z2063 72),Z5401,(R u72 Z2063 72),(R u72 Z2063 72)⟩,⟨Z2774,(R Z6026 u68 68),Z2774,Z2774⟩,⟨Z3613,(R Z6845 u68 68),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z334 72) 79),Z3861,Z7248,(R u79 (R u72 Z334 72) 79)⟩,⟨(R Z1362 u31 31),Z5123,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2339,(R (R Z5544 u36 36) u90 90),Z2339,Z2339⟩,⟨Z2994,Z6408,Z2994,Z2994⟩⟩,⟨⟨(R u70 Z717 70),Z4242,Z7361,(R u70 Z717 70)⟩,⟨(R u32 Z1516 32),(R Z5222 u90 90),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u49 Z2514 49),(R (R Z5756 u36 36) u102 102),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3182,Z6576,Z3182,Z3182⟩⟩,⟨⟨Z972,(R Z4410 u90 90),Z7630,Z972⟩,⟨(R (R Z1870 u68 68) u108 108),(R Z5332 u90 90),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R Z2671 u36 36),Z5843,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3357,(R Z6756 u68 68),Z3357,Z3357⟩⟩,⟨⟨(R u70 Z1112 70),Z4672,Z7752,(R u70 Z1112 70)⟩,⟨Z2112,(R Z5418 u90 90),Z2112,Z2112⟩,⟨(R Z2804 u102 102),Z6202,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3649,(R (R Z6869 u68 68) u108 108),Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3672,(R (R Z6876 u68 68) u108 108),(R u1 Z4 1)⟩,⟨(R Z1124 u88 88),Z4692,Z7758,(R Z1124 u88 88)⟩,⟨Z2125,(R Z5425 u90 90),Z2125,Z2125⟩,⟨(R u63 Z2815 63),(R Z6216 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3868,Z7253,(R u79 Z346 79)⟩,⟨Z1370,Z5134,Z1370,Z1370⟩,⟨Z2344,(R (R Z5549 u36 36) u90 90),Z2344,Z2344⟩,⟨Z3008,Z6420,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z732 15),Z4252,(R Z7388 u108 108),(R u15 Z732 15)⟩,⟨Z1535,(R Z5229 u90 90),Z1535,Z1535⟩,⟨(R u113 Z2526 113),(R Z5762 u36 36),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3196,Z6588,Z3196,Z3196⟩⟩,⟨⟨(R u24 Z977 24),(R Z4420 u90 90),Z7641,(R u24 Z977 24)⟩,⟨Z1894,(R Z5337 u90 90),Z1894,Z1894⟩,⟨Z2681,Z5853,Z2681,Z2681⟩,⟨Z3456,(R Z6762 u68 68),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,Z7185,(R u65 Z30 65)⟩,⟨(R u24 Z1183 24),(R Z5059 u90 90),(R Z7789 u108 108),(R u24 Z1183 24)⟩,⟨Z2150,(R (R Z5464 u36 36) u102 102),Z2150,Z2150⟩,⟨(R u24 Z2874 24),Z6252,(R u24 Z2874 24),(R u24 Z2874 24)⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z4126,Z7271,(R u76 (R u74 Z498 74) 76)⟩,⟨(R u32 Z1405 32),(R Z5161 u102 102),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2361,(R Z5569 u90 90),Z2361,Z2361⟩,⟨(R u127 Z3056 127),Z6464,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4288,Z7440,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5273 u36 36),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2543 49),(R Z5780 u36 36),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3223,Z6628,Z3223,Z3223⟩⟩,⟨⟨(R (R Z1017 u68 68) u88 88),Z4498,Z7674,(R (R Z1017 u68 68) u88 88)⟩,⟨Z1938,Z5358,Z1938,Z1938⟩,⟨Z2697,(R Z5964 u68 68),Z2697,Z2697⟩,⟨Z3506,(R Z6809 u68 68),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3769,Z7216,(R Z139 u68 68)⟩,⟨Z1259,Z5082,(R Z7825 u108 108),Z1259⟩,⟨Z2204,Z5486,Z2204,Z2204⟩,⟨(R u49 Z2921 49),Z6286,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z621 15),Z4176,Z7287,(R u15 Z621 15)⟩,⟨Z1478,Z5189,Z1478,Z1478⟩,⟨(R Z2396 u102 102),(R Z5610 u36 36),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3095,Z6510,Z3095,Z3095⟩⟩,⟨⟨(R Z912 u90 90),Z4318,Z7488,(R Z912 u90 90)⟩,⟨(R (R Z1760 u66 66) u102 102),Z5298,(R (R Z1760 u66 66) u102 102),(R (R Z1760 u66 66) u102 102)⟩,⟨(R u113 Z2575 113),(R Z5798 u102 102),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u127 Z3259 127),(R Z6674 u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z1052,(R Z4582 u36 36),Z7701,Z1052⟩,⟨Z2025,(R Z5384 u102 102),Z2025,Z2025⟩,⟨Z2750,(R Z6000 u68 68),Z2750,Z2750⟩,⟨Z3572,(R Z6831 u68 68),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3829,Z7237,(R u65 Z233 65)⟩,⟨Z1299,(R (R Z5106 u90 90) u102 102),Z7851,Z1299⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5515 u90 90),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z2977,(R Z6332 u108 108),Z2977,Z2977⟩⟩,⟨⟨(R Z694 u10 10),Z4208,Z7345,(R Z694 u10 10)⟩,⟨(R u32 Z1503 32),Z5207,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2475,(R Z5674 u102 102),Z2475,Z2475⟩,⟨(R u127 Z3151 127),Z6548,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z953,Z4366,Z7596,Z953⟩,⟨Z1814,Z5319,Z1814,Z1814⟩,⟨(R u113 Z2624 113),(R Z5815 u102 102),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,Z6706,Z3318,Z3318⟩⟩,⟨⟨Z1083,Z4634,Z7727,Z1083⟩,⟨(R u72 Z2075 72),Z5407,(R u72 Z2075 72),(R u72 Z2075 72)⟩,⟨Z2779,Z6176,Z2779,Z2779⟩,⟨Z3619,(R Z6855 u68 68),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3683,(R Z6881 u68 68),(R u1 Z8 1)⟩,⟨(R u24 Z1135 24),Z4704,(R Z7762 u108 108),(R u24 Z1135 24)⟩,⟨Z2133,(R Z5429 u90 90),Z2133,Z2133⟩,⟨(R u127 Z2840 127),Z6224,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u1 Z426 1),Z3875,Z7257,(R u1 Z426 1)⟩,⟨Z1382,(R Z5149 u36 36),Z1382,Z1382⟩,⟨Z2349,(R (R Z5554 u90 90) u102 102),Z2349,Z2349⟩,⟨(R Z3016 u90 90),Z6434,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4259 u90 90),Z7397,(R u79 Z749 79)⟩,⟨(R (R Z1548 u90 90) u96 96),(R Z5233 u90 90),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2530 113),(R Z5768 u36 36),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3200,Z6596,Z3200,Z3200⟩⟩,⟨⟨(R u24 Z982 24),Z4444,Z7649,(R u24 Z982 24)⟩,⟨(R Z1919 u102 102),(R Z5342 u36 36),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2685,Z5857,Z2685,Z2685⟩,⟨Z3467,(R Z6769 u68 68),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3735,Z7191,(R u1 Z38 1)⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5066,Z7800,(R u32 (R u24 Z1191 24) 32)⟩,⟨(R u74 Z2169 74),(R Z5468 u36 36),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z2880,Z6260,Z2880,Z2880⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4136 u90 90),Z7275,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u76 Z1428 76),Z5166,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2366,(R Z5574 u90 90),Z2366,Z2366⟩,⟨(R u127 Z3063 127),(R Z6475 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4298,Z7446,(R u113 (R u65 Z853 65) 113)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5277 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2547 49),(R Z5784 u36 36),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3227 u128 128),Z6640,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R (R Z1021 u68 68) u88 88),Z4508,(R Z7681 u108 108),(R (R Z1021 u68 68) u88 88)⟩,⟨(R Z1950 u6 6),Z5362,(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨(R u49 Z2706 49),(R Z5972 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3522,(R (R Z6813 u68 68) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3794,Z7223,(R (R Z165 u12 12) u36 36)⟩,⟨Z1277,Z5087,(R Z7833 u108 108),Z1277⟩,⟨Z2230,Z5494,Z2230,Z2230⟩,⟨(R u113 Z2946 113),Z6298,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z646 79),Z4184,Z7291,(R u79 Z646 79)⟩,⟨Z1483,(R Z5194 u90 90),Z1483,Z1483⟩,⟨(R Z2400 u102 102),(R Z5618 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3106,Z6518,Z3106,Z3106⟩⟩,⟨⟨Z917,(R Z4336 u102 102),Z7578,Z917⟩,⟨Z1782,Z5303,Z1782,Z1782⟩,⟨Z2594,(R Z5802 u102 102),Z2594,Z2594⟩,⟨(R (R u127 Z3263 127) u128 128),(R Z6682 u108 108),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z1063,(R Z4590 u102 102),Z7708,Z1063⟩,⟨Z2030,(R Z5388 u102 102),Z2030,Z2030⟩,⟨Z2761,(R (R Z6012 u68 68) u108 108),Z2761,Z2761⟩,⟨Z3579,(R Z6836 u68 68),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z275 70) 72),Z3847,Z7241,(R u72 (R u70 Z275 70) 72)⟩,⟨Z1310,(R Z5111 u90 90),Z1310,Z1310⟩,⟨Z2312,(R Z5525 u90 90),Z2312,Z2312⟩,⟨Z2986,Z6340,Z2986,Z2986⟩⟩,⟨⟨(R u74 (R u70 Z702 70) 74),(R Z4220 u102 102),Z7350,(R u74 (R u70 Z702 70) 74)⟩,⟨Z1507,(R Z5212 u36 36),Z1507,Z1507⟩,⟨Z2479,Z5696,Z2479,Z2479⟩,⟨(R u127 Z3162 127),Z6560,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z964,(R (R Z4386 u90 90) u102 102),(R Z7613 u108 108),Z964⟩,⟨Z1847,Z5324,Z1847,Z1847⟩,⟨(R u113 Z2635 113),Z5824,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3326,(R Z6748 u68 68),Z3326,Z3326⟩⟩,⟨⟨(R u24 Z1091 24),Z4648,Z7731,(R u24 Z1091 24)⟩,⟨Z2084,Z5411,Z2084,Z2084⟩,⟨Z2790,Z6188,Z2790,Z2790⟩,⟨Z3635,(R Z6860 u68 68),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3697,Z7176,(R u1 Z15 1)⟩,⟨Z1168,Z4716,Z7768,Z1168⟩,⟨Z2137,Z5436,Z2137,Z2137⟩,⟨(R u127 Z2849 127),Z6232,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3881,Z7262,(R u74 (R u65 Z441 65) 74)⟩,⟨Z1392,(R Z5153 u36 36),Z1392,Z1392⟩,⟨Z2353,(R (R Z5558 u90 90) u102 102),Z2353,Z2353⟩,⟨(R u63 Z3023 63),Z6442,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4266,(R Z7429 u108 108),(R u79 Z753 79)⟩,⟨(R (R Z1552 u90 90) u96 96),(R Z5248 u36 36),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),(R Z5772 u36 36),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3208,Z6608,Z3208,Z3208⟩⟩,⟨⟨Z986,Z4460,(R Z7662 u108 108),Z986⟩,⟨Z1925,Z5347,Z1925,Z1925⟩,⟨Z2689,Z5865,Z2689,Z2689⟩,⟨Z3493,(R Z6777 u68 68),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3759,Z7195,(R u1 Z91 1)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5071,(R Z7808 u108 108),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2179,(R Z5472 u36 36),Z2179,Z2179⟩,⟨Z2897,Z6270,Z2897,Z2897⟩⟩,⟨⟨(R u79 Z550 79),(R Z4150 u36 36),Z7279,(R u79 Z550 79)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5177,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2380,(R Z5580 u90 90),Z2380,Z2380⟩,⟨Z3083,Z6488,Z3083,Z3083⟩⟩,⟨⟨Z875,Z4302,Z7452,Z875⟩,⟨Z1730,(R Z5282 u102 102),Z1730,Z1730⟩,⟨(R u49 Z2551 49),(R Z5788 u36 36),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3237 63),(R Z6656 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z1027,(R Z4560 u36 36),Z7689,Z1027⟩,⟨Z1984,(R Z5376 u36 36),Z1984,Z1984⟩,⟨(R u113 Z2731 113),(R Z5984 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3547,(R Z6817 u68 68),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3810,Z7227,(R u1 Z206 1)⟩,⟨(R Z1286 u90 90),(R Z5093 u102 102),Z7840,(R Z1286 u90 90)⟩,⟨(R Z2240 u108 108),Z5502,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u113 Z2955 113),Z6310,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4192,Z7321,(R u79 Z657 79)⟩,⟨Z1494,(R Z5199 u102 102),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5647,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R (R Z3120 u108 108) u128 128),Z6526,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z939,Z4344,Z7584,Z939⟩,⟨Z1799,Z5309,Z1799,Z1799⟩,⟨(R u49 Z2598 49),(R Z5807 u102 102),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6690,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨Z1072,(R Z4608 u102 102),Z7714,Z1072⟩,⟨Z2044,Z5397,Z2044,Z2044⟩,⟨Z2768,(R Z6020 u68 68),Z2768,Z2768⟩,⟨Z3595,(R Z6842 u68 68),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u15 Z320 15),Z3858,Z7245,(R u15 Z320 15)⟩,⟨Z1343,(R Z5117 u36 36),Z1343,Z1343⟩,⟨Z2330,(R Z5531 u90 90),Z2330,Z2330⟩,⟨Z2990,Z6348,Z2990,Z2990⟩⟩,⟨⟨(R u74 (R u70 Z714 70) 74),Z4234,Z7356,(R u74 (R u70 Z714 70) 74)⟩,⟨(R u32 Z1513 32),Z5219,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u49 Z2509 49),(R (R Z5753 u36 36) u102 102),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3166 127),Z6568,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z969,(R Z4402 u90 90),(R Z7626 u108 108),Z969⟩,⟨(R Z1867 u68 68),(R Z5328 u90 90),(R Z1867 u68 68),(R Z1867 u68 68)⟩,⟨(R Z2668 u36 36),Z5835,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3352,(R Z6753 u68 68),Z3352,Z3352⟩⟩,⟨⟨Z1109,Z4662,(R Z7743 u108 108),Z1109⟩,⟨Z2107,Z5415,Z2107,Z2107⟩,⟨(R Z2800 u102 102),Z6196,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3642,(R Z6866 u68 68),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3704,Z7180,(R u65 Z26 65)⟩,⟨(R Z1177 u88 88),Z4728,Z7775,(R Z1177 u88 88)⟩,⟨Z2142,(R Z5444 u36 36),Z2142,Z2142⟩,⟨Z2859,Z6244,Z2859,Z2859⟩⟩,⟨⟨(R u65 Z450 65),Z3885,(R Z7267 u108 108),(R u65 Z450 65)⟩,⟨Z1396,(R Z5157 u102 102),Z1396,Z1396⟩,⟨Z2357,(R Z5564 u90 90),Z2357,Z2357⟩,⟨(R u127 Z3045 127),Z6452,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4278 u102 102),Z7435,(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z5268 u36 36) u102 102),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2538 113),(R Z5776 u36 36),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3213,Z6620,Z3213,Z3213⟩⟩,⟨⟨Z998,(R Z4478 u102 102),Z7670,Z998⟩,⟨Z1930,Z5351,Z1930,Z1930⟩,⟨Z2693,Z5870,Z2693,Z2693⟩,⟨Z3500,(R (R Z6788 u68 68) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3763,Z7199,(R u65 Z127 65)⟩,⟨Z1239,Z5075,(R Z7818 u108 108),Z1239⟩,⟨(R Z2183 u108 108),(R Z5478 u102 102),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R (R Z2910 u88 88) u128 128),Z6278,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z557 79),Z4164,(R Z7283 u108 108),(R u79 Z557 79)⟩,⟨Z1464,Z5183,Z1464,Z1464⟩,⟨Z2387,(R Z5584 u90 90),Z2387,Z2387⟩,⟨Z3091,Z6496,Z3091,Z3091⟩⟩,⟨⟨Z888,Z4308,Z7471,Z888⟩,⟨(R Z1736 u36 36),Z5292,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2571 113),(R Z5792 u102 102),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3255 127),Z6666,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z1046,(R Z4572 u36 36),Z7694,Z1046⟩,⟨Z2006,(R Z5380 u36 36),Z2006,Z2006⟩,⟨(R u113 Z2739 113),(R Z5992 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,(R Z6826 u68 68),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z225 65) 70),Z3817,Z7231,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1292,Z5100,(R Z7845 u108 108),Z1292⟩,⟨Z2248,Z5506,Z2248,Z2248⟩,⟨Z2965,Z6318,Z2965,Z2965⟩⟩,⟨⟨Z669,(R Z4200 u90 90),(R Z7338 u108 108),Z669⟩,⟨Z1499,Z5203,Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5668 u36 36),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3127 63),Z6534,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z949,Z4358,Z7590,Z949⟩,⟨Z1810,Z5314,Z1810,Z1810⟩,⟨(R u49 Z2610 49),(R Z5811 u102 102),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u63 Z3272 63),Z6698,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u24 Z1077 24),(R Z4612 u102 102),(R Z7723 u108 108),(R u24 Z1077 24)⟩,⟨(R u72 Z2065 72),Z5403,(R u72 Z2065 72),(R u72 Z2065 72)⟩,⟨Z2775,(R Z6028 u68 68),Z2775,Z2775⟩,⟨Z3614,(R Z6846 u68 68),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z335 72) 79),Z3862,Z7249,(R u79 (R u72 Z335 72) 79)⟩,⟨(R Z1363 u31 31),Z5124,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2340,(R (R Z5545 u36 36) u90 90),Z2340,Z2340⟩,⟨Z2997,Z6410,Z2997,Z2997⟩⟩,⟨⟨(R u15 Z726 15),Z4244,Z7368,(R u15 Z726 15)⟩,⟨Z1517,(R Z5223 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2515 49),(R (R Z5757 u36 36) u102 102),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3184,Z6578,Z3184,Z3184⟩⟩,⟨⟨Z973,(R Z4412 u90 90),Z7633,Z973⟩,⟨Z1871,(R Z5333 u90 90),Z1871,Z1871⟩,⟨(R Z2673 u36 36),Z5845,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3359,(R Z6757 u68 68),Z3359,Z3359⟩⟩,⟨⟨(R u70 Z1119 70),Z4676,Z7753,(R u70 Z1119 70)⟩,⟨Z2113,(R Z5419 u90 90),Z2113,Z2113⟩,⟨(R Z2805 u102 102),Z6204,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3651,(R Z6870 u68 68),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R (R Z6877 u68 68) u108 108),(R u1 Z5 1)⟩,⟨Z1129,Z4696,(R Z7759 u108 108),Z1129⟩,⟨Z2128,(R Z5426 u90 90),Z2128,Z2128⟩,⟨(R u63 Z2826 63),Z6218,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u72 (R u70 Z383 70) 72),Z3869,Z7254,(R u72 (R u70 Z383 70) 72)⟩,⟨Z1375,Z5135,Z1375,Z1375⟩,⟨Z2345,(R (R Z5550 u36 36) u90 90),Z2345,Z2345⟩,⟨(R Z3013 u90 90),Z6426,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4254,(R Z7390 u108 108),(R (R u15 Z741 15) u31 31)⟩,⟨Z1536,(R Z5230 u90 90),Z1536,Z1536⟩,⟨(R u113 Z2527 113),(R Z5764 u36 36),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3197,Z6590,Z3197,Z3197⟩⟩,⟨⟨Z978,(R Z4432 u36 36),Z7642,Z978⟩,⟨Z1896,(R Z5338 u90 90),Z1896,Z1896⟩,⟨Z2682,Z5854,Z2682,Z2682⟩,⟨Z3458,(R Z6763 u68 68),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3730,Z7186,(R u65 Z31 65)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R Z5063 u36 36),Z7793,(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2153,(R Z5465 u36 36),Z2153,Z2153⟩,⟨(R u24 Z2875 24),Z6254,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R (R u74 (R Z510 u66 66) 74) u90 90),Z4128,Z7272,(R (R u74 (R Z510 u66 66) 74) u90 90)⟩,⟨(R u32 Z1407 32),(R Z5162 u102 102),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2362,(R Z5571 u90 90),Z2362,Z2362⟩,⟨(R u127 Z3057 127),Z6468,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4292,Z7441,(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5274 u36 36),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2544 49),(R Z5781 u36 36),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R Z3224 u128 128),Z6632,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R Z1018 u88 88),Z4500,(R Z7678 u108 108),(R Z1018 u88 88)⟩,⟨Z1941,Z5359,Z1941,Z1941⟩,⟨Z2698,(R Z5966 u68 68),Z2698,Z2698⟩,⟨Z3517,(R Z6810 u68 68),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3773,Z7217,(R (R Z162 u8 8) u12 12)⟩,⟨Z1260,Z5084,(R Z7826 u108 108),Z1260⟩,⟨Z2212,Z5490,Z2212,Z2212⟩,⟨(R u49 Z2932 49),Z6288,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z622 15),Z4178,Z7288,(R u15 Z622 15)⟩,⟨Z1479,Z5190,Z1479,Z1479⟩,⟨Z2397,(R Z5613 u36 36),Z2397,Z2397⟩,⟨Z3096,Z6512,Z3096,Z3096⟩⟩,⟨⟨(R Z913 u66 66),Z4322,Z7567,(R Z913 u66 66)⟩,⟨(R (R Z1761 u66 66) u102 102),Z5299,(R (R Z1761 u66 66) u102 102),(R (R Z1761 u66 66) u102 102)⟩,⟨(R u113 Z2576 113),(R Z5799 u102 102),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3260 127),(R Z6676 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z1053,(R Z4584 u36 36),Z7703,Z1053⟩,⟨Z2027,(R Z5385 u102 102),Z2027,Z2027⟩,⟨Z2753,(R Z6006 u68 68),Z2753,Z2753⟩,⟨Z3574,(R Z6832 u68 68),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3830,Z7238,(R u65 Z237 65)⟩,⟨Z1301,(R Z5107 u90 90),Z7852,Z1301⟩,⟨Z2295,(R Z5518 u90 90),Z2295,Z2295⟩,⟨Z2978,Z6334,Z2978,Z2978⟩⟩,⟨⟨(R Z695 u6 6),(R Z4214 u36 36),Z7346,(R Z695 u6 6)⟩,⟨(R u32 Z1504 32),(R Z5208 u90 90),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2476,(R Z5676 u102 102),Z2476,Z2476⟩,⟨(R u127 Z3152 127),(R Z6552 u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z960,(R Z4374 u90 90),Z7601,Z960⟩,⟨Z1815,Z5320,Z1815,Z1815⟩,⟨(R u113 Z2632 113),(R Z5816 u102 102),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3320,Z6708,Z3320,Z3320⟩⟩,⟨⟨Z1085,Z4636,Z7728,Z1085⟩,⟨(R u72 Z2076 72),Z5408,(R u72 Z2076 72),(R u72 Z2076 72)⟩,⟨Z2781,Z6182,Z2781,Z2781⟩,⟨Z3620,(R Z6856 u68 68),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3684,(R Z6882 u68 68),(R u1 Z9 1)⟩,⟨Z1141,Z4708,Z7765,Z1141⟩,⟨Z2134,(R Z5430 u90 90),Z2134,Z2134⟩,⟨(R u127 Z2841 127),Z6226,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3878,Z7258,(R u74 (R u65 Z434 65) 74)⟩,⟨Z1388,(R Z5150 u36 36),Z1388,Z1388⟩,⟨Z2350,(R (R Z5555 u90 90) u102 102),Z2350,Z2350⟩,⟨(R Z3017 u90 90),Z6436,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4260 u90 90),Z7412,(R u79 Z750 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R Z5234 u90 90),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2531 113),(R Z5769 u36 36),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3201,Z6598,Z3201,Z3201⟩⟩,⟨⟨(R u24 Z983 24),Z4448,Z7651,(R u24 Z983 24)⟩,⟨(R Z1920 u102 102),(R Z5343 u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2686,Z5860,Z2686,Z2686⟩,⟨Z3488,(R (R Z6774 u68 68) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,Z7192,(R u1 Z39 1)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5067,(R Z7803 u108 108),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2170,(R Z5469 u36 36),Z2170,Z2170⟩,⟨Z2886,Z6262,Z2886,Z2886⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4140,Z7276,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1429,Z5171,Z1429,Z1429⟩,⟨Z2368,(R Z5576 u90 90),Z2368,Z2368⟩,⟨Z3068,(R Z6476 u108 108),Z3068,Z3068⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4299,(R Z7448 u108 108),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5278 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2548 49),(R Z5785 u36 36),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R Z3229 u128 128),Z6644,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R (R Z1022 u68 68) u88 88),Z4511,Z7685,(R (R Z1022 u68 68) u88 88)⟩,⟨Z1977,(R (R Z5373 u36 36) u102 102),Z1977,Z1977⟩,⟨(R u49 Z2707 49),(R Z5978 u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R Z6814 u68 68),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3797,Z7224,(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨(R Z1282 u90 90),(R Z5088 u90 90),(R Z7835 u108 108),(R Z1282 u90 90)⟩,⟨(R Z2236 u108 108),Z5496,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u113 Z2947 113),Z6302,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z647 79),Z4186,Z7292,(R u79 Z647 79)⟩,⟨Z1490,Z5195,Z1490,Z1490⟩,⟨Z2401,(R Z5620 u102 102),Z2401,Z2401⟩,⟨Z3112,Z6520,Z3112,Z3112⟩⟩,⟨⟨Z922,Z4338,Z7580,Z922⟩,⟨(R Z1788 u36 36),Z5305,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2595 49),(R Z5803 u102 102),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u63 Z3265 63),(R Z6684 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z1064,(R Z4596 u102 102),Z7709,Z1064⟩,⟨Z2032,(R Z5389 u102 102),Z2032,Z2032⟩,⟨Z2762,(R Z6014 u68 68),Z2762,Z2762⟩,⟨Z3589,(R Z6837 u68 68),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z276 70) 72),Z3848,Z7242,(R u72 (R u70 Z276 70) 72)⟩,⟨(R Z1311 u10 10),(R Z5112 u90 90),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2318,(R Z5528 u90 90),Z2318,Z2318⟩,⟨Z2987,Z6342,Z2987,Z2987⟩⟩,⟨⟨(R u74 Z704 74),Z4224,Z7351,(R u74 Z704 74)⟩,⟨Z1510,(R Z5213 u102 102),Z1510,Z1510⟩,⟨(R (R (R Z2503 u80 80) u108 108) u128 128),Z5701,(R (R (R Z2503 u80 80) u108 108) u128 128),(R (R (R Z2503 u80 80) u108 108) u128 128)⟩,⟨(R u127 Z3163 127),Z6562,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z965,(R Z4396 u90 90),Z7616,Z965⟩,⟨Z1850,Z5325,Z1850,Z1850⟩,⟨(R u113 Z2636 113),Z5825,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3328,(R Z6749 u68 68),Z3328,Z3328⟩⟩,⟨⟨Z1094,Z4652,Z7732,Z1094⟩,⟨Z2087,Z5412,Z2087,Z2087⟩,⟨Z2792,Z6190,Z2792,Z2792⟩,⟨Z3637,(R Z6861 u68 68),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3699,Z7177,(R u1 Z18 1)⟩,⟨Z1171,Z4718,(R Z7771 u108 108),Z1171⟩,⟨Z2138,Z5439,Z2138,Z2138⟩,⟨(R u127 Z2850 127),Z6234,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z446 65),Z3882,Z7263,(R u65 Z446 65)⟩,⟨Z1393,(R Z5154 u36 36),Z1393,Z1393⟩,⟨Z2354,(R Z5561 u90 90),Z2354,Z2354⟩,⟨(R u63 Z3024 63),Z6444,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4274 u36 36),Z7431,(R u79 Z754 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5251,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2535 113),(R Z5773 u36 36),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3210,(R Z6610 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u24 Z987 24),Z4464,Z7664,(R u24 Z987 24)⟩,⟨Z1926,Z5348,Z1926,Z1926⟩,⟨Z2690,Z5867,Z2690,Z2690⟩,⟨Z3495,(R Z6782 u68 68),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3760,Z7196,(R u1 Z92 1)⟩,⟨(R u24 (R Z1205 u8 8) 24),Z5072,(R Z7810 u108 108),(R u24 (R Z1205 u8 8) 24)⟩,⟨(R u74 Z2180 74),(R Z5475 u102 102),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R Z2906 u128 128),Z6272,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4152 u36 36),Z7280,(R u79 Z551 79)⟩,⟨Z1447,Z5178,Z1447,Z1447⟩,⟨Z2381,(R Z5581 u90 90),Z2381,Z2381⟩,⟨Z3085,Z6490,Z3085,Z3085⟩⟩,⟨⟨Z885,Z4303,Z7458,Z885⟩,⟨(R Z1733 u36 36),(R Z5284 u102 102),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2568 113),(R Z5789 u102 102),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6660,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z1038,(R Z4564 u36 36),Z7690,Z1038⟩,⟨Z2001,(R Z5377 u36 36),Z2001,Z2001⟩,⟨(R u113 Z2732 113),(R Z5986 u68 68),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R Z6819 u68 68),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3811,Z7228,(R u1 Z211 1)⟩,⟨Z1287,Z5096,Z7841,Z1287⟩,⟨Z2241,Z5503,Z2241,Z2241⟩,⟨(R u113 Z2956 113),Z6312,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z658 79),Z4194,Z7322,(R u79 Z658 79)⟩,⟨Z1495,Z5200,Z1495,Z1495⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5650,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R (R Z3122 u108 108) u128 128),Z6528,(R (R Z3122 u108 108) u128 128),(R (R Z3122 u108 108) u128 128)⟩⟩,⟨⟨Z940,Z4350,Z7586,Z940⟩,⟨Z1800,Z5310,Z1800,Z1800⟩,⟨(R u49 Z2607 49),(R Z5808 u102 102),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u63 Z3269 63),Z6692,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z1074,(R Z4609 u102 102),Z7715,Z1074⟩,⟨(R (R Z2053 u8 8) u36 36),Z5399,(R (R Z2053 u8 8) u36 36),(R (R Z2053 u8 8) u36 36)⟩,⟨Z2769,(R Z6022 u68 68),Z2769,Z2769⟩,⟨Z3596,(R (R Z6843 u68 68) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z328 72) 79),Z3859,Z7246,(R u79 (R u72 Z328 72) 79)⟩,⟨Z1355,(R Z5118 u102 102),Z1355,Z1355⟩,⟨Z2331,(R (R (R Z5542 u36 36) u90 90) u102 102),Z2331,Z2331⟩,⟨Z2991,Z6402,Z2991,Z2991⟩⟩,⟨⟨(R u74 (R u70 Z715 70) 74),Z4238,(R Z7357 u108 108),(R u74 (R u70 Z715 70) 74)⟩,⟨(R u32 Z1514 32),Z5220,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u49 Z2510 49),(R (R Z5754 u36 36) u102 102),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3175,Z6570,Z3175,Z3175⟩⟩,⟨⟨Z970,(R Z4406 u90 90),Z7627,Z970⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5330 u36 36) u90 90),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨Z2669,Z5838,Z2669,Z2669⟩,⟨Z3353,(R Z6754 u68 68),Z3353,Z3353⟩⟩,⟨⟨(R u70 Z1110 70),Z4664,Z7747,(R u70 Z1110 70)⟩,⟨Z2108,Z5416,Z2108,Z2108⟩,⟨(R Z2802 u102 102),Z6198,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3644,(R Z6867 u68 68),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3706,Z7181,(R u65 Z27 65)⟩,⟨(R Z1179 u88 88),Z4732,Z7778,(R Z1179 u88 88)⟩,⟨Z2144,Z5449,Z2144,Z2144⟩,⟨(R u24 Z2863 24),Z6246,(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u65 Z452 65),Z3886,Z7268,(R u65 Z452 65)⟩,⟨Z1398,(R Z5158 u102 102),Z1398,Z1398⟩,⟨Z2358,(R Z5565 u90 90),Z2358,Z2358⟩,⟨(R u127 Z3049 127),Z6454,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4280 u102 102),Z7436,(R u15 Z762 15)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R Z5269 u36 36),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2540 113),(R Z5777 u36 36),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3220,Z6622,Z3220,Z3220⟩⟩,⟨⟨Z1000,Z4482,Z7671,Z1000⟩,⟨Z1932,(R Z5353 u36 36),Z1932,Z1932⟩,⟨Z2694,Z5872,Z2694,Z2694⟩,⟨Z3501,(R Z6790 u68 68),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3764,Z7200,(R u65 Z128 65)⟩,⟨Z1242,Z5076,Z7819,Z1242⟩,⟨Z2189,(R Z5479 u102 102),Z2189,Z2189⟩,⟨(R (R Z2911 u88 88) u128 128),Z6280,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4168,(R Z7284 u108 108),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1465,Z5186,Z1465,Z1465⟩,⟨Z2390,(R Z5585 u90 90),Z2390,Z2390⟩,⟨Z3092,Z6498,Z3092,Z3092⟩⟩,⟨⟨Z889,Z4310,Z7472,Z889⟩,⟨Z1737,Z5294,Z1737,Z1737⟩,⟨(R u113 Z2572 113),(R Z5793 u102 102),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u127 Z3256 127),Z6668,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z1048,(R Z4574 u36 36),Z7695,Z1048⟩,⟨Z2009,(R Z5381 u36 36),Z2009,Z2009⟩,⟨(R u113 Z2743 113),(R Z5994 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3563,(R Z6827 u68 68),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),Z3823,(R Z7233 u108 108),(R u70 (R u65 Z226 65) 70)⟩,⟨Z1293,Z5101,(R Z7846 u108 108),Z1293⟩,⟨Z2254,Z5507,Z2254,Z2254⟩,⟨Z2968,Z6320,Z2968,Z2968⟩⟩,⟨⟨Z671,Z4202,Z7340,Z671⟩,⟨Z1500,Z5204,Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5669 u36 36),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3128 63),Z6536,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z950,Z4360,(R Z7592 u108 108),Z950⟩,⟨Z1811,Z5315,Z1811,Z1811⟩,⟨(R u113 Z2621 113),(R Z5812 u102 102),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6700,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u24 Z1078 24),(R Z4616 u102 102),(R Z7724 u108 108),(R u24 Z1078 24)⟩,⟨(R u72 Z2066 72),Z5404,(R u72 Z2066 72),(R u72 Z2066 72)⟩,⟨Z2776,Z6170,Z2776,Z2776⟩,⟨Z3615,(R Z6847 u68 68),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u79 Z340 79),Z3863,Z7250,(R u79 Z340 79)⟩,⟨(R Z1364 u31 31),(R Z5128 u36 36),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2341,(R (R Z5546 u36 36) u90 90),Z2341,Z2341⟩,⟨Z3002,Z6412,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z727 15),Z4247,(R Z7378 u108 108),(R u15 Z727 15)⟩,⟨Z1519,(R (R Z5225 u36 36) u90 90),Z1519,Z1519⟩,⟨(R u49 Z2516 49),(R (R Z5758 u36 36) u102 102),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3187,Z6580,Z3187,Z3187⟩⟩,⟨⟨Z974,(R Z4414 u90 90),Z7635,Z974⟩,⟨Z1873,(R Z5334 u90 90),Z1873,Z1873⟩,⟨Z2678,Z5846,Z2678,Z2678⟩,⟨Z3451,(R (R Z6759 u68 68) u108 108),Z3451,Z3451⟩⟩,⟨⟨Z1120,Z4680,(R Z7754 u108 108),Z1120⟩,⟨Z2115,(R (R Z5421 u36 36) u90 90),Z2115,Z2115⟩,⟨Z2806,Z6210,Z2806,Z2806⟩,⟨Z3661,(R Z6873 u68 68),Z3661,Z3661⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R Z6878 u68 68),(R u1 Z6 1)⟩,⟨(R u24 Z1130 24),Z4698,(R Z7760 u108 108),(R u24 Z1130 24)⟩,⟨Z2130,(R Z5427 u90 90),Z2130,Z2130⟩,⟨(R u127 Z2834 127),Z6220,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88),Z3873,Z7255,(R (R (R u72 (R Z404 u68 68) 72) u80 80) u88 88)⟩,⟨Z1376,Z5137,Z1376,Z1376⟩,⟨Z2347,(R (R Z5551 u90 90) u102 102),Z2347,Z2347⟩,⟨(R Z3014 u90 90),(R Z6430 u108 108),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u79 Z747 79),Z4256,Z7392,(R u79 Z747 79)⟩,⟨Z1546,(R Z5231 u90 90),Z1546,Z1546⟩,⟨(R u113 Z2528 113),(R Z5765 u36 36),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3198,Z6592,Z3198,Z3198⟩⟩,⟨⟨Z980,(R Z4436 u102 102),Z7646,Z980⟩,⟨Z1911,(R Z5339 u90 90),Z1911,Z1911⟩,⟨Z2683,Z5855,Z2683,Z2683⟩,⟨Z3460,(R Z6767 u68 68),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3732,Z7189,(R u65 Z32 65)⟩,⟨(R u24 Z1186 24),(R Z5064 u102 102),Z7795,(R u24 Z1186 24)⟩,⟨Z2167,(R Z5466 u36 36),Z2167,Z2167⟩,⟨(R u24 Z2877 24),Z6256,(R u24 Z2877 24),(R u24 Z2877 24)⟩⟩,⟨⟨Z512,Z4130,(R Z7273 u108 108),Z512⟩,⟨Z1409,(R Z5163 u102 102),Z1409,Z1409⟩,⟨Z2363,(R Z5572 u90 90),Z2363,Z2363⟩,⟨(R u127 Z3061 127),Z6472,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4294,Z7442,(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5275 u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2545 49),(R Z5782 u36 36),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R Z3225 u128 128),(R Z6634 u108 108),(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨(R (R Z1019 u68 68) u88 88),Z4502,(R Z7679 u108 108),(R (R Z1019 u68 68) u88 88)⟩,⟨(R Z1947 u6 6),Z5360,(R Z1947 u6 6),(R Z1947 u6 6)⟩,⟨Z2699,(R Z5968 u68 68),Z2699,Z2699⟩,⟨Z3519,(R Z6811 u68 68),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3774,Z7220,(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1273,Z5085,Z7830,Z1273⟩,⟨Z2214,Z5491,Z2214,Z2214⟩,⟨(R u113 Z2940 113),Z6290,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z634 15),Z4180,Z7289,(R u15 Z634 15)⟩,⟨Z1481,Z5191,Z1481,Z1481⟩,⟨(R Z2398 u102 102),(R Z5614 u36 36),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3097,(R Z6514 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R Z4332 u36 36),(R Z7573 u108 108),(R (R Z914 u66 66) u90 90)⟩,⟨(R (R Z1763 u66 66) u102 102),Z5300,(R (R Z1763 u66 66) u102 102),(R (R Z1763 u66 66) u102 102)⟩,⟨(R u113 Z2577 113),(R Z5800 u102 102),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3261 127),(R Z6678 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z1057,(R Z4586 u36 36),Z7705,Z1057⟩,⟨Z2028,(R Z5386 u102 102),Z2028,Z2028⟩,⟨Z2755,(R Z6008 u68 68),Z2755,Z2755⟩,⟨Z3575,(R (R Z6834 u68 68) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3831,Z7239,(R u65 Z238 65)⟩,⟨Z1303,(R Z5109 u90 90),Z1303,Z1303⟩,⟨Z2300,(R Z5520 u90 90),Z2300,Z2300⟩,⟨Z2981,Z6336,Z2981,Z2981⟩⟩,⟨⟨(R (R Z696 u6 6) u10 10),(R Z4216 u36 36),(R Z7348 u108 108),(R (R Z696 u6 6) u10 10)⟩,⟨Z1505,Z5209,Z1505,Z1505⟩,⟨Z2477,(R Z5678 u102 102),Z2477,Z2477⟩,⟨(R u127 Z3153 127),Z6556,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z962,(R (R Z4382 u36 36) u90 90),Z7602,Z962⟩,⟨Z1817,Z5321,Z1817,Z1817⟩,⟨(R u113 Z2633 113),Z5820,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3322,Z6710,Z3322,Z3322⟩⟩,⟨⟨(R u24 Z1087 24),Z4640,Z7729,(R u24 Z1087 24)⟩,⟨(R Z2077 u102 102),Z5409,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨Z2783,Z6184,Z2783,Z2783⟩,⟨Z3632,(R Z6857 u68 68),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,(R Z6883 u68 68),(R u1 Z12 1)⟩,⟨Z1142,Z4710,Z7766,Z1142⟩,⟨Z2135,Z5431,Z2135,Z2135⟩,⟨(R u127 Z2846 127),Z6228,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3879,(R Z7260 u108 108),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1389,(R Z5151 u36 36),Z1389,Z1389⟩,⟨Z2351,(R (R Z5556 u90 90) u102 102),Z2351,Z2351⟩,⟨Z3018,Z6438,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z751 79),Z4262,Z7421,(R u79 Z751 79)⟩,⟨(R Z1550 u96 96),(R Z5237 u36 36),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2532 113),(R Z5770 u36 36),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3202,Z6600,Z3202,Z3202⟩⟩,⟨⟨Z984,Z4456,Z7653,Z984⟩,⟨(R Z1922 u102 102),Z5344,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2687,Z5863,Z2687,Z2687⟩,⟨Z3489,(R Z6775 u68 68),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3756,Z7193,(R u1 Z45 1)⟩,⟨(R u24 Z1195 24),Z5069,Z7806,(R u24 Z1195 24)⟩,⟨(R u74 Z2171 74),(R Z5470 u36 36),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2888,Z6264,Z2888,Z2888⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4142,Z7277,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u76 Z1430 76),Z5173,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2375,(R Z5577 u90 90),Z2375,Z2375⟩,⟨Z3071,Z6480,Z3071,Z3071⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4300,Z7450,(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5280 u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2549 49),(R Z5786 u36 36),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u63 Z3232 63),Z6648,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z1023,Z4512,Z7686,Z1023⟩,⟨Z1978,(R Z5374 u36 36),Z1978,Z1978⟩,⟨(R u49 Z2719 49),(R Z5980 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R Z6815 u68 68),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u36 36),Z3799,Z7225,(R (R (R Z167 u8 8) u12 12) u36 36)⟩,⟨(R Z1283 u90 90),Z5090,(R Z7836 u108 108),(R Z1283 u90 90)⟩,⟨(R Z2237 u108 108),Z5500,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u113 Z2952 113),Z6306,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z648 79),Z4188,Z7296,(R u79 Z648 79)⟩,⟨Z1492,Z5196,Z1492,Z1492⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5621 u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R (R Z3118 u108 108) u128 128),Z6522,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨Z935,Z4340,Z7581,Z935⟩,⟨(R Z1789 u36 36),Z5307,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2596 49),(R Z5804 u102 102),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u63 Z3266 63),(R Z6686 u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z1070,(R Z4602 u102 102),Z7710,Z1070⟩,⟨Z2033,Z5393,Z2033,Z2033⟩,⟨Z2765,(R Z6016 u68 68),Z2765,Z2765⟩,⟨Z3591,(R Z6838 u68 68),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u72 (R u70 Z287 70) 72),Z3849,(R Z7243 u108 108),(R u72 (R u70 Z287 70) 72)⟩,⟨(R Z1314 u10 10),(R Z5113 u90 90),(R Z1314 u10 10),(R Z1314 u10 10)⟩,⟨Z2319,(R Z5529 u90 90),Z2319,Z2319⟩,⟨Z2988,Z6344,Z2988,Z2988⟩⟩,⟨⟨(R u70 Z705 70),Z4228,Z7352,(R u70 Z705 70)⟩,⟨(R u32 Z1511 32),Z5214,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5704,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨(R u127 Z3164 127),Z6564,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z966,(R Z4398 u90 90),Z7617,Z966⟩,⟨Z1856,Z5326,Z1856,Z1856⟩,⟨Z2647,Z5826,Z2647,Z2647⟩,⟨Z3341,(R Z6751 u68 68),Z3341,Z3341⟩⟩,⟨⟨Z1107,Z4656,(R Z7736 u108 108),Z1107⟩,⟨Z2095,Z5413,Z2095,Z2095⟩,⟨Z2794,Z6192,Z2794,Z2794⟩,⟨Z3639,(R (R Z6864 u68 68) u108 108),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,Z7178,(R u65 Z24 65)⟩,⟨Z1174,Z4720,Z7773,Z1174⟩,⟨Z2139,Z5440,Z2139,Z2139⟩,⟨(R u127 Z2852 127),Z6236,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z447 65),Z3883,Z7264,(R u65 Z447 65)⟩,⟨Z1394,(R Z5155 u36 36),Z1394,Z1394⟩,⟨Z2355,(R Z5562 u90 90),Z2355,Z2355⟩,⟨(R u63 Z3025 63),Z6446,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4275 u36 36),Z7432,(R u79 Z755 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5254,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2536 113),(R Z5774 u36 36),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3211,(R Z6612 u108 108),Z3211,Z3211⟩⟩,⟨⟨(R u24 Z988 24),Z4468,Z7667,(R u24 Z988 24)⟩,⟨Z1927,Z5349,Z1927,Z1927⟩,⟨Z2691,Z5868,Z2691,Z2691⟩,⟨Z3496,(R Z6783 u68 68),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,(R Z7197 u108 108),(R u1 Z104 1)⟩,⟨Z1235,Z5073,(R Z7811 u108 108),Z1235⟩,⟨(R u74 Z2181 74),(R Z5476 u102 102),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨(R (R Z2907 u88 88) u128 128),(R Z6274 u108 108),(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4154 u102 102),Z7281,(R u79 Z555 79)⟩,⟨Z1452,Z5179,Z1452,Z1452⟩,⟨Z2384,(R Z5582 u90 90),Z2384,Z2384⟩,⟨Z3086,Z6492,Z3086,Z3086⟩⟩,⟨⟨Z886,Z4304,Z7459,Z886⟩,⟨(R Z1734 u36 36),Z5288,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2569 113),(R Z5790 u102 102),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3253 127),Z6662,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z1044,(R Z4566 u36 36),(R Z7692 u108 108),Z1044⟩,⟨Z2002,(R Z5378 u36 36),Z2002,Z2002⟩,⟨(R u113 Z2733 113),(R Z5988 u68 68),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,(R Z6821 u68 68),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3813,Z7229,(R u1 Z213 1)⟩,⟨Z1289,Z5098,Z7842,Z1289⟩,⟨Z2243,Z5504,Z2243,Z2243⟩,⟨(R u113 Z2958 113),Z6314,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4196,Z7330,(R u79 Z659 79)⟩,⟨Z1496,Z5201,Z1496,Z1496⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5663 u36 36) u102 102),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R Z3123 u108 108) u128 128),Z6530,(R (R Z3123 u108 108) u128 128),(R (R Z3123 u108 108) u128 128)⟩⟩,⟨⟨Z941,Z4354,Z7587,Z941⟩,⟨Z1801,Z5311,Z1801,Z1801⟩,⟨(R u49 Z2608 49),(R Z5809 u102 102),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u63 Z3270 63),Z6694,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z1075,(R Z4610 u102 102),Z7716,Z1075⟩,⟨Z2062,Z5400,Z2062,Z2062⟩,⟨Z2773,(R Z6024 u68 68),Z2773,Z2773⟩,⟨Z3602,(R Z6844 u68 68),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u79 (R u72 Z331 72) 79),Z3860,Z7247,(R u79 (R u72 Z331 72) 79)⟩,⟨Z1356,Z5121,Z1356,Z1356⟩,⟨Z2338,(R (R Z5543 u36 36) u90 90),Z2338,Z2338⟩,⟨Z2992,Z6406,Z2992,Z2992⟩⟩,⟨⟨(R u74 Z716 74),Z4240,Z7360,(R u74 Z716 74)⟩,⟨(R u32 Z1515 32),Z5221,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u49 Z2511 49),(R (R Z5755 u36 36) u102 102),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3177,Z6572,Z3177,Z3177⟩⟩,⟨⟨(R u24 Z971 24),(R Z4408 u90 90),Z7629,(R u24 Z971 24)⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5331 u90 90) u102 102),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2670 u36 36),Z5840,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3355,(R Z6755 u68 68),Z3355,Z3355⟩⟩,⟨⟨Z1111,Z4668,(R Z7749 u108 108),Z1111⟩,⟨Z2110,Z5417,Z2110,Z2110⟩,⟨(R Z2803 u102 102),Z6200,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3647,(R Z6868 u68 68),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R Z7183 u108 108),(R u65 Z28 65)⟩,⟨(R Z1180 u88 88),Z5057,Z7780,(R Z1180 u88 88)⟩,⟨Z2147,Z5450,Z2147,Z2147⟩,⟨Z2871,Z6248,Z2871,Z2871⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z4122,Z7269,(R u76 (R u74 Z486 74) 76)⟩,⟨(R u32 Z1399 32),(R Z5159 u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2359,(R Z5566 u90 90),Z2359,Z2359⟩,⟨(R u127 Z3050 127),Z6456,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4282,Z7437,(R u32 (R u15 Z768 15) 32)⟩,⟨Z1659,(R Z5271 u36 36),Z1659,Z1659⟩,⟨Z2541,(R Z5778 u36 36),Z2541,Z2541⟩,⟨Z3221,Z6624,Z3221,Z3221⟩⟩,⟨⟨Z1005,Z4488,Z7672,Z1005⟩,⟨Z1935,(R Z5354 u102 102),Z1935,Z1935⟩,⟨Z2695,Z5915,Z2695,Z2695⟩,⟨Z3503,(R Z6791 u68 68),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,Z7201,(R u65 Z129 65)⟩,⟨Z1251,(R Z5078 u36 36),(R Z7823 u108 108),Z1251⟩,⟨Z2191,Z5484,Z2191,Z2191⟩,⟨Z2912,Z6282,Z2912,Z2912⟩⟩,⟨⟨(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108),Z4172,(R Z7285 u108 108),(R (R (R u76 (R Z616 u68 68) 76) u80 80) u108 108)⟩,⟨(R Z1470 u31 31),Z5187,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2393,(R Z5586 u90 90),Z2393,Z2393⟩,⟨Z3093,Z6500,Z3093,Z3093⟩⟩,⟨⟨Z903,Z4312,(R Z7481 u108 108),Z903⟩,⟨Z1752,Z5295,Z1752,Z1752⟩,⟨(R u113 Z2573 113),(R Z5796 u102 102),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u127 Z3257 127),Z6670,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z1049,(R Z4576 u36 36),Z7696,Z1049⟩,⟨Z2019,(R Z5382 u102 102),Z2019,Z2019⟩,⟨(R u113 Z2744 113),(R Z5996 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3564,(R Z6828 u68 68),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z227 65) 70),Z3826,Z7235,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1295,(R Z5103 u90 90),(R Z7848 u108 108),Z1295⟩,⟨(R (R Z2264 u12 12) u36 36),Z5508,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z2969,Z6328,Z2969,Z2969⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4204,Z7341,(R (R Z692 u6 6) u10 10)⟩,⟨(R u32 Z1501 32),Z5205,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2454,(R Z5670 u36 36),Z2454,Z2454⟩,⟨(R u63 Z3140 63),Z6540,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z951,Z4362,Z7593,Z951⟩,⟨Z1812,(R Z5317 u36 36),Z1812,Z1812⟩,⟨(R u113 Z2622 113),(R Z5813 u102 102),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6702,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u24 Z1080 24),(R Z4619 u102 102),(R Z7725 u108 108),(R u24 Z1080 24)⟩,⟨Z2073,Z5405,Z2073,Z2073⟩,⟨Z2777,Z6172,Z2777,Z2777⟩,⟨Z3616,(R (R Z6851 u68 68) u108 108),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u79 Z343 79),Z3864,Z7251,(R u79 Z343 79)⟩,⟨(R Z1366 u31 31),Z5131,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2342,(R (R Z5547 u36 36) u90 90),Z2342,Z2342⟩,⟨Z3003,Z6414,Z3003,Z3003⟩⟩,⟨⟨(R u15 Z728 15),Z4248,Z7381,(R u15 Z728 15)⟩,⟨Z1525,(R (R Z5226 u90 90) u102 102),Z1525,Z1525⟩,⟨(R u49 Z2524 49),(R (R Z5759 u36 36) u102 102),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3194,(R Z6582 u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u24 Z975 24),(R Z4416 u90 90),(R Z7638 u108 108),(R u24 Z975 24)⟩,⟨Z1874,(R Z5335 u90 90),Z1874,Z1874⟩,⟨Z2679,Z5847,Z2679,Z2679⟩,⟨Z3452,(R Z6760 u68 68),Z3452,Z3452⟩⟩,⟨⟨(R u70 Z1121 70),Z4684,Z7755,(R u70 Z1121 70)⟩,⟨Z2116,(R (R Z5422 u90 90) u102 102),Z2116,Z2116⟩,⟨(R u63 Z2811 63),Z6212,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3663,(R (R Z6874 u68 68) u108 108),Z3663,Z3663⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37450 ok37450)
