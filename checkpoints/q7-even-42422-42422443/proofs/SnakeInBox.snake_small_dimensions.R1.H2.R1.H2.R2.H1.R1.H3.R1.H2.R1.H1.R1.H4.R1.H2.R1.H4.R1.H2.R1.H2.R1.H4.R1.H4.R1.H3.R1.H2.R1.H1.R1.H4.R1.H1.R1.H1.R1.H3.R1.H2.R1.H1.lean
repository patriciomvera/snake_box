import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s25452 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3383707) (lf 57349) (lf 57349)) (node (lf 31338833158153) (lf 9298239956233342550032) (lf 31338833158153) (lf 31338833158153)) (node (lf 6241738821) (lf 981901273442500692) (lf 6241738821) (lf 6241738821)) (node (lf 16175194343) (lf 1098987168514752524) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624369291) (lf 954870333855924252) (lf 13624369291) (lf 13624369291)) (node (lf 92487031319406406334308386) (lf 8855211860285916020764) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 46734814781461) (lf 12819005460) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 127550328635428) (lf 16577650871) (lf 16577650871))) (node (node (lf 1237015) (lf 107214598504502) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 927833887450071080) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057749) (lf 107758515421244) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105473) (lf 120959835799626) (lf 2105473) (lf 2105473))) (node (node (lf 1319063) (lf 756683904919994384) (lf 1319063) (lf 1319063)) (node (lf 95509714830349899516968988) (lf 837768494790950964) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 7047274535) (lf 8117315064743311228936) (lf 7047274535) (lf 7047274535)) (lf 3375425))) (node (node (node (lf 1335443) (lf 837759150552727568) (lf 1335443) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 927833887449874456) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 105014769737770) (lf 1695823) (lf 1695823)) (node (lf 132507124990184) (lf 108861583835156) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11745239183) (lf 107213658980392) (lf 11745239183) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 8855274910680699322396) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 16443416773) (lf 111063492804644) (lf 16443416773) (lf 16443416773)) (node (lf 16980598971) (lf 11140562982) (lf 16980598971) (lf 16980598971))) (node (node (lf 10330428900450345598984) (lf 1135014320964337722) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 66524816023605) (lf 1134999473396383784) (lf 66524816023605) (lf 66524816023605)) (node (lf 138553297895580) (lf 909835982755938374) (lf 138553297895580) (lf 138553297895580)) (node (lf 3285391) (lf 909828284765143096) (lf 3285391) (lf 3285391))) (node (node (lf 2214797329) (lf 6346436645261274316816) (lf 2214797329) (lf 2214797329)) (node (lf 581699) (lf 98964100350004) (lf 581699) (lf 581699)) (node (lf 13282196222757368004648) (lf 1044909887320457224) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3342663))) (node (node (node (lf 13221666949) (lf 107213658325016) (lf 13221666949) (lf 13221666949)) (node (lf 33538124898317) (lf 927841584031383576) (lf 33538124898317) (lf 33538124898317)) (node (lf 925775) (lf 882810539452432392) (lf 925775) (lf 925775)) (node (lf 16846315699) (lf 8117450179329202356244) (lf 16846315699) (lf 16846315699))) (node (node (lf 10738606216) (lf 1135001675037114412) (lf 10738606216) (lf 10738606216)) (node (lf 31339638464533) (lf 8855401011470265925660) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134423) (lf 1062954526829281322) (lf 14430134423) (lf 14430134423)) (node (lf 139105067180253) (lf 101167015591986) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 8043618171440365453450) (lf 1080977171206242382) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32439015923739) (lf 819749698234925100) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990885) (lf 1098993770618060882) (lf 1990885) (lf 1990885)) (node (lf 3359007) (lf 990900775847247932) (lf 3359007) (lf 3359007))) (node (node (lf 88253503491431971867082756) (lf 9297933711458680799248) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14430101703) (lf 102261024358458) (lf 14430101703) (lf 14430101703)) (node (lf 15906726091) (lf 120952453365772) (lf 15906726091) (lf 15906726091)) (lf 3440993))) (node (node (node (lf 22541666230281) (lf 10939531288) (lf 22541666230281) (lf 22541666230281)) (node (lf 25841409253391) (lf 138546787385368) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 105014769303564) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104664461525) (lf 13288128548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 46731190542357) (lf 107214464090164) (lf 46731190542357) (lf 46731190542357)) (node (lf 134152768102548) (lf 8855211866882985787432) (lf 134152768102548) (lf 134152768102548)) (node (lf 120410684874907) (lf 15839256684) (lf 120410684874907) (lf 120410684874907)) (node (lf 974911) (lf 14764703804) (lf 974911) (lf 974911))) (node (node (lf 87971467575444) (lf 117660831383638) (lf 87971467575444) (lf 87971467575444)) (node (lf 33539064504349) (lf 9298086849239174463532) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258181) (lf 1098953083653816328) (lf 7047258181) (lf 7047258181)) (node (lf 3391789) (lf 8117513259410799607882) (lf 3391789) (lf 3391789))) (node (node (lf 127004935774343) (lf 79172890787856) (lf 127004935774343) (lf 127004935774343)) (node (lf 1908873) (lf 1135020364117164096) (lf 1908873) (lf 1908873)) (node (lf 132507057823917) (lf 16375513100) (lf 132507057823917) (lf 132507057823917)) (lf 3277173)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107212852977692) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101716168335497) (lf 837755296490422296) (lf 101716168335497) (lf 101716168335497)) (node (lf 6241738765) (lf 981902372954128470) (lf 6241738765) (lf 6241738765)) (node (lf 16040943791) (lf 1044956066809085964) (lf 16040943791) (lf 16040943791))) (node (node (lf 3020038157) (lf 107212853477404) (lf 3020038157) (lf 3020038157)) (node (lf 100617462112403) (lf 6862999529118679597084) (lf 100617462112403) (lf 100617462112403)) (node (lf 64327672045589) (lf 891794096455729172) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 1098986069003108388) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5838921751) (lf 927843788759089210) (lf 5838921751) (lf 5838921751)) (node (lf 35737953558581) (lf 1134999473396121640) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057693) (lf 127550328922172) (lf 68725987057693) (lf 68725987057693)) (node (lf 8658034801) (lf 129756465823826) (lf 8658034801) (lf 8658034801))) (node (node (lf 1269911) (lf 79169132363792) (lf 1269911) (lf 1269911)) (node (lf 516151) (lf 98962489475124) (lf 516151) (lf 516151)) (node (lf 15638257863) (lf 101164197019656) (lf 15638257863) (lf 15638257863)) (lf 3506497))) (node (node (node (lf 872488965) (lf 927848735286345744) (lf 872488965) (lf 872488965)) (node (lf 102815948431499) (lf 1134999473395925016) (lf 102815948431499) (lf 102815948431499)) (node (lf 61028197556295) (lf 108864469721158) (lf 61028197556295) (lf 61028197556295)) (node (lf 1990771) (lf 129752305074196) (lf 1990771) (lf 1990771))) (node (node (lf 11745222791) (lf 819749701120606252) (lf 11745222791) (lf 11745222791)) (node (lf 31339638579237) (lf 954848888547180572) (lf 31339638579237) (lf 31339638579237)) (node (lf 121510330671253) (lf 127556167467044) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846250171) (lf 127554489745446) (lf 16846250171) (lf 16846250171))) (node (node (lf 6107144219) (lf 119857706909760) (lf 6107144219) (lf 6107144219)) (node (lf 35737953443865) (lf 6862999537914772619308) (lf 35737953443865) (lf 35737953443865)) (node (lf 778327) (lf 990900776048754758) (lf 778327) (lf 778327)) (node (lf 3293449) (lf 7453367412465659838520) (lf 3293449) (lf 3293449))) (node (node (lf 6509830161) (lf 7600815242275805528080) (lf 6509830161) (lf 6509830161)) (node (lf 1663171) (lf 927841584031465526) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 8560280116893024223240) (lf 132506789404841) (lf 132506789404841)) (lf 3342675))) (node (node (node (lf 2617319431) (lf 107214463729688) (lf 2617319431) (lf 2617319431)) (node (lf 59927477723173) (lf 113254932676632) (lf 59927477723173) (lf 59927477723173)) (node (lf 7583948817) (lf 909832137216704520) (lf 7583948817) (lf 7583948817)) (node (lf 68727597867123) (lf 9002956945263654748180) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422740499) (lf 981891932828155950) (lf 3422740499) (lf 3422740499)) (node (lf 64325524299813) (lf 9298140883638609985564) (lf 64325524299813) (lf 64325524299813)) (node (lf 9076798001593970114710) (lf 13154902084) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139104664527069) (lf 129754318340146) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143888187405) (lf 963886881576763476) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 8855274919476792344620) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990887) (lf 1062977062656868447) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 990907372917112892) (lf 3178789) (lf 3178789))) (node (node (lf 88255274414894044026257412) (lf 8855247882485865283600) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 14430036103) (lf 927843784262795322) (lf 14430036103) (lf 14430036103)) (node (lf 16846250187) (lf 11408850956) (lf 16846250187) (lf 16846250187)) (lf 3162467))) (node (node (node (lf 9740061028098951421956) (lf 138551552344088) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 11142328850567594852366) (lf 6862945485923151052828) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410953375891) (lf 6375833612) (lf 120410953375891) (lf 120410953375891)) (node (lf 1135041812513980596) (lf 16375513124) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 99516339626131) (lf 837769597188259894) (lf 99516339626131) (lf 99516339626131)) (node (lf 93696104730989123407855638) (lf 6715425583125804515368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9224371956933029609626) (lf 882810542271004722) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105591) (lf 108864805060676) (lf 2105591) (lf 2105591))) (node (node (lf 120956816408724) (lf 119859854639194) (lf 120956816408724) (lf 120956816408724)) (node (lf 68723570860061) (lf 1135001672419639340) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852564549) (lf 8117233999950018412552) (lf 7852564549) (lf 7852564549)) (lf 3227955)) (node (node (lf 6715398561535624495238) (lf 8855364976076177129488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 7181393995) (lf 131948912312384) (lf 7181393995) (lf 7181393995)) (node (lf 9298240007368016167084) (lf 909828284765110284) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3424633)))) (node (node (node (node (lf 1335429) (lf 89619861536784) (lf 1335429) (lf 1335429)) (node (lf 101166412513416) (lf 981870486713761816) (lf 101166412513416) (lf 101166412513416)) (node (lf 565261) (lf 1080983764853325914) (lf 565261) (lf 565261)) (node (lf 8855513644349823500462) (lf 801722100888141844) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 1134996726765027356) (lf 1171471) (lf 1171471)) (node (lf 133602810945683) (lf 8855247889082935050268) (lf 133602810945683) (lf 133602810945683)) (node (lf 16443416787) (lf 990873288258060308) (lf 16443416787) (lf 16443416787)) (node (lf 13872528070710125199416) (lf 1098989367538040868) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14429642887) (lf 963872585778118714) (lf 14429642887) (lf 14429642887)) (node (lf 35737953558569) (lf 927833890268758056) (lf 35737953558569) (lf 35737953558569)) (node (lf 139103053766869) (lf 909834883244310596) (lf 139103053766869) (lf 139103053766869)) (node (lf 8657969217) (lf 134155183489116) (lf 8657969217) (lf 8657969217))) (node (node (lf 1237135) (lf 6198808649475800924176) (lf 1237135) (lf 1237135)) (node (lf 1564847) (lf 7822347327737772490804) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 127552476479496) (lf 16577781959) (lf 16577781959)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 89619862126608) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695816810658) (lf 94564442800152) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 131405532717199) (lf 666607518017028104) (lf 131405532717199) (lf 131405532717199)) (node (lf 7718199347) (lf 7305739396888977145876) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 927848737165393964) (lf 1187857) (lf 1187857)) (node (lf 33538661834773) (lf 1134992876326354972) (lf 33538661834773) (lf 33538661834773)) (node (lf 65426781003847) (lf 134153237332004) (lf 65426781003847) (lf 65426781003847)) (node (lf 68727329366109) (lf 8560118003799113007142) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10537361547) (lf 131954482479168) (lf 10537361547) (lf 10537361547)) (node (lf 101717107974313) (lf 7896017206044386557996) (lf 101717107974313) (lf 101717107974313)) (node (lf 1827023) (lf 1098987173548294214) (lf 1827023) (lf 1827023)) (node (lf 3293461) (lf 9002902921859335503928) (lf 3293461) (lf 3293461))) (node (node (lf 1335331) (lf 9297915697060171284496) (lf 1335331) (lf 1335331)) (node (lf 14295801989) (lf 927841586850152502) (lf 14295801989) (lf 14295801989)) (node (lf 16175145129) (lf 81367887151116) (lf 16175145129) (lf 16175145129)) (lf 3490135))) (node (node (node (lf 10134560903) (lf 107214866432024) (lf 10134560903) (lf 10134560903)) (node (lf 11068532865973856059404) (lf 113256140750872) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 7584096273) (lf 1044909887320743944) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867061) (lf 91263491948580) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 12013707411) (lf 1135002774548742190) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025331) (lf 1080949680529866780) (lf 134702591025331) (lf 134702591025331)) (node (lf 51133398278219) (lf 13557555274) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606910172) (lf 115461069619256) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 51131384569869) (lf 1080980469741125716) (lf 51131384569869) (lf 51131384569869)) (node (lf 1126004372998078618) (lf 954857684640202796) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1925315) (lf 74769206706184) (lf 1925315) (lf 1925315)) (node (lf 3326245) (lf 8707773037675025088580) (lf 3326245) (lf 3326245))) (node (node (lf 56628540203047) (lf 819734303461523472) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630405) (lf 963872581281824826) (lf 1630405) (lf 1630405)) (node (lf 68726792478765) (lf 12348489740) (lf 68726792478765) (lf 68726792478765)) (lf 3211625))) (node (node (node (lf 11342520453) (lf 878297595318222876) (lf 11342520453) (lf 11342520453)) (node (lf 131403384938639) (lf 8855193845887406506012) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 111063492804620) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 2023543) (lf 101159096746020) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 927848737836482614) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669491) (lf 8855247895680004816936) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321755) (lf 945860937054306354) (lf 6510321755) (lf 6510321755)) (node (lf 2056439) (lf 127556503011396) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 131954482479200) (lf 270351) (lf 270351)) (node (lf 35738221912093) (lf 954858784957300782) (lf 35738221912093) (lf 35738221912093)) (node (lf 16443580645) (lf 74770817515528) (lf 16443580645) (lf 16443580645)) (lf 3424567)) (node (node (lf 8486322024707295297670) (lf 963849491537641488) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 981897982089117834) (lf 954876377143345230) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1135039063399366828) (lf 120952453562380) (lf 1135039063399366828) (lf 1135039063399366828)) (lf 3187075)))) (node (node (node (node (lf 1335431) (lf 774708755769425936) (lf 1335431) (lf 1335431)) (node (lf 1044936279962468488) (lf 774711497837576216) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 7315628101) (lf 131949449314400) (lf 7315628101) (lf 7315628101)) (node (lf 132507192107241) (lf 97866467393556) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 3154239495) (lf 92369916002344) (lf 3154239495) (lf 3154239495)) (node (lf 133603213598867) (lf 819740902141902876) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470319301) (lf 105015708942372) (lf 134704470319301) (lf 134704470319301)) (node (lf 8255135803) (lf 93469628776486) (lf 8255135803) (lf 8255135803))) (node (node (lf 31337759285257) (lf 107214866743354) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136297) (lf 981877084186689576) (lf 66524279136297) (lf 66524279136297)) (node (lf 138553297944788) (lf 1044942872669577284) (lf 138553297944788) (lf 138553297944788)) (node (lf 3162371) (lf 828760191998033970) (lf 3162371) (lf 3162371))) (node (node (lf 2214830105) (lf 702640711002193936) (lf 2214830105) (lf 2214830105)) (node (lf 11806492703664705601568) (lf 954862083492184116) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1908841) (lf 8117396129536604045320) (lf 1908841) (lf 1908841)) (lf 3162439))) (node (node (node (lf 4630683653) (lf 89619862323216) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 98960341893144) (lf 1417261) (lf 1417261)) (node (lf 1071978770998050958) (lf 9127583752) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 945837291111677972) (lf 16443662515) (lf 16443662515))) (node (node (lf 87970662170760) (lf 94568939520044) (lf 87970662170760) (lf 87970662170760)) (node (lf 64324987412501) (lf 8043735265026314502172) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672278) (lf 882810541734133802) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672658419772) (lf 101166478721066) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111123) (lf 963883583041880142) (lf 14698111123) (lf 14698111123)) (node (lf 12416630952) (lf 810742498980167724) (lf 12416630952) (lf 12416630952)) (node (lf 942181) (lf 1062960569982378058) (lf 942181) (lf 942181)) (node (lf 3490073) (lf 990899676335603772) (lf 3490073) (lf 3490073))) (node (node (lf 417827) (lf 7822194185559232315408) (lf 417827) (lf 417827)) (node (lf 12027736550504854511682) (lf 100063611977782) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8255266859) (lf 4026826764) (lf 8255266859) (lf 8255266859)) (lf 3539291))) (node (node (node (lf 11208417415) (lf 116561319460888) (lf 11208417415) (lf 11208417415)) (node (lf 15839109290) (lf 119853210615832) (lf 15839109290) (lf 15839109290)) (node (lf 102158438020456222141603906) (lf 105013292728332) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 112434676543674628493180980) (lf 11945787428) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161436819) (lf 927848737702264884) (lf 14161436819) (lf 14161436819)) (node (lf 134152768102578) (lf 774711499179786280) (lf 134152768102578) (lf 134152768102578)) (node (lf 121510733439179) (lf 14764728412) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 134152767569976) (lf 1056863) (lf 1056863))) (node (node (lf 85837127663780156267462668) (lf 981902379597906006) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026797) (lf 94566053576748) (lf 35738222026797) (lf 35738222026797)) (node (lf 8929278100447367282850) (lf 882780298318807048) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162411) (lf 9003002007648207601732) (lf 3162411) (lf 3162411))) (node (node (lf 96218610196615) (lf 927820693310537744) (lf 96218610196615) (lf 96218610196615)) (node (lf 1630345) (lf 1135009369001033786) (lf 1630345) (lf 1630345)) (node (lf 139104396091627) (lf 13556596748) (lf 139104396091627) (lf 139104396091627)) (lf 3457393))) (node (node (node (lf 5033517067) (lf 837759151358033948) (lf 5033517067) (lf 5033517067)) (node (lf 1071961176664227982) (lf 7600833263271384809500) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 127550328922124) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 1098979471933243428) (lf 16577880279) (lf 16577880279))) (node (node (lf 954848892909928580) (lf 981891933365026870) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 135801968418983) (lf 837761893963087912) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389369947) (lf 1098983324385181746) (lf 8389369947) (lf 8389369947)) (node (lf 2023615) (lf 127556637229126) (lf 2023615) (lf 2023615))) (node (node (lf 516119) (lf 138551552344160) (lf 516119) (lf 516119)) (node (lf 68723570810925) (lf 837768491032854580) (lf 68723570810925) (lf 68723570810925)) (node (lf 16443547845) (lf 1062924286098178056) (lf 16443547845) (lf 16443547845)) (lf 3506491)) (node (node (lf 57727112241189) (lf 1080943082923098128) (lf 57727112241189) (lf 57727112241189)) (node (lf 614469) (lf 113257751511118) (lf 614469) (lf 614469)) (node (lf 7584210991) (lf 990899676335603724) (lf 7584210991) (lf 7584210991)) (lf 3441021))))) (node (node (node (node (node (lf 90117) (lf 3408255) (lf 90117) (lf 90117)) (node (lf 57728185999397) (lf 1134986279257047056) (lf 57728185999397) (lf 57728185999397)) (node (lf 7315480645) (lf 1080980466318442580) (lf 7315480645) (lf 7315480645)) (node (lf 16175194319) (lf 990902974870536204) (lf 16175194319) (lf 16175194319))) (node (node (lf 13624500363) (lf 963877533110681628) (lf 13624500363) (lf 13624500363)) (node (lf 92487031301390908245950482) (lf 774704905868115996) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327135158293) (lf 14966489108) (lf 64327135158293) (lf 64327135158293)) (node (lf 1112522164304265398) (lf 134148203708452) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1677910035) (lf 1135007172595253302) (lf 1677910035) (lf 1677910035)) (node (lf 9076653869361651826838) (lf 92365419708456) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332555767837) (lf 108864469516348) (lf 53332555767837) (lf 53332555767837)) (node (lf 8658067577) (lf 127556905664586) (lf 8658067577) (lf 8658067577))) (node (node (lf 1319055) (lf 774698303697911824) (lf 1319055) (lf 1319055)) (node (lf 1564735) (lf 9297996781644673400884) (lf 1564735) (lf 1564735)) (node (lf 6912794663) (lf 8560036922513145774088) (lf 6912794663) (lf 6912794663)) (lf 3408193))) (node (node (node (lf 1597587) (lf 89619861864464) (lf 1597587) (lf 1597587)) (node (lf 102816082665643) (lf 92365419511832) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 105015306608690) (lf 5302214727) (lf 5302214727)) (node (lf 140753663541484) (lf 115458653700116) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13892722831) (lf 1134999476013858856) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 837755300651417628) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14295802005) (lf 111057050353700) (lf 14295802005) (lf 14295802005)) (node (lf 16846315739) (lf 107763280150566) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330428900450345582600) (lf 113260637044800) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 31339638497305) (lf 1080956277599633448) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826911) (lf 945864786217418822) (lf 1826911) (lf 1826911)) (node (lf 3293443) (lf 945857082320977976) (lf 3293443) (lf 3293443))) (node (node (lf 4362346521) (lf 6641584550441164013584) (lf 4362346521) (lf 4362346521)) (node (lf 680003) (lf 1135006070466150452) (lf 680003) (lf 680003)) (node (lf 13282196226605860044840) (lf 7748542312855034740744) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3162451))) (node (node (node (lf 107762072748165) (lf 94568939094040) (lf 107762072748165) (lf 107762072748165)) (node (lf 59927477723179) (lf 100062001020952) (lf 59927477723179) (lf 59927477723179)) (node (lf 647185) (lf 882780300131205128) (lf 647185) (lf 647185)) (node (lf 16309182643) (lf 9002893894868871446548) (lf 16309182643) (lf 16309182643))) (node (node (lf 1812111379) (lf 837765199141748782) (lf 1812111379) (lf 1812111379)) (node (lf 64325255864357) (lf 981870487116922908) (lf 64325255864357) (lf 64325255864357)) (node (lf 16577650887) (lf 1098983323848310826) (lf 16577650887) (lf 16577650887)) (node (lf 141304224719085) (lf 11945869362) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 1080977173353726030) (lf 1286173) (lf 1286173)) (node (lf 67623924949035) (lf 837764092986343468) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876163) (lf 1044956066809110620) (lf 1876163) (lf 1876163)) (node (lf 3440927) (lf 990902974870536252) (lf 3440927) (lf 3440927))) (node (node (lf 88255274414894044227608610) (lf 810727102059282448) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 15503843527) (lf 1080966172667019322) (lf 15503843527) (lf 15503843527)) (node (lf 15906726059) (lf 127550328438796) (lf 15906726059) (lf 15906726059)) (lf 3490145))) (node (node (node (lf 9740061023700435124228) (lf 13087014936) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 61026049810471) (lf 131949449314328) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605361361107) (lf 93464864047116) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104664461493) (lf 14764703780) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 46732801155093) (lf 1080962877555081268) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 774711502937882664) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 15838576735) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 909407) (lf 15570108476) (lf 909407) (lf 909407))) (node (node (lf 990879889489084564) (lf 1135024766928781398) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 68723570860085) (lf 981879283209945132) (lf 68723570860085) (lf 68723570860085)) (node (lf 7047258149) (lf 666607514057605128) (lf 7047258149) (lf 7047258149)) (node (lf 3457325) (lf 8707854105766852788298) (lf 3457325) (lf 3457325))) (node (node (lf 100617059360903) (lf 1134986279256588304) (lf 100617059360903) (lf 100617059360903)) (node (lf 127556637982856) (lf 1135023662652096576) (lf 127556637982856) (lf 127556637982856)) (node (lf 139104396091565) (lf 1044932977064558604) (lf 139104396091565) (lf 139104396091565)) (lf 3309941)))) (node (node (node (node (lf 1106053) (lf 107214597963811) (lf 1106053) (lf 1106053)) (node (lf 128105521160359) (lf 85766202163224) (lf 128105521160359) (lf 128105521160359)) (node (lf 7315480589) (lf 1080981565830070358) (lf 7315480589) (lf 7315480589)) (node (lf 16040911055) (lf 1062970465587003404) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957888517) (lf 1080953531236483100) (lf 24740957888517) (lf 24740957888517)) (node (lf 133602945179827) (lf 810733699129049116) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327135043605) (lf 909832138022010900) (lf 64327135043605) (lf 64327135043605)) (node (lf 13872528070710259515448) (lf 990900775847247908) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 12282159251) (lf 927848738104918074) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 7822347321140702724136) (lf 31339772813353) (lf 31339772813353)) (node (lf 8389369941) (lf 891820491177246788) (lf 8389369941) (lf 8389369941)) (node (lf 8658034785) (lf 134154512400466) (lf 8658034785) (lf 8658034785))) (node (node (lf 1269903) (lf 79171279847440) (lf 1269903) (lf 1269903)) (node (lf 516143) (lf 1080962874132135988) (lf 516143) (lf 516143)) (node (lf 15638257831) (lf 9127297032) (lf 15638257831) (lf 15638257831)) (lf 3522881))) (node (node (node (lf 1409359877) (lf 954870333050617872) (lf 1409359877) (lf 1409359877)) (node (lf 129205167038635) (lf 810742494416699416) (lf 129205167038635) (lf 129205167038635)) (node (lf 43435743043599) (lf 129755190755423) (lf 43435743043599) (lf 43435743043599)) (node (lf 7852679251) (lf 134150351650836) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706439) (lf 837764099630121004) (lf 13892706439) (lf 13892706439)) (node (lf 31339638579221) (lf 85768349941788) (lf 31339638579221) (lf 31339638579221)) (node (lf 134704470204565) (lf 127550328922148) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846119099) (lf 129753513033766) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959644171) (lf 10939531328) (lf 3959644171) (lf 3959644171)) (node (lf 66524816023593) (lf 810742495222071340) (lf 66524816023593) (lf 66524816023593)) (node (lf 778319) (lf 1044943972181205062) (lf 778319) (lf 778319)) (node (lf 3326217) (lf 8117450199120411656248) (lf 3326217) (lf 3326217))) (node (node (lf 6510092321) (lf 756683908678221840) (lf 6510092321) (lf 6510092321)) (node (lf 1728707) (lf 100062001102902) (lf 1728707) (lf 1728707)) (node (lf 15638257833) (lf 8707908112678497615880) (lf 15638257833) (lf 15638257833)) (lf 3359063))) (node (node (node (lf 4764803079) (lf 100066497314840) (lf 4764803079) (lf 4764803079)) (node (lf 59926403915789) (lf 6442975256) (lf 59926403915789) (lf 59926403915789)) (node (lf 925793) (lf 945830694914506760) (lf 925793) (lf 925793)) (node (lf 66528306159701) (lf 9003001981259928535060) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 5570453523) (lf 95668451147822) (lf 5570453523) (lf 5570453523)) (node (lf 64325524299797) (lf 1080949679992864796) (lf 64325524299797) (lf 64325524299797)) (node (lf 1761493) (lf 13154115652) (lf 1761493) (lf 1761493)) (node (lf 9445872513900345131228) (lf 12348522552) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 33537050976269) (lf 981901280086278228) (lf 33537050976269) (lf 33537050976269)) (node (lf 138001260109995) (lf 837764096744439852) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892547) (lf 1099005865245966440) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 1044956066809086012) (lf 3195173) (lf 3195173))) (node (node (lf 1368103) (lf 810727105817378832) (lf 1368103) (lf 1368103)) (node (lf 127008023109831) (lf 927843785873408058) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846250155) (lf 93462515236876) (lf 16846250155) (lf 16846250155)) (lf 3260771))) (node (node (node (lf 9731907719) (lf 756694358065217564) (lf 9731907719) (lf 9731907719)) (node (lf 96218744414351) (lf 756690503600504860) (lf 96218744414351) (lf 96218744414351)) (node (lf 133605092909203) (lf 107758515421196) (lf 133605092909203) (lf 133605092909203)) (node (lf 1135041812513849524) (lf 828760191729549348) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 117108525670547) (lf 878304194132918326) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123407757334) (lf 6862999535715749363752) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 882803389875388466) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105583) (lf 111063828348996) (lf 2105583) (lf 2105583))) (node (node (lf 120957017759892) (lf 1135026963804553306) (lf 120957017759892) (lf 120957017759892)) (node (lf 35738221977645) (lf 1080958476622889004) (lf 35738221977645) (lf 35738221977645)) (node (lf 7852564517) (lf 747672307484622856) (lf 7852564517) (lf 7852564517)) (lf 3277107)) (node (node (lf 8486322024707362447522) (lf 927820696129224720) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 129207314800843) (lf 8053850176) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218402152620) (lf 990893079265738764) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3449251)))) (node (node (node (node (lf 1597573) (lf 107212047581200) (lf 1597573) (lf 1597573)) (node (lf 127555698237606) (lf 85768349646872) (lf 127555698237606) (lf 127555698237606)) (node (lf 893021) (lf 119854821277786) (lf 893021) (lf 893021)) (node (lf 1974385) (lf 909808493555646484) (lf 1974385) (lf 1974385))) (node (node (lf 3154255887) (lf 1135014318951071772) (lf 3154255887) (lf 3154255887)) (node (lf 102816619585683) (lf 810733702887145500) (lf 102816619585683) (lf 102816619585683)) (node (lf 14295916693) (lf 1044916484390510612) (lf 14295916693) (lf 14295916693)) (node (lf 2056315) (lf 1044956066809085988) (lf 2056315) (lf 2056315))) (node (node (lf 14429905047) (lf 963877535123947578) (lf 14429905047) (lf 14429905047)) (node (lf 35737953558553) (lf 954855486422417448) (lf 35737953558553) (lf 35737953558553)) (node (lf 121510733455517) (lf 945863680263340100) (lf 121510733455517) (lf 121510733455517)) (node (lf 8657838145) (lf 129757942218856) (lf 8657838145) (lf 8657838145))) (node (node (lf 1564815) (lf 6346382602065745772560) (lf 1564815) (lf 1564815)) (node (lf 11806208975238779568160) (lf 927840485727911988) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16577781927) (lf 129751499767816) (lf 16577781927) (lf 16577781927)) (lf 3260741))) (node (node (node (lf 2483134469) (lf 107212048171024) (lf 2483134469) (lf 2483134469)) (node (lf 8633859947400709554314) (lf 94566053412888) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405532684431) (lf 105012487553032) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 8707691946493453205524) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957193) (lf 954870334929666092) (lf 1140957193) (lf 1140957193)) (node (lf 64325524299827) (lf 927827291588378652) (lf 64325524299827) (lf 64325524299827)) (node (lf 47834326425623) (lf 12819152934) (lf 47834326425623) (lf 47834326425623)) (node (lf 68727329366077) (lf 882796790993616934) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 12550643867) (lf 13087211584) (lf 12550643867) (lf 12550643867)) (node (lf 101717040857256) (lf 8043591158634331406380) (lf 101717040857256) (lf 101717040857256)) (node (lf 12987084341976450695200) (lf 1044946177043005514) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326229) (lf 8117477220718175928376) (lf 3326229) (lf 3326229))) (node (node (lf 303139) (lf 6641602564839673528336) (lf 303139) (lf 303139)) (node (lf 15369543813) (lf 954863183003811894) (lf 15369543813) (lf 15369543813)) (node (lf 1080992019110461608) (lf 1044916484389896204) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3359067))) (node (node (node (lf 11208302727) (lf 10939269144) (lf 11208302727) (lf 11208302727)) (node (lf 1417386) (lf 113257751363608) (lf 1417386) (lf 1417386)) (node (lf 1728595) (lf 1062954524547579912) (lf 1728595) (lf 1728595)) (node (lf 66528306045013) (lf 990883183660941348) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 14161191059) (lf 14161191059)) (node (lf 134702322573461) (lf 6641602578033813061672) (lf 134702322573461) (lf 134702322573461)) (node (lf 51133398278171) (lf 13556768842) (lf 51133398278171) (lf 51133398278171)) (node (lf 1139548161054703836) (lf 120958627840056) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127537679366701088780) (lf 1080980471888609364) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1126004372998013082) (lf 963864884029161516) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1925283) (lf 9126903816) (lf 1925283) (lf 1925283)) (node (lf 3162407) (lf 8117513256112264724548) (lf 3162407) (lf 3162407))) (node (node (lf 88859811084653856798556166) (lf 819734305072136208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15637995717) (lf 981886979791339578) (lf 15637995717) (lf 15637995717)) (node (lf 8389533805) (lf 491532) (lf 8389533805) (lf 8389533805)) (lf 3309929))) (node (node (node (lf 11342585993) (lf 878300893853155356) (lf 11342585993) (lf 11342585993)) (node (lf 855780147877691534) (lf 9297915703657241051164) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 115455096930316) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 8121147479) (lf 909828284765110308) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136348821) (lf 954870335600754742) (lf 117110136348821) (lf 117110136348821)) (node (lf 101717107859607) (lf 819747495453573160) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057755) (lf 990896933328093234) (lf 68725987057755) (lf 68725987057755)) (node (lf 2056431) (lf 129755526299716) (lf 2056431) (lf 2056431))) (node (node (lf 778273) (lf 10939727968) (lf 778273) (lf 778273)) (node (lf 68723839311917) (lf 95665565466670) (lf 68723839311917) (lf 68723839311917)) (node (lf 15638241477) (lf 909801896485879816) (lf 15638241477) (lf 15638241477)) (lf 3506487)) (node (node (lf 1384489) (lf 8855401004873196158992) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 963883576398102606) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 127550328635404) (lf 1957999) (lf 1957999)) (lf 3219847)))) (node (node (node (node (lf 1204363) (lf 810737552788455440) (lf 1204363) (lf 1204363)) (node (lf 127555698237576) (lf 810740295393411096) (lf 127555698237576) (lf 127555698237576)) (node (lf 6241689613) (lf 1135039055815114848) (lf 6241689613) (lf 6241689613)) (node (lf 141303419347177) (lf 101165002326036) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 5301985295) (lf 107213658521640) (lf 5301985295) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 837755296893321244) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832804037) (lf 12818284580) (lf 14832804037) (lf 14832804037)) (node (lf 16980599027) (lf 765703200144965670) (lf 16980599027) (lf 16980599027))) (node (node (lf 10330320810210796666888) (lf 1080966176089964602) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 66524279136281) (lf 9298140890235679752232) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510666338460) (lf 1062957271447494724) (lf 121510666338460) (lf 121510666338460)) (node (lf 3187075) (lf 9002839868166017318962) (lf 3187075) (lf 3187075))) (node (node (lf 2214830097) (lf 7822122127965194256400) (lf 2214830097) (lf 2214830097)) (node (lf 11806492703664705568800) (lf 963869282746941492) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 66527500754985) (lf 8560117987306438590472) (lf 66527500754985) (lf 66527500754985)) (lf 3211591))) (node (node (node (lf 4630814725) (lf 107212048367632) (lf 4630814725) (lf 4630814725)) (node (lf 33538124898341) (lf 98962489376792) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998018190) (lf 860285394489851912) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 990873288056471572) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731948680) (lf 107213927219244) (lf 9731948680) (lf 9731948680)) (node (lf 33538930286629) (lf 954848889352650780) (lf 33538930286629) (lf 33538930286629)) (node (lf 12618104422856248573974) (lf 882798991828877354) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792889672658288700) (lf 11408998442) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12550627467) (lf 981897981551394894) (lf 12550627467) (lf 12550627467)) (node (lf 12416614568) (lf 9297969755648862617644) (lf 12416614568) (lf 12416614568)) (node (lf 106994141370981130044981282) (lf 990907379560972370) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3391773) (lf 1044942872669356092) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 774698307187736592) (lf 1368227) (lf 1368227)) (node (lf 12027664488512300269574) (lf 1135007169977778230) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 7181262891) (lf 107756703219724) (lf 7181262891) (lf 7181262891)) (lf 3318163))) (node (node (node (lf 13356032135) (lf 117658683621400) (lf 13356032135) (lf 13356032135)) (node (lf 15839109290) (lf 1135026961187029016) (lf 15839109290) (lf 15839109290)) (node (lf 102158438002440724053245970) (lf 81370235961356) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 139104664576213) (lf 12348489764) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 954870335466537012) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1098979476296319124) (lf 7600833269868454576168) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 138003542139083) (lf 14967079004) (lf 138003542139083) (lf 138003542139083)) (node (lf 1007735) (lf 13153894460) (lf 1007735) (lf 1007735))) (node (node (lf 85837127663781805736230924) (lf 117658683703382) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 35738222026781) (lf 1135001672419377196) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876069) (lf 891787497707765768) (lf 1876069) (lf 1876069)) (node (lf 3244331) (lf 9003056050843736145988) (lf 3244331) (lf 3244331))) (node (node (lf 127005338443943) (lf 954842291477413904) (lf 127005338443943) (lf 127005338443943)) (node (lf 15637995657) (lf 113256140750912) (lf 15637995657) (lf 15637995657)) (node (lf 132507057873069) (lf 14764703756) (lf 132507057873069) (lf 132507057873069)) (lf 3482023))) (node (node (node (lf 11476787339) (lf 878304192388087836) (lf 11476787339) (lf 11476787339)) (node (lf 8781505959233624260750) (lf 7822194192156302082076) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 129749620613132) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 107756703416356) (lf 16577880247) (lf 16577880247))) (node (node (lf 954862087519248530) (lf 100066497658934) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135801968418967) (lf 7600896320263237877800) (lf 135801968418967) (lf 135801968418967)) (node (lf 6241869853) (lf 105015708975160) (lf 6241869853) (lf 6241869853)) (node (lf 1958111) (lf 129755660517446) (lf 1958111) (lf 1958111))) (node (node (lf 778263) (lf 131952335061104) (lf 778263) (lf 778263)) (node (lf 68723570810909) (lf 7822257255745224917044) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892455) (lf 91268592222216) (lf 1892455) (lf 1892455)) (lf 3178813)) (node (node (lf 31338833174537) (lf 79172891050000) (lf 31338833174537) (lf 31338833174537)) (node (lf 761931) (lf 1135020364117311566) (lf 761931) (lf 761931)) (node (lf 7449960495) (lf 1044942872669356044) (lf 7449960495) (lf 7449960495)) (lf 3506557))))) (node (node (node (node (node (lf 155653) (lf 3506559) (lf 155653) (lf 155653)) (node (lf 57727112224777) (lf 774704900767711256) (lf 57727112224777) (lf 57727112224777)) (node (lf 5033730061) (lf 116556286394452) (lf 5033730061) (lf 5033730061)) (node (lf 16175194287) (lf 1062960569982205964) (lf 16175194287) (lf 16175194287))) (node (node (lf 909820593553129611) (lf 981891931620196380) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 92487031319405306755432466) (lf 9297933718055750565916) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327672045637) (lf 81368088805396) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528440393833) (lf 909834881834975268) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3691192343) (lf 1135014320695902262) (lf 3691192343) (lf 3691192343)) (node (lf 9076653868811560468630) (lf 1080956277062369320) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8389402717) (lf 108858027065404) (lf 8389402717) (lf 8389402717)) (node (lf 8658067553) (lf 129755928952906) (lf 8658067553) (lf 8658067553))) (node (node (lf 1564833) (lf 810727101253746704) (lf 1564833) (lf 1564833)) (node (lf 532543) (lf 927840484519837748) (lf 532543) (lf 532543)) (node (lf 16040927463) (lf 7453250292487068925960) (lf 16040927463) (lf 16040927463)) (lf 3440961))) (node (node (node (lf 7158066364012550996100) (lf 107212047908880) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 1080956277062172696) (lf 96218878664843) (lf 96218878664843)) (node (lf 7449731143) (lf 12818571324) (lf 7449731143) (lf 7449731143)) (node (lf 140753663541480) (lf 120956211920916) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222795) (lf 783720904101576748) (lf 11745222795) (lf 11745222795)) (node (lf 1482805) (lf 9297996768450533867548) (lf 1482805) (lf 1482805)) (node (lf 16443416725) (lf 115455096930340) (lf 16443416725) (lf 16443416725)) (node (lf 16846315707) (lf 108862791794726) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 113262784528448) (lf 1269787) (lf 1269787)) (node (lf 66524279119913) (lf 1134999473396580392) (lf 66524279119913) (lf 66524279119913)) (node (lf 794719) (lf 945864779774967878) (lf 794719) (lf 794719)) (node (lf 3350935) (lf 990893079265771576) (lf 3350935) (lf 3350935))) (node (node (lf 6509830169) (lf 6862945479326081286160) (lf 6509830169) (lf 6509830169)) (node (lf 1614019) (lf 1080962874669400116) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860028456) (lf 8560199052099731406856) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3195219))) (node (node (node (lf 1105927) (lf 107213926793240) (lf 1105927) (lf 1105927)) (node (lf 59926403964941) (lf 100063611633688) (lf 59926403964941) (lf 59926403964941)) (node (lf 7584096335) (lf 891817738707189768) (lf 7584096335) (lf 7584096335)) (node (lf 9224480056519836713138) (lf 8117477200926966628372) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 95668450885678) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 8855419025868775440412) (lf 64325255864341) (lf 64325255864341)) (node (lf 14430036119) (lf 12819251250) (lf 14430036119) (lf 14430036119)) (node (lf 141304224719069) (lf 107764085456946) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 15944730714125) (lf 113262784872526) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 7822257251347178405932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876131) (lf 1062970465587028060) (lf 1876131) (lf 1876131)) (node (lf 3490079) (lf 1062960569982206012) (lf 3490079) (lf 3490079))) (node (node (lf 88255274378863047984037892) (lf 7822230214356251344912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893165191) (lf 102262634971194) (lf 13893165191) (lf 13893165191)) (node (lf 16040943819) (lf 134148203511820) (lf 16040943819) (lf 16040943819)) (lf 3514795))) (node (node (node (lf 9740061028098481635332) (lf 131952334995480) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 6346436651858344083484) (lf 61026049777679) (lf 61026049777679)) (node (lf 133604958691475) (lf 1564684) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664330421) (lf 15570108452) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 83418980840614172431630340) (lf 1135006073083625524) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 30239992635415) (lf 9297933724652820332584) (lf 30239992635415) (lf 30239992635415)) (node (lf 8191345281055680184474) (lf 16375513183) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 115457138689183988937637950) (lf 15838576700) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 990879889489084564) (lf 119857706958938) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 33539064438813) (lf 1080958476085887020) (lf 33539064438813) (lf 33539064438813)) (node (lf 7852630117) (lf 81372987424776) (lf 7852630117) (lf 7852630117)) (node (lf 3359023) (lf 9003002010946742485066) (lf 3359023) (lf 3359023))) (node (node (lf 127005875364007) (lf 7822347307946563190800) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107553867) (lf 117654187327552) (lf 6107553867) (lf 6107553867)) (node (lf 139104127590573) (lf 882806686598234124) (lf 139104127590573) (lf 139104127590573)) (lf 3252619)))) (node (node (node (node (lf 1138821) (lf 10939531331) (lf 1138821) (lf 1138821)) (node (lf 128104447402121) (lf 927827290380009496) (lf 128104447402121) (lf 128104447402121)) (node (lf 761925) (lf 117655798022230) (lf 761925) (lf 761925)) (node (lf 16040911023) (lf 1099005860212703244) (lf 16040911023) (lf 16040911023))) (node (node (lf 1946263557) (lf 1080971123422527516) (lf 1946263557) (lf 1946263557)) (node (lf 102816485367955) (lf 7822230220953321111580) (lf 102816485367955) (lf 102816485367955)) (node (lf 14832804051) (lf 909808494965243924) (lf 14832804051) (lf 14832804051)) (node (lf 13872496543863466164280) (lf 945866977925742628) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 14429642899) (lf 954865386523361338) (lf 14429642899) (lf 14429642899)) (node (lf 31339772813337) (lf 927833888658145320) (lf 31339772813337) (lf 31339772813337)) (node (lf 6241820701) (lf 891820484734795844) (lf 6241820701) (lf 6241820701)) (node (lf 8658034753) (lf 127558113624156) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564827) (lf 79172890460176) (lf 1564827) (lf 1564827)) (node (lf 1564859) (lf 98964100087860) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 107761266884616) (lf 16040911047) (lf 16040911047)) (lf 3547567))) (node (node (node (lf 2483101701) (lf 963859940119330832) (lf 2483101701) (lf 2483101701)) (node (lf 102816082649227) (lf 819749693805658136) (lf 102816082649227) (lf 102816082649227)) (node (lf 131405532717255) (lf 105012487356424) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 9002812830075578630164) (lf 7852679219) (lf 7852679219))) (node (node (lf 13892968591) (lf 94568939257900) (lf 13892968591) (lf 13892968591)) (node (lf 64325255864371) (lf 1080949679992602652) (lf 64325255864371) (lf 64325255864371)) (node (lf 9003002017000365523092) (lf 129755190755364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2072701) (lf 134151559610406) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 13087014976) (lf 6107389979) (lf 6107389979)) (node (lf 66524816023577) (lf 7600869300864496861228) (lf 66524816023577) (lf 66524816023577)) (node (lf 1827035) (lf 1062958376529264710) (lf 1827035) (lf 1827035)) (node (lf 3178773) (lf 8707746009480191049784) (lf 3178773) (lf 3178773))) (node (node (lf 10805813393) (lf 8855193839290336739344) (lf 10805813393) (lf 10805813393)) (node (lf 11953940565910645915652) (lf 100063611715638) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175145189) (lf 81366276538380) (lf 16175145189) (lf 16175145189)) (lf 3408215))) (node (node (node (lf 4765048839) (lf 107214597963800) (lf 4765048839) (lf 4765048839)) (node (lf 59927477723149) (lf 131948912050200) (lf 59927477723149) (lf 59927477723149)) (node (lf 794641) (lf 990896930509520904) (lf 794641) (lf 794641)) (node (lf 68727597867109) (lf 11140382756) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10134659219) (lf 107214061436974) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 85769960816668) (lf 64324987297813) (lf 64324987297813)) (node (lf 1753300) (lf 14966882372) (lf 1753300) (lf 1753300)) (node (lf 1153060609606975724) (lf 107764488110136) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 51129237020685) (lf 116559172075604) (lf 51129237020685) (lf 51129237020685)) (node (lf 855786745484361882) (lf 9297996777246626889772) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892515) (lf 1099008064269221996) (lf 1892515) (lf 1892515)) (node (lf 3260709) (lf 1098999263142838332) (lf 3260709) (lf 3260709))) (node (node (lf 30239724216359) (lf 9297969740255699828752) (lf 30239724216359) (lf 30239724216359)) (node (lf 118211393151111) (lf 954865382027067450) (lf 118211393151111) (lf 118211393151111)) (node (lf 15772246187) (lf 1044928579017981964) (lf 15772246187) (lf 15772246187)) (lf 3309923))) (node (node (node (lf 11342520455) (lf 878294296783290396) (lf 11342520455) (lf 11342520455)) (node (lf 131403384971431) (lf 8043537106642709839900) (lf 131403384971431) (lf 131403384971431)) (node (lf 133605361344659) (lf 108864469516300) (lf 133605361344659) (lf 133605361344659)) (node (lf 1103514964915290292) (lf 97860561813540) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 117110136283283) (lf 100066497396790) (lf 117110136283283) (lf 117110136283283)) (node (lf 101717107957927) (lf 810740296198815784) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 891817741525762098) (lf 1810525) (lf 1810525)) (node (lf 2105567) (lf 115461874925636) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 1135026965952036954) (lf 270363) (lf 270363)) (node (lf 35738221977629) (lf 1135001672419835948) (lf 35738221977629) (lf 35738221977629)) (node (lf 6778560549) (lf 9127100424) (lf 6778560549) (lf 6778560549)) (lf 3309875)) (node (node (lf 8486285992611741450374) (lf 954842292282884112) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410416439435) (lf 138546787385408) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399415980) (lf 1044936275599491084) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3506553)))) (node (node (node (node (lf 1138823) (lf 878287698908119056) (lf 1138823) (lf 1138823)) (node (lf 127554691580040) (lf 85769960259608) (lf 127554691580040) (lf 127554691580040)) (node (lf 761869) (lf 1135026961187078234) (lf 761869) (lf 761869)) (node (lf 7584194665) (lf 990873288056274964) (lf 7584194665) (lf 7584194665))) (node (node (lf 5301739535) (lf 774711505823563816) (lf 5301739535) (lf 5301739535)) (node (lf 133603213631667) (lf 9297969746852769595420) (lf 133603213631667) (lf 133603213631667)) (node (lf 121510330785989) (lf 1564708) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389615707) (lf 1098999263142838308) (lf 8389615707) (lf 8389615707))) (node (node (lf 963870385950048390) (lf 981891933633462330) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 66524816023607) (lf 9298113868637915480104) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103053766813) (lf 990899676537126980) (lf 139103053766813) (lf 139103053766813)) (node (lf 17249050865) (lf 134155988795496) (lf 17249050865) (lf 17249050865))) (node (node (lf 8191210140627507527822) (lf 6641530507245635469328) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 11806492703664705601592) (lf 927840487338524724) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 15503777959) (lf 134149546344456) (lf 15503777959) (lf 15503777959)) (lf 3293509))) (node (node (node (lf 4630618117) (lf 1080953530431176720) (lf 4630618117) (lf 4630618117)) (node (lf 8633913990596238000266) (lf 1135001672419213336) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1071978770998051014) (lf 860280996443275272) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 891794094777925652) (lf 16846332147) (lf 16846332147))) (node (node (lf 2214731785) (lf 963864889196724268) (lf 2214731785) (lf 2214731785)) (node (lf 29140480991253) (lf 8855364982673246896156) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856248672326) (lf 12819185706) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 68727329235005) (lf 1044926379994873894) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14698127515) (lf 138549404860480) (lf 14698127515) (lf 14698127515)) (node (lf 101717040857256) (lf 810742497369554988) (lf 101717040857256) (lf 101717040857256)) (node (lf 843877) (lf 1044946171204460618) (lf 843877) (lf 843877)) (node (lf 3375385) (lf 8560280143281303289912) (lf 3375385) (lf 3375385))) (node (node (lf 319523) (lf 774698305040252944) (lf 319523) (lf 319523)) (node (lf 1026937276495052932) (lf 981884780768084022) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315742795) (lf 294924) (lf 7315742795) (lf 7315742795)) (lf 3391835))) (node (node (node (lf 11208351879) (lf 13086752792) (lf 11208351879) (lf 11208351879)) (node (lf 15839109290) (lf 116554675683352) (lf 15839109290) (lf 15839109290)) (node (lf 50033618231379) (lf 1062924286098661384) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305913909) (lf 1044926379994693668) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 837768497676632116) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025301) (lf 6715389554328785485864) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357961242) (lf 14966931530) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204256988) (lf 127555697705016) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 85837127663781805736280084) (lf 116561319755860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 9224227823600260169882) (lf 94564442964012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 828737101985054728) (lf 1990851) (lf 1990851)) (node (lf 3309863) (lf 9002956971651933814852) (lf 3309863) (lf 3309863))) (node (node (lf 88859811120682653817520134) (lf 837748699823554576) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13356277897) (lf 1080966172667281466) (lf 13356277897) (lf 13356277897)) (node (lf 7584194605) (lf 13153894412) (lf 7584194605) (lf 7584194605)) (lf 3342697))) (node (node (node (lf 756683911430455428) (lf 819744752848519196) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1071961176664260774) (lf 6641602571436743295004) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 120952655151116) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147447) (lf 990893079265738788) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 963877534855512118) (lf 117110136283269) (lf 117110136283269)) (node (lf 135802102669479) (lf 819747497601056808) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555816989) (lf 1044940128856637490) (lf 53332555816989) (lf 53332555816989)) (node (lf 2056383) (lf 134153572876356) (lf 2056383) (lf 2056383))) (node (node (lf 221207) (lf 13087211616) (lf 221207) (lf 221207)) (node (lf 68723839311901) (lf 819754092523339828) (lf 68723839311901) (lf 68723839311901)) (node (lf 16443613413) (lf 990866690986508296) (lf 16443613413) (lf 16443613413)) (lf 3522871)) (node (node (lf 31338833174565) (lf 9298122862643030704144) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173196812426) (lf 981897974907617358) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584211051) (lf 134148203708428) (lf 7584211051) (lf 7584211051)) (lf 3391869)))) (node (node (node (node (lf 1335435) (lf 878300893047848976) (lf 1335435) (lf 1335435)) (node (lf 32438747504683) (lf 819747494782369816) (lf 32438747504683) (lf 32438747504683)) (node (lf 7315431437) (lf 138546787582048) (lf 7315431437) (lf 7315431437)) (node (lf 1153054011731837160) (lf 9932603412) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956875) (lf 107213658783784) (lf 9731956875) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 7822257242551085383708) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 16443482325) (lf 107764957872164) (lf 16443482325) (lf 16443482325)) (node (lf 16980599019) (lf 97867675353126) (lf 16980599019) (lf 16980599019))) (node (node (lf 10330428900450345598996) (lf 102265521111098) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35737953542185) (lf 1080956277062631464) (lf 35737953542185) (lf 35737953542185)) (node (lf 138553297944732) (lf 1098986074036666436) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195139) (lf 1098976173398392882) (lf 3195139) (lf 3195139))) (node (node (lf 4362346525) (lf 702640714760290320) (lf 4362346525) (lf 4362346525)) (node (lf 1597507) (lf 981883681256456244) (lf 1597507) (lf 1597507)) (node (lf 66528037642281) (lf 882780298319200264) (lf 66528037642281) (lf 66528037642281)) (lf 3260743))) (node (node (node (lf 10000343173) (lf 1135014318145765392) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 98964099989528) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 860288693024784392) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 1098959680723976212) (lf 16577880243) (lf 16577880243))) (node (node (lf 10738606222) (lf 1080958479508570156) (lf 10738606222) (lf 10738606222)) (node (lf 33538930286613) (lf 9298113862040845713436) (lf 33538930286613) (lf 33538930286613)) (node (lf 14430134471) (lf 891817740988891178) (lf 14430134471) (lf 14430134471)) (node (lf 114852675792889672121417788) (lf 127554758180906) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111115) (lf 113260637192270) (lf 14698111115) (lf 14698111115)) (node (lf 1531963) (lf 819749694476828716) (lf 1531963) (lf 1531963)) (node (lf 1892581) (lf 990907373118521426) (lf 1892581) (lf 1892581)) (node (lf 3490077) (lf 1062957271447273532) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 8855211853688846254096) (lf 1400995) (lf 1400995)) (node (lf 12027736546106338197510) (lf 927843783054721082) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040960235) (lf 108856349065228) (lf 16040960235) (lf 16040960235)) (lf 3375457))) (node (node (node (lf 7305658333200028598407) (lf 117660831105048) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1933485) (lf 131948912312344) (lf 1933485) (lf 1933485)) (node (lf 102158438020455122562727954) (lf 12818087948) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664576181) (lf 491556) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1220629) (lf 981891933230809140) (lf 1220629) (lf 1220629)) (node (lf 1098979476296319124) (lf 7895981175048344272936) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510733373595) (lf 15570821224) (lf 121510733373595) (lf 121510733373595)) (node (lf 1007711) (lf 13288128572) (lf 1007711) (lf 1007711))) (node (node (lf 121506572230805) (lf 117660831187030) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723839311931) (lf 927836087681400876) (lf 68723839311931) (lf 68723839311931)) (node (lf 7315726437) (lf 990866690986311688) (lf 7315726437) (lf 7315726437)) (node (lf 3260715) (lf 8560280150977884684358) (lf 3260715) (lf 3260715))) (node (node (lf 100616656707719) (lf 79171280175120) (lf 100616656707719) (lf 100616656707719)) (node (lf 1908933) (lf 1080977167783411776) (lf 1908933) (lf 1908933)) (node (lf 139104127639725) (lf 15570108428) (lf 139104127639725) (lf 139104127639725)) (lf 3539313))) (node (node (node (lf 13624270987) (lf 89620667170844) (lf 13624270987) (lf 13624270987)) (node (lf 1466419) (lf 7895981168451274506268) (lf 1466419) (lf 1466419)) (node (lf 51132995624981) (lf 129757338238988) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 111055640952868) (lf 16577781975) (lf 16577781975))) (node (node (lf 954862087049461892) (lf 107214598307894) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 7010591510958326464662) (lf 837761896110571560) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725718605853) (lf 891817741928415288) (lf 68725718605853) (lf 68725718605853)) (node (lf 1958079) (lf 134153707094086) (lf 1958079) (lf 1958079))) (node (node (lf 86441664369572614215221262) (lf 131954482544752) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570745373) (lf 837768493180338228) (lf 68723570745373) (lf 68723570745373)) (node (lf 7449944167) (lf 6789149491433807593480) (lf 7449944167) (lf 7449944167)) (lf 3277117)) (node (node (lf 57728185999399) (lf 1134986279256850448) (lf 57728185999399) (lf 57728185999399)) (node (lf 893003) (lf 1080977168320561230) (lf 893003) (lf 893003)) (node (lf 7449731119) (lf 1062957271447273484) (lf 7449731119) (lf 7449731119)) (lf 3539325))))) (node (node (node (node (node (lf 286725) (lf 3539327) (lf 286725) (lf 286725)) (node (lf 57728185999369) (lf 819740897712504856) (lf 57728185999369) (lf 57728185999369)) (node (lf 7315628107) (lf 1135023662652194900) (lf 7315628107) (lf 7315628107)) (node (lf 16040943823) (lf 1044950569250865164) (lf 16040943823) (lf 16040943823))) (node (node (lf 1946296333) (lf 89620667432988) (lf 1946296333) (lf 1946296333)) (node (lf 102816619602099) (lf 783712103512260636) (lf 102816619602099) (lf 102816619602099)) (node (lf 51132995510293) (lf 891817739512496148) (lf 51132995510293) (lf 51132995510293)) (node (lf 70926621122665) (lf 1044942872669356068) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5838675991) (lf 102265520652346) (lf 5838675991) (lf 5838675991)) (node (lf 1515577) (lf 92367030321192) (lf 1515577) (lf 1515577)) (node (lf 6510321693) (lf 120952655151164) (lf 6510321693) (lf 6510321693)) (node (lf 8658067521) (lf 120960372670546) (lf 8658067521) (lf 8658067521))) (node (node (lf 1826977) (lf 819734300642705424) (lf 1826977) (lf 1826977)) (node (lf 516155) (lf 954862082686713908) (lf 516155) (lf 516155)) (node (lf 16577798375) (lf 8117333079141820743688) (lf 16577798375) (lf 16577798375)) (lf 3473729))) (node (node (node (lf 1089541) (lf 927831143100301328) (lf 1089541) (lf 1089541)) (node (lf 129204361732267) (lf 92367030124568) (lf 129204361732267) (lf 129204361732267)) (node (lf 5302181903) (lf 107764958093380) (lf 5302181903) (lf 5302181903)) (node (lf 140753663525096) (lf 127553281785876) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 13892706443) (lf 810742501865848876) (lf 13892706443) (lf 13892706443)) (node (lf 33538930286643) (lf 927827290380304412) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206597) (lf 120952655151140) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846250203) (lf 120957419880486) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 116561319460928) (lf 3959660571) (lf 3959660571)) (node (lf 66524279119897) (lf 783720899605282860) (lf 66524279119897) (lf 66524279119897)) (node (lf 778331) (lf 990900782491205702) (lf 778331) (lf 778331)) (node (lf 3211529) (lf 1098979471933276216) (lf 3211529) (lf 3211529))) (node (node (lf 4362346513) (lf 756683906530738192) (lf 4362346513) (lf 4362346513)) (node (lf 1630403) (lf 1135006070466347060) (lf 1630403) (lf 1630403)) (node (lf 16175145191) (lf 8117513223126915891208) (lf 16175145191) (lf 16175145191)) (lf 3277139))) (node (node (node (lf 1006706695) (lf 107214061027352) (lf 1006706695) (lf 1006706695)) (node (lf 33538124849165) (lf 102261024309272) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510206993) (lf 891787499385962504) (lf 6510206993) (lf 6510206993)) (node (lf 2007157) (lf 8117513229723985657876) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 963877534318641198) (lf 5570207763) (lf 5570207763)) (node (lf 33538661720085) (lf 981870488727535644) (lf 33538661720085) (lf 33538661720085)) (node (lf 135804116164807) (lf 12819300408) (lf 135804116164807) (lf 135804116164807)) (node (lf 141304224653533) (lf 120958225186866) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51131384569883) (lf 1135020368882270286) (lf 51131384569883) (lf 51131384569883)) (node (lf 94905178124558541550600218) (lf 837764095133827116) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1925351) (lf 1062977068226936936) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 1098989367538040892) (lf 3522847) (lf 3522847))) (node (node (lf 88255274414891845003001860) (lf 810727104206766096) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 15503909063) (lf 1135009369000771642) (lf 15503909063) (lf 15503909063)) (node (lf 16040943787) (lf 882796790993436684) (lf 16040943787) (lf 16040943787)) (lf 3539297))) (node (node (node (lf 9740061028098951421958) (lf 13087211544) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 11142328850567594852390) (lf 6641584557038233780252) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605361377491) (lf 105015306240012) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980628) (lf 15838576676) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 83418980840616371454885892) (lf 1135014320561684532) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 65424633258023) (lf 783718700582027304) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029675162) (lf 105015306321970) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105595) (lf 16375513148) (lf 2105595) (lf 2105595))) (node (node (lf 120957017759898) (lf 119859854442586) (lf 120957017759898) (lf 120957017759898)) (node (lf 68723570860077) (lf 94566053838892) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693605) (lf 666607515668217864) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 9003002015344788996178) (lf 3162419) (lf 3162419))) (node (node (lf 127005875298439) (lf 927820694518611984) (lf 127005875298439) (lf 127005875298439)) (node (lf 7181295691) (lf 119853210615872) (lf 7181295691) (lf 7181295691)) (node (lf 1135039063399416036) (lf 891813885987192844) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3375481)))) (node (node (node (node (lf 1204357) (lf 138551552344099) (lf 1204357) (lf 1204357)) (node (lf 128105521160329) (lf 963856087935844376) (lf 128105521160329) (lf 128105521160329)) (node (lf 892997) (lf 1135024762163822678) (lf 892997) (lf 892997)) (node (lf 16040714415) (lf 9932406804) (lf 16040714415) (lf 16040714415))) (node (node (lf 3020136461) (lf 107212853674012) (lf 3020136461) (lf 3020136461)) (node (lf 133603213615283) (lf 810733701276532764) (lf 133603213615283) (lf 133603213615283)) (node (lf 14295916741) (lf 945837291984273428) (lf 14295916741) (lf 14295916741)) (node (lf 13872528070710259417144) (lf 1044946171204288548) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159239) (lf 954870335869190202) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136309) (lf 8855364989270316662824) (lf 66524279136309) (lf 66524279136309)) (node (lf 8389369885) (lf 909834889686761540) (lf 8389369885) (lf 8389369885)) (node (lf 8657969249) (lf 129757136912476) (lf 8657969249) (lf 8657969249))) (node (node (lf 1826971) (lf 1134986279256260624) (lf 1826971) (lf 1826971)) (node (lf 1564855) (lf 1135006070465888308) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 120955406614536) (lf 16040911015) (lf 16040911015)) (lf 3178821))) (node (node (node (lf 4630585349) (lf 981891930814890000) (lf 4630585349) (lf 4630585349)) (node (lf 6862972516324592599178) (lf 94562295316504) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813078204559) (lf 74773166129160) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896979) (lf 828743699323617300) (lf 7986896979) (lf 7986896979))) (node (node (lf 7600842263877932630150) (lf 927836092177694764) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 33538661834789) (lf 85769960554524) (lf 33538661834789) (lf 33538661834789)) (node (lf 1761367) (lf 129749620613156) (lf 1761367) (lf 1761367)) (node (lf 68727732084845) (lf 801731997163995174) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10537361555) (lf 131952334995520) (lf 10537361555) (lf 10537361555)) (node (lf 66524279021593) (lf 7822230229749414133804) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827031) (lf 1062958370959122502) (lf 1827031) (lf 1827031)) (node (lf 3277077) (lf 7748524324844804292664) (lf 3277077) (lf 3277077))) (node (node (lf 10805805200) (lf 756683910288834576) (lf 10805805200) (lf 10805805200)) (node (lf 15369674949) (lf 927841585239539766) (lf 15369674949) (lf 15369674949)) (node (lf 132506789388457) (lf 9932275724) (lf 132506789388457) (lf 132506789388457)) (lf 3424599))) (node (node (node (lf 9597689991) (lf 102265520603160) (lf 9597689991) (lf 9597689991)) (node (lf 11068532865973856059428) (lf 8053587992) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 925713) (lf 1044940126038065160) (lf 925713) (lf 925713)) (node (lf 68727597867093) (lf 828753594659684388) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10403094675) (lf 107214061633582) (lf 10403094675) (lf 10403094675)) (node (lf 101716973740181) (lf 1134992876326617116) (lf 101716973740181) (lf 101716973740181)) (node (lf 1794139) (lf 13289119814) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975708) (lf 111063023042616) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 51131384569877) (lf 116561319559252) (lf 51131384569877) (lf 51131384569877)) (node (lf 1126004372998078634) (lf 927836086473326636) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1990891) (lf 666607512983797768) (lf 1990891) (lf 1990891)) (node (lf 3309861) (lf 8117477227315245695044) (lf 3309861) (lf 3309861))) (node (node (lf 30239724199943) (lf 819734301314039824) (lf 30239724199943) (lf 30239724199943)) (node (lf 8486466157489704943750) (lf 9298113878533520130106) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 11945787404) (lf 1941613) (lf 1941613)) (lf 3178857))) (node (node (node (lf 9731907717) (lf 774708756574732316) (lf 9731907717) (lf 9731907717)) (node (lf 131403384971407) (lf 756690505747988508) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 108858027065356) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1135041811574325428) (lf 1098976173398310948) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516339626117) (lf 107214598045750) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107957911) (lf 810740298346299432) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332555817045) (lf 909832140035276850) (lf 53332555817045) (lf 53332555817045)) (node (lf 2105535) (lf 120959433146436) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 131952334995552) (lf 270359) (lf 270359)) (node (lf 68723839311925) (lf 95663954591790) (lf 68723839311925) (lf 68723839311925)) (node (lf 15906709733) (lf 828737101985251336) (lf 15906709733) (lf 15906709733)) (lf 3359031)) (node (node (lf 8486322021408760414342) (lf 9298113855443775946768) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1053962173398212802) (lf 131949449314368) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1135037413930598572) (lf 107756703416332) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3539321)))) (node (node (node (node (lf 1204359) (lf 756694357259911184) (lf 1204359) (lf 1204359)) (node (lf 1044936279962468488) (lf 1134992876326060056) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 892941) (lf 1135026961187274842) (lf 892941) (lf 892941)) (node (lf 13577380161132323242088) (lf 91269397528596) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3154239499) (lf 878304193193394216) (lf 3154239499) (lf 3154239499)) (node (lf 133602945163411) (lf 819740898383806492) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510330785941) (lf 105015306240036) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615675) (lf 1099005860212703268) (lf 8389615675) (lf 8389615675))) (node (node (lf 18143619751945) (lf 102265520914490) (lf 18143619751945) (lf 18143619751945)) (node (lf 31339772715033) (lf 963862685677174824) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103053717661) (lf 1044942878508122180) (lf 139103053717661) (lf 139103053717661)) (node (lf 17249042672) (lf 134156257230956) (lf 17249042672) (lf 17249042672))) (node (node (lf 1318945) (lf 6862891436130552741904) (lf 1318945) (lf 1318945)) (node (lf 96718788228421268288241696) (lf 8043735278220454035508) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870068535266164902) (lf 7453313342881852227592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342661))) (node (node (node (lf 2483200005) (lf 1080971122617221136) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 819754091852234776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 12818907144) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 909808493555843092) (lf 16443662547) (lf 16443662547))) (node (node (lf 87970662170760) (lf 981879287706239020) (lf 87970662170760) (lf 87970662170760)) (node (lf 64324987412517) (lf 927827293198991388) (lf 64324987412517) (lf 64324987412517)) (node (lf 12617996332616565440534) (lf 860285396771553322) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672658419804) (lf 8560280133385698639910) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627475) (lf 954876383787122766) (lf 12550627475) (lf 12550627475)) (node (lf 12416630964) (lf 8855247897879028072492) (lf 12416630964) (lf 12416630964)) (node (lf 876645) (lf 1062960575552520266) (lf 876645) (lf 876645)) (node (lf 3424537) (lf 909834881834975292) (lf 3424537) (lf 3424537))) (node (node (lf 352291) (lf 7600833256674315042832) (lf 352291) (lf 352291)) (node (lf 1630279) (lf 1080963973644025910) (lf 1630279) (lf 1630279)) (node (lf 7315742763) (lf 101158828146700) (lf 7315742763) (lf 7315742763)) (lf 3490139))) (node (node (node (lf 13355835527) (lf 113262784528408) (lf 13355835527) (lf 13355835527)) (node (lf 15839109290) (lf 117654187327512) (lf 15839109290) (lf 15839109290)) (node (lf 50033618214931) (lf 1098983321566609416) (lf 50033618214931) (lf 50033618214931)) (node (lf 112434528969722038816768052) (lf 11408850980) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013756563) (lf 107214463828020) (lf 12013756563) (lf 12013756563)) (node (lf 101167217918100) (lf 6862963506918730334248) (lf 101167217918100) (lf 101167217918100)) (node (lf 104576584825608357357895706) (lf 14765514844) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 129754720993336) (lf 1056887) (lf 1056887))) (node (node (lf 85837127663781805736280076) (lf 1135023667417153620) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026805) (lf 1080958476085624876) (lf 35738222026805) (lf 35738222026805)) (node (lf 1990819) (lf 74770817318920) (lf 1990819) (lf 1990819)) (node (lf 3326247) (lf 8707854102468317904964) (lf 3326247) (lf 3326247))) (node (node (lf 100617059377319) (lf 9297996761853464100880) (lf 100617059377319) (lf 100617059377319)) (node (lf 1908935) (lf 102262635233338) (lf 1908935) (lf 1908935)) (node (lf 8389500973) (lf 13288128524) (lf 8389500973) (lf 8389500973)) (lf 3285391))) (node (node (node (lf 2885787659) (lf 878301993364799516) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260750) (lf 774704902110019612) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 127556167467020) (lf 1744981) (lf 1744981)) (node (lf 7986667575) (lf 1044936275599491108) (lf 7986667575) (lf 7986667575))) (node (node (lf 810733704834072708) (lf 981884785264377910) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 100617327796375) (lf 819747499211669544) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869909) (lf 1062954527366152242) (lf 6241869909) (lf 6241869909)) (node (lf 2023663) (lf 120959567364166) (lf 2023663) (lf 2023663))) (node (node (lf 778267) (lf 138549404860512) (lf 778267) (lf 778267)) (node (lf 33538661785629) (lf 819754096281436212) (lf 33538661785629) (lf 33538661785629)) (node (lf 15906676933) (lf 1044909887320260616) (lf 15906676933) (lf 15906676933)) (lf 3359035)) (node (node (lf 22542605918217) (lf 981863890047156240) (lf 22542605918217) (lf 22542605918217)) (node (lf 8634058124478159274122) (lf 1080977167783559246) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211023) (lf 909834881834975244) (lf 7584211023) (lf 7584211023)) (lf 3416479)))) (node (node (node (node (lf 1597579) (lf 819744752043212816) (lf 1597579) (lf 1597579)) (node (lf 58827831894059) (lf 92363272028184) (lf 58827831894059) (lf 58827831894059)) (node (lf 7315628045) (lf 12818571276) (lf 7315628045) (lf 7315628045)) (node (lf 1153054011731837160) (lf 107762072190996) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731956871) (lf 1080956280485314600) (lf 9731956871) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 837755299040804892) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14832803989) (lf 108858027065380) (lf 14832803989) (lf 14832803989)) (node (lf 16980599003) (lf 101166210285606) (lf 16980599003) (lf 16980599003))) (node (node (lf 10330428896601853558792) (lf 107214866939962) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35737953542169) (lf 92367030583336) (lf 35737953542169) (lf 35737953542169)) (node (lf 1135028616763703452) (lf 909835989198389318) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3219847) (lf 9002893911361545863218) (lf 3219847) (lf 3219847))) (node (node (lf 6509830173) (lf 9297861653864642740240) (lf 6509830173) (lf 6509830173)) (node (lf 565315) (lf 1080962874132398132) (lf 565315) (lf 565315)) (node (lf 13282160193960349040680) (lf 990866690986704904) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3293511))) (node (node (node (lf 13221568645) (lf 107212852920344) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964965) (lf 100059853537304) (lf 59926403964965) (lf 59926403964965)) (node (lf 794703) (lf 105012487749640) (lf 794703) (lf 794703)) (node (lf 16846315731) (lf 7748515297854340235284) (lf 16846315731) (lf 16846315731))) (node (node (lf 87970662170760) (lf 94568939716652) (lf 87970662170760) (lf 87970662170760)) (node (lf 64325524332597) (lf 963856088607408156) (lf 64325524332597) (lf 64325524332597)) (node (lf 16577650899) (lf 909832139498405930) (lf 16577650899) (lf 16577650899)) (node (lf 139105067245805) (lf 129753781469226) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14698373275) (lf 113262784675918) (lf 14698373275) (lf 14698373275)) (node (lf 33539064487979) (lf 819749696624312364) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925349) (lf 1044950569250971730) (lf 1925349) (lf 1925349)) (node (lf 3522845) (lf 1098986069003108412) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 774698308798349328) (lf 1466531) (lf 1466531)) (node (lf 12027736550504384708614) (lf 954865381221597242) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846266603) (lf 111055640756236) (lf 16846266603) (lf 16846266603)) (lf 3408225))) (node (node (node (lf 1122313) (lf 119859854393368) (lf 1122313) (lf 1122313)) (node (lf 1433647) (lf 8053850136) (lf 1433647) (lf 1433647)) (node (lf 102158438020456222074355730) (lf 6375637004) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 134706483601589) (lf 13153894436) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 29139004497941) (lf 98966986031156) (lf 29139004497941) (lf 29139004497941)) (node (lf 134152566751380) (lf 774711501327269928) (lf 134152566751380) (lf 134152566751380)) (node (lf 138003407855819) (lf 15570108511) (lf 138003407855819) (lf 138003407855819)) (node (lf 974943) (lf 13556596796) (lf 974943) (lf 974943))) (node (node (lf 121506840682645) (lf 1080981571400237142) (lf 121506840682645) (lf 121506840682645)) (node (lf 33539064504365) (lf 8855364991469339918380) (lf 33539064504365) (lf 33539064504365)) (node (lf 7852597349) (lf 1044909887320064008) (lf 7852597349) (lf 7852597349)) (node (lf 3375405) (lf 9003002008747719229510) (lf 3375405) (lf 3375405))) (node (node (lf 127005875314855) (lf 1080943082922835984) (lf 127005875314855) (lf 127005875314855)) (node (lf 1613961) (lf 113257751363648) (lf 1613961) (lf 1613961)) (node (lf 139104396091621) (lf 15838576652) (lf 139104396091621) (lf 139104396091621)) (lf 3178869))) (node (node (node (lf 11476885643) (lf 927848736091652124) (lf 11476885643) (lf 11476885643)) (node (lf 32439284441139) (lf 774704904257503260) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135158341) (lf 81370236092436) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 120952453562404) (lf 16577781943) (lf 16577781943))) (node (node (lf 954862087519248516) (lf 1080963977066709046) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 9076653869361651925158) (lf 9297996775047603634216) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321749) (lf 107764957872188) (lf 6510321749) (lf 6510321749)) (node (lf 9445859000902036996286) (lf 115462277578826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1319067) (lf 138551552344184) (lf 1319067) (lf 1319067)) (node (lf 95509714816837451367415836) (lf 8855274923874838855732) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 7047274567) (lf 747672308961034248) (lf 7047274567) (lf 7047274567)) (lf 3350935)) (node (node (lf 57727112241161) (lf 1080943083460100112) (lf 57727112241161) (lf 57727112241161)) (node (lf 614413) (lf 963886874932985940) (lf 614413) (lf 614413)) (node (lf 16175194347) (lf 1044943972181000204) (lf 16175194347) (lf 16175194347)) (lf 3359103))))))
set_option maxRecDepth 524288 in
private def p25452 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd561c68354869f0e341a7434d871a0d320f7c1bb03dd07ae0dd81ea83e306ec0f84235837a08d214dc1bf05350a7e0df829e88eb0eac23a446f875611ba0f4c1bb03d1132629784c885fb0e3c17e4301871e0c02151c1bf05450a760df829c854306fc1504237837a08da1e7c3a7079d0fce1d483f287eb0ea41fa4473875611ca275c52d09d5139e29684e689cb14b427244e98a5a13a27fdc3a71ff53f260de8fc89f5306fc7d44f91871e3e423b4c0410ed1404e01e8fe301ed40463028624a01f0474806c7c10e6f1fac39b500b84e602a40508074a013129418747b18ee61f143d847718fd61dc2803c49f01f5401639887e2a00701547fb81eca00315dc1da4fff8bb2177c2ac4ffd827a03fa138c6ff04e206527fdc05b0b2a0f3a7fcc1bf0d421a6c1514ff78152029401243ad873e0eb27fac5250e2614ca7f9ce251dc2052c6ed4f538d3e14543674471875611c26b4c39101423df26abc19d06b6049c0aa47ad89063d4a22ac70b0a52355c22a87b30f6a20043fb87bd0f5a14cc0b784b88e7f1e3439f4bc583562f126abc12d0d32115426a4af38d420d3a51fc6010bfe156250ec7c10fd31fac3f44897912e28fc50f8315143928fe196831b15e5225e1978319065628fa420c89710820cb444d4897865e0cac42a486d90da226c44e889706b62f126a7cd571ad2053c0a88d4e9ad335a40a58d5c9acf162c2d94d579ace355c0a68d9e9fe3014c01e807495ef392c7ac84811ecd11c63218470948b2bdc5224b4b96962abc551835915053fbe09881609fdb1c542f186cc9fd73bd471584811e1511c606c847091432284433806110753fa645089330652219a5e2c5250e2614cc7d78398975b0ea42e6855896972f145ac835b16950d461c6835095ef2eb4194831315ed2eb65838317175929165228a270622293a7f3c0d308e53f967ed8fdc9fc7005c03a4fe18a5e13327efc13b06a53f7602981ee9fb7164c2c786fe9fb3088c1a7428383720a0a5e2c36506e22f12126c24d1b693f5e1d580d308e13f5635083509fa70eac2384fd18afe012c2d080651f9f1f4c394c7bb0e513f360dd858b03d50d4e1c683529f970e3435083529f93173404182349f8f1c0c32886ba9f8b06b405e4279872209e27e1c5610b413d5e13a8e0b8c1a18242ac4df7836e01dc1104b7796ee37dc6fc84031c1537de5bb8df7080237f2701c561075937de2038b779c0a380c20c8df6947b105420883ff1e9d28de6c480b31ba10c361868a37147a2dd41968b76947b0c4c18d8b8c946f0c3451e8a37062a28e2204c409080a3d5a7e0c1b700f208823cac7bb0f293e167c280e48e631eec3984fbf893a0c3a399c77f0e6519be2ca866e9f7b1c1c1cb47678eb21d22060c7f10ecd02ee060818301753eee05180b89f73397c0fb8ea29f6f036423a42e987120ba27d6c3851f59015e1d38057015a0f3a3b2c8010ec91cee3fb873a8d3b1a7434d855883db06ec0f6466f837619ba7dac69f0a2a1b4221cc531015a10e27d9c6a308c6139a7d8c56f0b8217aa7d7c7890f871f143e14fad83560e6a7d5c52d071a1aac37f4fa98c86036414f416b8c6619b20b4c16902fe05aa7d3c563038d3e962c1804d077d3e8e03187f38e961c9e3f987269f4318143114f9f8286147a7cec143099e3e6e356851e8f1f06cc3a4878f0f9e071c1d686550b411b2e38a86ca9f3308140314f97840a0712358c6b1091219627cac1b30066092c0e44f9383660b2411d81c88e431c843f086589f231a0408983009f1f186c30c86fe9f1b120c06380e69f1715ac16681c89f13067c0be85330e8220043de4f8781ce3e163a6872f8fae1cba7c1c7390f8a1fb27c0c4a501f53dfe30186229efb181413c4f458712041433a82eb0d1e1dbc40087e681ff1a7c27340fb81fe003c07d462787523d12310c6210dd6189a7a2c5cd01060fca3f2c0cf019a065221cc60f087109de1c882768dab14c4307843c8da71b4c37386d48f3f06fc1698f448eaf14c421c47258e4a1d5a3ccc7bb0f3d1c6e38d8798800f001c00282b30fc93dee3cc87f10f9d1da61d287688eb31fc43ac47a78e421e9a3e8c57f07791c7e38f87d08fcb0cfc31682848ed71c843b5479b8e3e1e6a3b4c57909560ed2139c39104e51d4e3f887528eb71da43f2875a8be3043408880248bdb17c429f85ec9ef3043c08580249eef1a7c09a84e69eeb188c2b786248cdf016c0f74399870a0e62335c2cf01a20a7a187c66f0a8219aa185c30b06420c2418e8af686170c3c5d6830b160d0c3e187832515e50c367ba830d064e0c3c51f430d9eea2eb41868a4e9eeb0c84184831f14893dce1228e569ee30d7c5df4f4581a218e414f4f3d830206240b34f339e7a3cac2028f329e7b102420d8f289d070ea41d28e831e8a107479b4e838816101479e46ed8dde1bb40ae815f032939e60c1818b02cd39be1768336838b06cc0e242bf8376152414a81f0855b0afc78d82ad1d060aa478e42bf9cf20afc15382bb1cdd3dbe7b782bf057639a2156c2ad058639b2793ce5d056e3b0a78dcf271cf339e415982c91cd539e673c82af1e353dbe72d82c91db13c9e7388f19056e3c9a7b6c31f0642219a7b5c05500b206526b1cf6b1ac600a40168dac9ac73dac6b180331a9d3dae0158031006e3542121c2430492395a7b4c1ab072d) (q (ReplayFast.packedGroup 6 0x4306339868a9ec72ddc2048f4f083a3d8a564c5050a0e13c456450bf8a0a141c50b50bd8a0a141c27f8abca173068c1b78707063e0e5a4f5d0b913f610fc4f550b9889a110c5fc5095871a04cc0ca4bfd8156180c84a46a98dce1a943548f750ab109a61348bfd217211045fc50b988962ff685c8bfd1831417630780ad0875414611e8c948ec739746e9823d1d751d7e1ac821d20a109a685c89ff035a4172128c5c3046505c62fc8359043a09443af87630eca1e1c1348171206d42e682990b8a06706ac81950b98e2a42e421f844d20aa27aa85cc9fb088641545fc4bfd887e2ff24ffd0b913f6112c4ff50bb82663f5285cc44d089e306285bc6390cd91de63c0839a868f0d1c3bc8156815302a40f18278a16b15d433441b5809206d2850c60f214142ce0c88304a1631a5435e50af8a0a143c56650ad81a20a6a855d017203e1aea854cff704f1428e1d583a909c942860568278a13f10e47e48ba0a13b0a84180508b8dce1bac842c4e920cf062c3ab47798e7a1de282bc1270d2e415c0ab473f8e7e1aea812c22504ed3fa60c584e8974f09e40c88302974302b481247918e3e1e425cac1691cf2059c05c803d00d604ba549c3e10c49272e84e89cb15263f140518b95087e2e825d2d06707352e3601e8fe900492e067f480749673407c80b4a939742427c5c68a9321162e9c283844b174a3b8438a837106b62ce45c085e32109422e5c6909f21162a4a84fcba1214642a45d28715171a2a4c21f8b950c06427c27690a0a13f0dc484f8b38a153112c5d050a78e6e42963c2839aa14713b45d38a93171a0dd45d090a1978a2e3284fc5e30c4542762268ba0a1370f1421b509981a203f284bc13f06a1423e114908ea12b0f1421d50938732055c39e8788a0d741ac1d64fa18e2a178c7d0509183c6423e1498024a11b017c090412f825e04c4012508b8a120dd4770508982663f2a843c5b10c3d421635086d0a107376c6ea84011bb142061118252a0ff087475d507d8cf21bfa31ec63d0dfd41ee2d0871f0e9541e6111905903163f2a83bc12706b6055a83ac5c3046141ce383907187321af4837c7e10f0541b60eb830303223df2835c7510f2d41a634c83e509ad419e8148120a0cb3de418150638d5613aa830c60520bf16c4312505d80e63eea82dc5e10ab102fe04f80bea0b3088c13b50578d7a1cfe39f87fca0ab16c47c4505380e602ea828c12d0d320d1a827c0a11f89413602981eca097028c21d862507b70f6c05f50498b1607b2823c1070241411609a84e8a087062c05c50418d2a135a81fc3d9017d40f609f86ab09d140ee1e08436a073067481bc711073140d60508276a0671c4c1cc50318142409a817c12702ad40b677784111bb540ae2078dd48fbb1e2c3ee50298e721e22813c60504ed4096307827684af173c12b50238f4e1e4a26ac69509a940863d784b8a03f1f843df501d83fe399280dc7890f863fd2801c7c90f793fa6027805103293f962b785b29fb305f43e54fbd8c0610ea7d3c01500e93e4e2b78d669f17180c30e4f898c0618927b4c509202d3d5e23f8e1e9e8b377478982451d79380e3bc87050a121f0c80b4a45814a09ca44bc60504e9210606c86430541201e35d85650d791e3e2b4878e84e30e4413848058a4a3e2222ac67308a9200e1c88f56900306ec7f247ff8376400a299c70b0a651ac62b286b08fef0c6c7a24409881610223fac02f1c051fc64208fe8876b0ea41da424d849209323f5c3911fb11f6e44b8a448fa30e147de47c587421f423ddc0371f151ede2b58f92877f06cc7d341c1836607021cdc385073509a61c58268844306dc11043b987420ee2175c3a1077d07561c482ea836b06d40ea41d3836a074a133c38b04cd071e0d981c6838706cc0e141c983660722142c1b905090a060dc82808f1b0e147b44397870a0e5a1cac38507290e4e1c2839288b70e8c22d43bb87420eea1dec3a1077911661d1845888bf0e8c22f44d78a4e135a3a1c78d0e851e2e3c6878a8eeb1e343ba417d8f8a05f239ec7c50e791dfe3e287b68e731f1439c47518efe1d42395c77f0e5500263dd80088fb31f6c3ec47638fb61d8a3d7c7eb0f5d1f863fb87f48f6b1fdc3da47618fee1d823e4c8010f911c8e40087228f6720043d947ab90021eaa3bbc8010eed1dbe400876e8faf1f5c3f0477d8fae1df23a3c7f10e8d1c663f887188f471fc43d146e5900e1b923e6c8030dc91f2e40286e48f931ffc372453b8f9614ea3a3c7c90a751d163e6853a82fb1d140be47438e8e05f23a0c74302f91c8e3a0817c80131c8c004471d8e3a002238cc7190011406602084a920290d161c38344868f0e1c1a344d58a4e135225ac529096912e629484b8896f14a425b44bb8a5212ea22ec3a308b9405e2928532a0030e948004ffd8a5a3ff27fac1ab1fe92bce1c68af281ff14b407f4fdd83763f725d6c1bd17593f561c68fd49fcf0eac7f34fad8e263eb27e0c5bb1f813ede3218fb69f2b159c7ca4fa587423e927d9c52d1f653df61c88f7c9eef14547bb4275872209d213dc39104f510f6298843c845f06f41174233837a08ca118c1bd0461138e29684e2a02b0e941da43f787520fda1f8c3a907e10fbe1d483ee8cd706fc33544378a6210da21ac531086910ee298843a85ff0e3c17f4303871e0c0a182c38f0609) (ReplayFast.packedGroup 6 0x12c1754c359936191c1c78391186e014c65881f10a921f52574c03b073e06cc1c6838f072207cc10281e903d643dc6168c67002a151c61d82370c5a30d457487490e361d1c2dd8c4495d30e341c88237186a1edc61f47d585c2338416c44239966002464a8c9b1892313c1c783910faa11dc211803b075a1e5c3a881c7039207cc102823903d643dc29e854718ae19942f74423801232cc68e85750cca108c0f9820521ee3102211ccb3223e0024685857f071e0e4457487490e961c6c38f859f0c26179c2a385c103e2343c022842307792ba61c78391038e070c0168239188217bc0298c608fab32cc0048c951892313c61e8ae90faa1d440e381c3007608e41418cb9047633fa61ec38f03e6080c10290f7067230f2574cae9189932062ba86670a9e179a626c00919912ba66598009192a326c6248c4f223e00ec0e3874f0e9a1e543be83ad189a34c46368cbd15d2321c1698cb719da340c693833f04761434285837e95d315d424084871a46349c31b8ae8989b32cc0048c950076312462781c70e9e1e541d687490e360e3c1c8857f0b3e184c64080dd0902121c6568cb11986011402581f118ae313429e85470d92179a661c441077932b63098cb30012326c624838f072232b429e85470bce0b8416b86c9221a34ea640ccb3001231246278c950afe00ec0e3874f0e521d2438d8c9b198632046628cb105aa315a662c38f0722331402981f10a92338416c8cb7081a335a670c38d071e334606882a2998b315c65b8c4d0802086c6224cc38096018c22483bc9983041c8608cbf9f06047265bc575071e0e4416a86c90cce1524656c1eb03e2014c10d4ca18aea2ba63648666862f0c5c5744c9ba20e326a645c03b1916071a032c04b00c9326e663838f0619326601b81190402436a636c5b518da101468f4c978a9e19a2627c2a50536325c64e8c4f19d1325e65082a50536325c64d91071931326e1538c9a99430a946508cad055e0aa48838cfa9963082487b4cad853633e467a8cad03e6081487b8c3a995b32c401d8cad038932c611c8283196e08ec6734cad8aea1d3c3ca83ad08ee19b418786370d9233c423c8cf299430a9414d82b71989322e3a5871f21fd31c683581c6985b0e341c7839103d207ac00b8c2c85370e341c78391053a0a6c2a4801703e131266648ce1083a3192622d11f071e0e440f481eb21ee011400a8547188a31241f984210f89319e88f838f072215ec2bf81f100a63112630c54703e1317623b84cc98a71f1403184490b3d313e1578cfe85d70bac25784cc8b6b0e341c880778b9a020c11b40099966447c1c6838f0722002429e855b0a7e15042b985790aee07ac0f881f3008a005400b8053046e0a8c62783af00ee34c46a58cf91962353466183a10afe06e401685b7047e07143a4871b0e8e0bac31884af1fa6350203bc38d071e0a8c1c882370b6a33b464b8cf5196e33dc1d0857f036600b42db823f038a1d2438d874705d618ac03b45b58dfa064c62e85b51a8e10ec1f983fd1a6516d61d0862d03720e341c882370afe318438d874718a61f1466084210b6a0fcc65f4c618e921f3c2cf8c610c2a32b2630c02d056e0efa629c57f0742314a62ec6fd032634b421d83f307fa347a629c71b0e8e1f142dd85b708420fcc69b4c4f98ae314c6228c4f186630d461d85b7074215fc0d9823f0c5a0adc3a387490385316600590148ef31dbc3bc4c2d8a920a8a004c0091965261e3d3879c8deb158c83d83be813714ac04d817c836f261c18a898880ef12bc7e98cf08013447c1c686fd03260e3c1c8843b0dea4054005800d001e009c020803f03d207c40f985470a9216ac11b83f3054630b41ff8c8b1a3e32fc6248ca119de0e840db823d00ee012c15a80c5001243a2616cc7718b231b46338c71185a317463083a103720ad4062804b00f20efc004c0090e9d1bd688b8cd122361bd40c6848f0936139a668c49b19ae0fec668511f871e0e4488ec59500b607c288dc38f07220fbc1f88547223300540f851178dfa064c1c7839108760f0c1e281f0a22b15cc80c51138afe0ee2888c49b2001443e31b8666a21b0e341c78b4181b2190c151475b8b82179a002c003000a08843ad82848edb2d641898b4085070e341c8907481cb18b4062910d05061db406087310fbe03941968656a21b0c54189910b81ca401432b510986b62e0a883c38f066d44162b8866ca1ab1b2418747b18f624352881c57721f12a265458a8906ba2a52880c57f00960baa87fc57f1f853f5e25e8fd6a1fb034c07e50fb8af2128487cc03f20290c5e87c8311062e28e287cca1b06262bb287bc38f072243d602981e8a1e70e1c34b87c8a1e31dbc3c050ef837a06ec13a50ed88d6132231ec6410c7943ae4e1844d17111af634b86bca04b00947fb9024a1d300dc0e050e7810e066c0ab50e58cb6198470550e384ee09e411381db0ab143862e185e6a1bf1e9c29d50dd8dd21bdc30f44bb8ce6041c25d50db80ca1fcc0e350d9827e1aac27350ab8e0a42aa04fc09d013e00921a2c1270d2e0d1286bc67f0609435633b810903a912e608386730971434e13e864705bd43461008e64a19f15b41d6505786d2415a866cd891daa081472d50cb9ef200941448300a1930a341a850c78636041433a81d4a18b044c2644a1789e6285a861c1a50241))) (q (ReplayFast.packedGroup 6 0xba408e82b90d15436e38186510d15434602980510609431618f8ad8a16f0bcc0f75093a18e43c41cb5091862a28b2841c397199f333c3c2507b8b02167a14fc0d1053d41de3f280f6816f064405b4faf9fea3ebc3c650039f9e018a53dc6992005038e0718a7aa0e319d43475069859e0582821c44716bd40960998350987702841394b2996522d3661d836f06ae2d3261dcb4306c62d6a594cb3b18762ca280dc1ad02c1403e584837d14d54016050878f835a02da1cfc39f0f1d31063188c408a730ac429c40e5858a03927f0d0ef20493f5e70590e28d531bcc35444b7837e4242084c109096d1e4e23e8792991715846454c9985823262400d0f7100135e62c28d7890bb067c42e4cf98ac633e2685c0371a153f0e09690688a6714942994fb78e161fda6b2c10f1ac9339e0168ce6836b07fc0da4c538076314a7cfc67921d90d161b483449f3b124c7eb47bb83661eea3c6c7130f193dde0518fbc8a5b14b47bb4f9b82fe062c05e4f9789b20fd25cac1ad17293e5601e80fc9f0f16142c386fe9f0b18e4168866c9b57144c6d542e98cea0ba26fbc22318e136ae2308d87826a139a6c2c6f70de6191451f4d798b7a15bc2ac4d6583ba0c0a6acd0cd1a9f081c8684d4d8b02074a6a5c1a30239351e0dd83a70b2a1a7242ec4f5202d216e42d885d0ab1101e203841908063d0a203cf39080e3cda6a0c5250a52303269dc35706b62a3a69bc5cd010614541fa4d338c0e1562698c6390ccd34b60cf81549a4f067483b4d23862a0c4c52f4d1f8e16430268ec7c70f163eb268bc6390cd1343e01b8f87038d342e16081c69a0712942664cff889633f62208b0c99f732543d8c7990e9d1e4e1658792896f1ec425b44ab895603f23c9c14f0d6a1e4a67cc205038d33de2a785410bdd33d639587a0853b0bb414e4cf38f9e1c6c7d24cf1863e33be08e9029072d305e2788c1699db006c07b4ce981a203da3c8c7910759339e2b18f969987170c11a4cb783561c4c80d839a830f126c0c34c5781a20a8250ec0412001160e31c80d105a60a821dec56d18ad0136026858307791e4e3158cc31f191c860d2870b202e28743474719893e3f82259c107034a1c1480790168963012438c442b8e421e4a175c53d05d5063e2bb9018830f061c0c7852d196d10a625984b1085610a47ec4ccf8fd21a3a662d06f0d71330e802865894b7077c2ac43b38766330c52c850914b5330e27a84fd14c132f665884ac997341bc35d4cb782c2146a659c0d308dd32c61d58fb68a6314b42988cad8b820fba638c6ab027e0d4a50bc7070d2a41c23f1ca3d21051cce282868b143a405a397ca1d0d150ece5088a171425052e0bf904282930ec40a4803f008235920a4c03f004e00340a48cad0766052c1ff8d728297120c31580c70b820fd4267845d0f521ccc6b882cb02963e32205c69f09c50ece241862b018e0ecc01f802703660b342b5840b18e23e34396872f0e621e8c3a687e308ba1eec32c8239047a1ab42f785c30b82361c2688d8498e3102c01f80411a9d102e0d9803f004e102a357c5c30bd5102e20587bb048e362a205c56b059a120c31580c70815195e33e85588a7717041f9414987ba00fc0138cad0292105c6bc4149890618ac06382cd0ad605246d58f950e921d3c3a687a30e621f5c22e8f8d0d62196426781431f3636a20a4c1491b25102e3a4874f0e9a1e8c39887d708ba3e347ce8658874717341fa41498ad60b34241862b018e0e8c7ca8c710a761d3c3a6845b08ba1cc43eb81071f1a1ac432c865702920514357868902421cd43d9840b09ad32b601f8d9499531a7c37f4c9d8a3204d42904c9b8a3214842e8c13509d5166e3568f9e8a770b340d987a90f4e1e8c3a887df077e1eec32c86570b36174429d4c958afe012c1de42458b6e09146fb41b58b0206d22d0c57f0b41321e176829e98e33e147ca4c6d8de21ba4633c6630d99318634090c498af00ec0e44c53806600b46ac4c4f845204ec1a64c4181960abc1428c41039114e601b833f018a08843ae87590ed61d2414285390391313616990b6989313647f34c45986e1a2a620c0c10e9130fe00d82368f970674849409b81361f2a61ec5c10bdd30ee1ae8b2a986f1e2c3f74c3583460e6a619c70d18531a2c3f7878b07352ba61ba8b4c8feb14fc3cbc54f0ccd1c9639287968eeb01240fb90da8e8b15240f842a98afe012c629429b80c63f3c2cf4005867e0012064c57f0b3d01161c683910be90026659838f072200240648fcd041a16e46648045007600bc6194045992a011415282bb05520a6c67340458ada0e3c1c8858b03e201147e681f3041a071c3a78729186e018c0598c648d0f00ec83581c48d0b00ec63845f584ba094c2e182368b730e3c1c88fcd0416331a211c7990e890e0e18d832d16790bae2a385ee80cb1ca403240c98012032417585630ac23272175cd170ada32a2064c0c919b90a063b8874083ab151c2f340c99966002464a81b3193631246278423189a0e7c01d8ae9038e1d243a7874b0e3603043ca871f186a1fd423b848b08fe0bac61d8fc30b3e1a14343864b0e8e17d4064804b198503261838cb3223e0e0c6148c6d190e32f416785b919da340c372833f0eea0a1414080c903a930ee88f857f199d0bae323911f05d615fc691910d05b10bae7e1868919fa) (q (ReplayFast.packedGroup 6 0x1c445b54a138f861cf480b8a471aae284a25ac67309692dae568837116d548267a1840d07f63cda7a1cf4307f23ce2903d1cd034606745094ac7958e0d741ba8a9e958f2f641ad8ace9533088c1478af2942b2a641898a14956f068c0ce8a1495472adc5518fc3158d481630692050cba46e2902c6f30dd61b34091865d1c152ee66918bb8926724cc43351258aea345a7b1c58d22492dde4cb89e2939b271c4e68995227a270a37ec6fd0df6171c11b8c1d00f60652280c64f0a0242aa204cb771ec6102420f841b1ea1480e32890b90d1b30dc3465057810e415a900c1bd04a547fe4f1837b138547f64208c609ed3150473849d58e063da24cbc99713320da44ea51fb878213228fcc65d05bd47de1b083631561478e38691e28f6b13dc3da51f584360bcc10a499786ba0dd44cb51f388862fda8f8cc37218139c62de85e69c5f38bc78c82b51ce111ae232846b099946e62de91238bca15624efc44b13bd420e891802493c30f84108498981b211ca4c2c985210627841938988a1070c7c190898c930b272c4e1832d1309274e14391b906a1273e33a8315210506de4e981b7065a0c6c4e749d393c2263418989d2a3df47bc1b78375132947be4cf836d139947b61e6805c82b31cf40ac51eb86ea46b28f4c167093e05828f3c0e902c1456e37986f722b5281e5058315140d479647783151099478e3818bec926724cc18989009673142459c51e1850e313a834c13320d20d428efc5750bcd477632e828b05b1448e37e86fb01aa448a8edc30104120c1260ec07f2395305e60b8c1ca3b31c341cb5183874e460a857caab17820da45f64c1da15e307260bd0af182d475e24884e6a3ab034c07c51b78de61bac28891b6879f16341e751d38ea606d28c1c3a923062e2e051843695232a445c58bc306c22ab28e8c70b0e1a2fa2841c70d2105473e02c91bca39b06ac0cf81a5141535966b290caa397171c11b51c980360a825bfc53d16fd235e33987b490ab21547b689cb065a212242ac8d712660c9c42a51c786ae0db41b78aa4816f060405b51c5949606645554cef820e33ba5eecbdd089611045ed4b7f8a7e1842548d1c515220d6c5bf51c586da0d5c55051838a96460a8dec6fd0de61bec37591bca38717141f949a9889a10fc4d451c18b8e08ca8dfc07f032946f67ed81f0a3770a1c7ea91b983120c028dbc6650d9d46d624d86cea36724b48d8c43f124946be00d80f8a35b0cb42838faea30f06048c351ab82020c1253dc52514f621723e6c6510e161f32402c4f5025220128d4c3ab21b225b2817d02f202d469e2e38230997f32fc347405180a204528d2c63701a60b7a812c28f2049118e2898462a1c7041433a90e291df215418d88eea34713b425651a1899a467e37b8113233e31841d38e0b037606fc182519f8c12183437b83ab22ca382c0dd8304a33b1b242f7519b88ce19128ccc3e10175465e2a4854f0c21465606f836d02a91ed62958fc30d321ed20aac199072e1e143c487370e7a05528c9c1050cea45328c8c31f1395463e37986eb0d9d425e1479096969f10fc5a7518d8cd20ab28c5c30105fe043c0f651899f22133209dc13b046545e638280df22f1461e0c880bc965b10fc5964a79887e29e2622c32d217219446224fc78e063f1a8c2c0dd02a53f1e0cf8fc6a3071544308500da01a405a8bcc50922f14606099917f850e0d428bec073043145ee0dd81bf05fd3f1e1bd8fc6a2f3066480b87c10f7e1cdc39d815582aa04727e3c5090ca21f367e390168f6b1ed43e651778b0a16ca8bac073043545ce2de85ea9a67182c6995171851e0d428b7c7030c9e1a2a8b3c11322ce31828b6c37b14ed118e2318d86a2d73e0c6a54cef834633ba8b4c6472181459e321830499df037c1b68cee8edb1bcc37586cc87070e0c3b65165837e0eac3218558908b210c4228558917722e445d8558a2c70a2c1804c3b837a06ec61d46d788ce146a348c6370cd91a3634886d70d194586339868ea2bf0d7434b864f0d753f1e3e087bf0fd21f8434586db1f8d457603d8232a2b713ac0c484c8a05f1efc047873b205d456610a83e322af132c7fd515580be0edc1f14b3996721af28a0c7e90fc219448a05153891a13aa8a8d151065a0c845155151945e0c9c595514f86ea29fa822c5152089453665f868aa2970a1c7c8514982260c128a3c4eb091a1482071d14701c629d28a3c0df01c22cba8a1c451228545160eb8212a28711144db51018096440467accf500c5450635c86db0d1544fe14382dea27b14241ba8faea2770cc41705071862a41c289cc1d70662084a89bc2871fa944d614391339faa44c60c483048e4f0414174471d80c61c9c38e502f833e0d94817512f8fa241bc858512d8afe1bd2801c04b20060322895c7e5022944a637e86fb0dee0c141a48194a24f19d418d868ea24b0f04308512381ae0652890c02d19ce012c7d1511f8e16446e0908f830d15445e089830298cf00ec0e3416f8de61bac368416d86ea1f420adc7b31f8505660ac816d02b5048e37986eb18cd047e091816f023d05560ba8154a21b3fec02b8272a20f26b44d490f7888a26aa878cb0f087e2c72526c32f149943b602c81ee97bb2fa421f8bdca1d304fc1aa50b780b607b2849c059216d27e638681a3212527a64f4843f13f1438e39b87710fd2) (ReplayFast.packedGroup 6 0x1bdc304824f0fb6461c181424f8176093c1ef808b17d1182605d824f011601ac82981bb0b1e349c3048aa10cc619742ac83a90fe21bea550c6f30dd6093c36646fb9dae0ff4767424f9542199405d808b00d6414c37b86fb099a445c3ed80bb15421b24045866500de093c2f2901515a12d2676684111ba12a86045824f05c20b6406881bf0bc602ec0378aa101f2413c7e29183013d093e05d808b00de414c37b824f0bbe2d2433286c9202a2b443ed87f122f6290a568cad11da52d2612785df0c0202ec2de808b0dee0f6416c8aa122ca461c5e94ad1881a3b32127c5bd15a202ec1ec806f0116461c1278aa18de61bac5a4424f8dee133426486f30dd645cc2a086cf16de0b82045c08b049e178c12e424f849e022c44dc0bb10db0f84310424f8176414c045860515961bdc72a86f30dd61b3c27680bb20a6022c30c86051596180c30083070dee0ce489a8f9b230e0c1444d82cf203621b4551824f196e46ca11fc243047d20062e283ee8eff1dfc1ff84111ea11dfe6fe83f91c091bee37986fb0dd61dfc400408b9542022a11fcb7f1b7208fc6e54b7f84963dca045d05301762b2c04586f30dd61bdc72a86cc95431bcc375808b20a60ce455086cc95332a647054b738ade17aa5b7cfe70a2a4752568c6630bd52b3601f91109597014c6934ac18de61bdc264818909cd235e27d850718011f661fc8dbe8eff2a8469346179c4636e2138cdc71b7607e46fd408ba0a61bdc1388e5501150e4e2088de0828b2dbc5668fea811709c405d91871f3601bc03583e10b9e0c1c82986f30dd617cc37b8339226a0c140df82cf05120a2c80d86cf0baa13b43bf9183013e009404585e51a6633f45518bdd196e2f24565835b11ae2f52045c4ed234e02148b98b7f07da0e4c2ea8e7d0c2e022c0a2477f851606fc37b91350b7a173c05d90530de617cc805860d0c1e2b442f291b9175a45948cf8ac109d62dcc5518cb70fb21dfa568c60f0dee44d467e83939546093c225839295472a8c77142718176461c7cd83d900de01ac82986f30df61bac37b88011a4e0bb41388aa1035a463c16f849f23aa39da560ccff21e12ade55b8e2b090a387a55bc489090e3bd2551ce5d03f23a82550c6630cba19948d04a098656297a46bc1710b3a11045e5477f870a1dfc5508ad10e1a2b023bfc3850e221dfc55b81a311ae28223bfcb6b02e21e242ce877f154536066c08d91040a07dc75b4e978b1e07aa0b8c17116d52f26559835b1791395633282d11ca939f665b844b160939de19c8c610999395619c9149099933f68788bdd196e33f2729c48f2029393e2b1804b038d1f7656c8a19065a2b8a3b0cf131b260814733424f849e1d820b8c7dd02e1391e5818a6f06e22b7a711ce7b080a39f26d0cffd0a7536066c08d7503f236a26cdc57722e5364674981ff1ca5360e1de856d007641aa6bfc1e3067134b669683389afb15a474b4d7b8de61bac8da4d77840235ea44dc305037e0a2c7ff486d90da22740d5889a9adf0b8452d82d89ad70b84696c2ed05bd348e6968d231aee35ac0fe8d6e9a47348c10181f51b05348e6918d9a9a5b34b410381fb04023952696cd2d1c9e07fc73b4d2d840a07dc7584d278b1e07b2565c4411595348e0fc8d7c8deb07e437a4c2989264752091c5e502452fa676b840f1d992f4e26484cc950f2f4c6c88a871ad92f4e5e9901d1c992f4e10281f71d512ea66c882031ad92dbe7f5848309163bb2543c20503f235ea1c9ca870725185e5a58a410e1632dc225861696c718ac32c4b47968e36846b881f91afd2d1e5a38e8103fe39425a3c1f7040a3ad2562ce9f1b1207dc72d4a438cc6290a556c6f30dd61b340918a438cba28fa520cb0314de0d6c57e4a15862a2902508c26d2381071e0168fa3038d283e0df90829313190c4c44a0d8ace071a3b0c76115550e4e5f48aad033e0e4a3ecc35b12311e1e3ec8786940f0ff42078eea8fb3090c75f823b1ccd175690385d48f0f3aec772823f1cb91d9637986eb0d9a048c3b24383870628ba3b2c65d1a651d865e0836516a90e4e1c98bee8ebf0c6c5d44347870642445194155940e28520a2cbe717822aac5b78b5502521a64047821d068d022e37b8a430f021ddc3c4877f0e7a481c0458bc50ebe05543b08145011e2d8c5a383ff0d32135a3b0cd2702ae04a45e945d5a39a47121c9d1d10c2d022e15285f30dee0e4c5a587810f061e1c5e287650ec21f645b38c190baa022a346c70d0d1a0e6a46bca0d1422235c5074ac1956a2b1446b8ac0950f2a1c54083591541281e1968a06977306ac0d188609487481c1c9870d073124ce6918bb9065a290a477c8ef12652f5e723847f1c812f0e09484f51a592dce4928931088a24b25b5c71107352d5e6ee86891bc123be8f2832d11dd2d26367849f05c12b367ab8e2294b7034407c484b889624ba30bcb57155a185c8178bc28c2f141c5564267865a0c54425424f94b62a7c1ac8a7e82e31c4430b408b96e62d9c60c8acd17ae1c4430b821d02e2099c127808b0b021bd2543c37106b62d2252dc37106b62d1a523c70d0cea348c614475f953e2b0c53f875f150d284e198917b0226445c8b18a5a82772bcc09d8fd482ab1c34509832d02a90e4e9038393060e291c8dd8b4b206640dc60c4a47942a2ee48198371070628ca1c9c3930736)))) (q (q (ReplayFast.packedGroup 6 0x1d446558d0905920ef2211cc2118462f3419f8c24876b032c20884d918e60ea43d280cb0822103c26d8c7b19ca156c292894d039e15a42918f8f0bce300c363844f1f0e27b48058fe500e600bc61c41d199ca156c2b987a50196136c26c83a90a56148c29283f3003a103c2088c7b18f2307c63981cf08fe3e3c2f3851117e1071e008802101f106c600691ae8197071c23b84d9036207440d88ce50ab615cc26c81c7043e1e941d480ca843f40641ee8d3f0906324a065c3c10ae6156c672852b0a4e14a468c8d131a1a0f843158c4300960eec3d0879d0e561e9c22f80cb19d606fc0e784c9032210ec8bb8c6b03e63e7a0e8c7a5075215cc2ad852b0a4a0fcc49e8bf7001a113c1da89e71a320f841eb81cf016e13220d8c1c708ee136c3d285730ab6339452a847709ba136c26c83a90db214a429283c118c241747de8191099219e433e8bad0ab200440d881bf12e6203443088cb11f60ed41aa86530c961fdc65d8d0d122e07447d2821f084529562b9855b07e600341da8d19184e0ea429585230a4a24f463581cf14a9071e26c84cb038d295620b8f8f1a35073e2c386790ab1071e295852517e215cc672817302f61b6460283c114aa318482e8bb316e21fdc893831b039a073c3f687e70e721dbc08e812105d20ae463183dd195631e42b580b3038d318e2948d131a1a11644c38fa498bf0cb45ed47a58b821e942b98d4907ba30c668d841118f51e962b98c2f07ba105c63c45738f4a15cc617c40f19951e961e887a50ae61ec6209841718e91e962b98ce5081e156c20b8c6b0936406487c87a48f37149c2948525181115ce669857318d11e4e2e085588ae7156c672857308ee405450e90f9004e0f443d2879b090612243c947a598b630bc6378c5f0f62318a3c9c57308ee0f442ad9015001a43e450e879319c91e6e2948c3118fe322410280b322011e4e3d28c9f07fe3f7c3d08751194632446478feb191915ce2ad8ce50ae61e4c0068027008200fc1e8879b08b21e947ef87a10e561d4464f8ca318b630c4059804b1f31328e6318c38993f317c6528ca707fe3fac65147a59a5231bc69283ff1fd634823cdc7a90f4a1d443cd8fdf1a5e32246318c9e8f2740541e8849b091e34a469e8fdf130e11622b9cce50abe156c66f901507a20f7c251848f0ae611643d2879b1fbe34bc644802b0f2634122b9c5731a4a323c7ef87a10ea2318c6524cdf99ca010401f8ffd082a317c6178cdf18c53ff620a8c5a98d331a4657cd45082a31ea634ccd30ab6315624d90f9195e31a463d80b318a9334e6658411199631ec6728411081a0fe466985c10abe31d47fe8c7308fe402c22c802f20461e927fec4d91f2e003400d807d0102307c291848d203a11bc24584c118b63ff40ca5023a0461e6c7ef502398de0f646174c4b8a56149c294852518120f045fa46578bd617bc30187150d3e1bfc33c8656941b151c2f54573891e312a2adc55b19ca28342b94d2f87a2311a671c01701f131a629483df07a23154697802d040a4402506c57719c6105c62f8a0d059231a2506c3df185e00b41028a0d19bf1d2438d8fdf07a231ba2b9c55b0ae6337a2adc55b19951ec63d88fde8ab7156c8115025881e3512811c40d19b1318e1668bc88ab7104462f8ce508220fe42ad803b201615046698c7318d213641648fe70746316c631848b0476360a69ac4d907f234d280ec5270a4a30027f3c4971fcd312624b8c48a01711fc1d6902308b3149c294862b08b13ff60af91d49f3f02cc7cf4feb8b823e5a7efc52b0a52444a685c2031a153e8e2518a1c9f3f00a40314f7b80ee1d5a7b9c5db20b53dae2e185ee8747020c1d149959ed607c23b3c7671366023c4ca4767810e022453a41c98ece072275fcebf04e9029600a80a503de3df231fc6271ea20fca31dc63f0c761bfa7b8c6790dfe18fc2644d0f859a343a7abc53b0c4e3d4605282769d7f029411a4ebd8c6a18cc37f4eb7834e1c348f8839a9d6b03ac0788ff68733069c1ac83989d63303c1ae8bd097870dd45e147c58f0a1ebc25d844701923dec3e24e7d8bc6188273bd0a70239388e1948e229cab17748914e2380c2430c8148fac9c0b041c339870d07361e1439b87af0fd2352c25c84830d1537f68148b6a9bf70f0482e46fb865a3eb2236c4ff196d0f6e3018715035a412a0fec0a307b63dda034c46d09d5019e034800100cd07e60fc86fb040607f472643f78b820fda2c8c5910dfd2e1e87780251fee014c13c4b7b837609ea5a8c1a707311e5e2ba87970bd12d165a88b7b165e0d5c5a24b7b86d60d645bd4b5196a23dc45c34ab7956e3bbc788848b1c4907e676a81f91cb5333e667839a813f060c0c5901b23ce03bc04f4dcb8de61b9c30f45a98de61b9c2d4861e9b8f169c2d6869c8b5f112c4fb45a98b5216bc34e4a698ade151c2d9415186ba29a20a6c14d02a238726dfc08300ee43240124af994d62c241b48af8958f2b1c8574d918916360a11ecddd047a3af222ac4ef08a933fe1148fde99fb1c2c8f14cf98e1247425f4c67b22c51c9e18d872697ab1a048b34bcb8d56425a5e4c02d19f1118e351846296ff1a948124aa18d3e4112503c681222d1dfe2ca90b6821b04347cf44298a5610a2399c7030e651bee75481f51cc9182636482e083f307e474f424f940e1dfa045c08b20a6) (q (ReplayFast.packedGroup 6 0x6240c6845f1d7905de065852308c2139c0c4818d08be1bfc261843a8197038c00085270a521494604895d12b62ffc0bb80cb181e196c34f86611a6642141f5855908b2149429480e317fe00040658c0f0a4e30240bb869f0316475a065c5290a4a162460586ad02ee038c5ff85271812000422789f10146032c3cd84990ca5032e07185250a522ffc0bb85890f4a302c2e980cb0d5a256c4ae85271812000429183eb085a477c4068c2b0af23af42ac47a58a4a14a4605844f13e2028c2e986ad0a4e30240008b8b08760fac37991df101a351424c850f1b0e2afa065c5250a52182c22789f10786032a2c4c17701c614942948bff12b625742938c090002180c0e38589157e118c09a87650f4a03cc0b28603030611623d2c603038e118c35686688ecb195c2ac83eb09d1162629285290b1205dc371c50f1a0d05de07185250a522ffc2938c090a22144c6078abf02ee16261ba8be482ef000407185250a522ffc2938c090a22144c37186030eca2afc60784a709da256c32386dd02ee05cc36c86bb0ff61cf4873815713e2104420b83ff1eee3e2468d8d110b121e4a3b2c5290a4a2afc60785230cbe3af45cd837b18491b8e294852501c62ffc2938c090a22303c60585d3089e27c48298b171a8214a4292859d0dc62f9239fc3150ff21fa48b7461d882e104468d44dd8c6a18dc6c340e381c63172263c13f0d560d421dec50b0d75064e39f90e681c7064c071821f8a4e149460940e38a4a1b640bd81730a4e1b7c00080e3014e02ac0c983c1043e028c4fb84770002191c36f852702e605ec36c852514b20ef45da8a4717cd0ef63238c610c6e26243368f91060e0cc488d80611631087e4b289670c8e15e42b883e300be296488d831b064e0c1c1978bb5173a2c6434080712195071e2ba85710c39064e07183bd086612fc1de80e30866131c21a83eb075219f434086f10326148c0008ebd0146062c23b852509ce328426e86670ab214b44188861110e071c10f44dd8002191c36f817302f61b6429285790ae218741f189ff00be137422789d10f4a262a26ecbb70f4a2972263c6f1098e10ba219c1930322148c37f83c10992137c21a43bd8dee038c0c884330992000431b83ab0862028c30185250fee1e9a071c4dd077a261c23b80010a4a0f0421b8fbd0876038c2a2855712de19b4227808b1061038e1d4800101c6117c31b84d91a661e4c11fc5791019038e1f683a90782417434f84770002062426084e70a5a1b243b28bb300023e0436485250af20f7433686391faa472c12d8ac1082e08fc62d80e314612b06000857918aa352226ec3bd08ee00041e084371f7a10ec6408bb30af21da433386371582117c26e8521179b06040b04bb3985e30c2465c5450aae199a406c8cb10192dc64d5844f163911a61f683a90be20094234845e8f4b0c6c88d46538eae194c3fb86031ce21e92465c40d0826346a406d0251a290ef681d88cb08ee000432386df0a4e05cc0bd86d90a4a0ea41e0880d12ca304c52c843b131234cc2bc857107c6017c1de911a94ab15c433349878c160f2c21d48cb8002191c36f852702e61b642928637101b0f0452c8c131f7a31846088bb506361a2c3f7878b16d62f9a3c9c3a90aea1e4a3fbc0010aea15e432987a59a720fe468d46e38dc605cc19581708ca70ff42078d108ae704e4012442f831610bc27543b5835a3eea10fc0e1010e316a000c5730a56149c294852500020ed46048bf50ca612f421a860318222964609821f17cd194e000852b0a4e14941da8bf50a523024625855b886a10dc37b83bb832213221dac0010ae633941da83bb0ca610d421b86f3031613aa1ddc3b500020eec21a8001076a0eec5c583ab0ab6149430187a508ce1e9e699896f089e20c23d2c5290a4a1e9460543bb877615cc67283d707a234642428d351a851e9629485251716113c4f847a18d3e13aa3cec435086e1bcc7f4479b89c613943799066876b0eec672852b0a4a0ed45fd864f17f11cae09f9062876b15cc00083bb0a4a14ac5508ab30a4a14ac52880e117f2317c1da43bb8002156c1dd852b0a4e14942658bf1129a30044a783c10d4e456c2338d328d4f10d43ab84bd0796062c32b84ea8d47456c21a46578d461a9c2ac45af8c061d5a000c5af0ae631e400085730b5e10546a145af8b5e10341ee8cca8b5f000466c43bb8a4a14a42b98a570776303222cc3c308750eee294852517ca1b7c0b986d9065a333a1dac6df02e605ec36c8cbe843f1b7c0b986d9065a1a3c61b8b6a8197028c21d400199ca156c2b980cb09b2087c1ee8001076a344a000cce50ae6032c26c86530ab6087c1f083dd077600043ce87a708b211fc66543bb9a1a16bc62340018a5614a41dc83bb0a6a0004025900b1885087e329852b0a5234ac69f821f07be34642b4847f201611640008656843f34fc3298d2b0a5614a41f18c51043e012c22c8657930e0eea329c3d107b20f5c6288d191a7e16be01785692015032e3cd8ce50f4a032c1f783f500fa149c29284cb07823ef46008519182610ec6088655089e16bc0458b9c8c9702041fa445f8dee10b426443bd860e074618d8f911769032e2658ce5019613640e8847f076b104463941d183a233942ad85730f4a032c26c83a90a4614944a6840f0822307c1da8d3f1a92116432b87a90472) (ReplayFast.packedGroup 6 0x13447904c3782ce253c493871302d221640cb80dd074e0eac1ac835d1166255c617864712aa0cb48c98cc1186323cc6308948985f1b4c2f18c2b8896254a613c2a50046004c07e8168984b1f745f74c2386ea2532610c94d238e4422280c35d0a01307e36386c10dfd304e2ba8bf8982318ec2394c0f82c204cc2fa4c0d850e0cea605c2870be930261ae86bc957313c428384ff15712c5628284ff1629137e26f84ac980b16f42df86fe9807041418d90c2980344f44c84bff864e2bb20eac53d03a91a1e2b6868696eb18145ba4bfb8cba32025fcce0b0ab2170c13b4bf78aea18dc0bb4bf585aa0cea5f9c5bd0b8640d25f7cadf15b2299489e8ae497cf112c227844113cd2f6e4de904316c92e7e85091c3173d2f4629f8c96961f2c3c2238b1c973f189c13a49c9973e11344e44bb5a142189a5d9c37b178d2a662e18a98975f110c5ed4b9b9a620b5a5bdc44316190276051809d07e50a16316828496eb1c543124ac18dd21bdc3124ab38bc6095254cccc3046201ec13c46858ada1a121e7c603079d0c6618c8b74849b093473382471bbd2a26340914894c7172426d83f487e30e8c5d083f094b307bc7e6805504ed0196032874e94af1c6c64a4a5189b211ca526ca4d056a0b1c78e4a4d9c7a0abc71649f78d5645fa140c10505021c9a4f8c35b2071055e093836902ad0f3630183cd0875261e8fe8f9092cb0814890494d9512471c8fb8a9a84ff09fc78c452f8a5e41f2406c63d05451ff62a085e68247048c54c47cb811e1f2a3fcc1130d023e4418281d706751fde31580c722151f16253857920291ec675c8ec1067e3b2a3a1c389020a1d0a3d3c18906a11e96383812909fa1f2a3cdc67b06060c14145833a8dc71a948b842b9857239a236fce971f9a189236ec22f00f646fa0fac1f503ee362236ccd771d3d1b1671984811e590e4e1c98ef48d6f262463046a7859e0cea351c11f0346429a329c65307fe104477546539baa0fe46ec461d87fe104474245d38dee2b2c18145898d1238022b9c5c107e914ae89581948a473b6c2088dd2897f154c2a285ee87070e0c6f283f91bd10e0e20883ff1e510d1e1a38382893315846be44598ade11642f344698656293222eca6306522fba22cc5470a7e16ca219c1bd16f510be386810722d64582211c7e51f290fae0d181a713150ef63c287e90f5e1cdc19684510e1612ec08391611a3e388c861855f00961f121ddce550d99099e18881cd1d3d05360a68daf029e374a11fc44b16b9087e38383210fa21e148a0878283a3031c241862b08b905ee2bb875a82e714240cf90aa81c306b40b340b9947e189204fc09f1f890006292852b0172074455980e1000104f609e857281c314a4292852b17e6191c36f817302f61b642658bf117f229440708c5f2299074611f852b0a4a02e42938bf5043e14545fd851309da07442948bf30002191c36f86dd0db22fe46988a51185e1adc3fc87e90d160c1c18d8f91175d08fe05c852b0a4e14945fa821f0a2a144c0e88001202a0034333854f0c6a18dc1f985d0843f000410f876902d1087e00080b90a56149c2928bf509ba04d40e8893f127a14a45f98523101a087c33e8167030a06b44f3844f17ee132c51f81771952199a10fc6570f2613a20e8c0010aea15e40e880010aea15e430e41d198f6103c63541778e2a199a05cc001017207440bb86eb0dce1ba432386dd02e61b64292821f0942124424e823f21b2139c6c3880d07520fac0c4818b0aea1b0c56383bb130e15640dd81bf12e624ac4bb8887060a099c287817e877714945638529157e1b8c607421f800202e40bb821f0e2a199c2ba85710c41087e00080b9043e1b1438b40e381c6133210fc1d101720004845821f101a15d4361875a843f02e40bb80010af21ec433386c3195d074605c821f0776149c292852918120c1c37586e90782132c0658a59131207421ddc21f0002191c36f852702e61b64292868b0fde1e2c1cd8be682ff1aec83791d882ef14940bb852701721ba437580010c6e14a40718c0882ef02e437386eb000218dc0bb90d91b0e139c0bf83bb031610ec0b986d90a5214941e8880d0b9e1b0c1e0903f17fe303c55f8bd113e2143482b43bb8002196c29284a1158e34042068d0682ef000424e80b900021b1436e81730db214a429281770a42303c5ff8647181a0c3c5f28b7f1d620ef43fe878b23b20cb452b423f886a10bc3ab41778172000431b86eb0dd2038e1e080cb877610ea05cc001019610cc31b80b90782156a05cc00102ee038c2938525047e00040bb849d07da000421986370aae155406580e30a4a108c301843108be300c0c085f1089e27b403780b8884718cc31c85230a4a3af47d585b5084510ce0bb80cb01c600042928459093212744a684691a661a9c1f585590cfa10cc4c344698a4a038c0008177093a253422c80cb0af215d42b88f8b18061fdc22789ed01460f041f1843b00d601bc234449987560ea41d386a288b305dc07180010a4e149411fc49d180105de293852502ee032c07184cb180105de06581770f3612f43ce4177819605dc0c5843108661bc425f84e682ef032c0bb86f3078210ea0bbc5230002032c22c898707d60ea424c8177047e15620bbc0e30a4a05da24cc5230002032c22c898701c614943c9817782ee253222cc63709ce))) (q (q (ReplayFast.packedGroup 6 0x249442b4047812e1c140b683a50756011c41f80f3095a13b4289885f0d2a026421f88568133219c29285550a8615442a583a707522554423838b0996249442d88130ce606a480b80990f79011e04b816d074a0eac023888f01e612b4276851312d2030426589608183069438290170f7a1f0439b810701821b8433b89010186031621f8944818706942928955124a233c41d80930e4604b448f828705b60c1c19888a12185030638290170d2a1ef429283a7075210fc4a28955119e0e2c04cc7c90be610d2023c1a5012e1c140b68525074a0e9c1d483ab008e1cd439b87ab0f82405c27684ad01e6312c61c872b2146138c3ce887b03121bc443f90f30992109425d8882808f025c0b683a5074e0eac0238c61190a030407984ad09da069438280988183069438283a5074e0eac6258883020e430c08e805f0137037425684ed202e1f043f4868f0b320f8a023c8ef034a1c142928477073a0e941d383ab013612b427690170f821ef43f480470f66300c0908877101604040ba8179020e040c28988f511f2132434a904109aa19c43e483e901861a2c347857d08b6193486f409b81ba03cc08e810510ed011e0d287050a4a0a941ce83a507561dc402380c30136041433a8727224e431c08e868b037203142af81ff0b02012406e802b1f1a12b439684ed0ea603043a390171a9a04ac3de85fb21e5026e382804701861ebc1528477074a0eac43b80f3095a13b404d80c70056039c396871b0f46116c25d9161087e3252061c62f0c921a2a04dc4b318f5011e3b887af034a0a9425c8047023a041463d4047834a1c142928477074a0eac06e802b095a13b480b87bd0f8e011c06180e70e5a030408d809b025a31ec095c6750e4e0a14345411b873a0ea41d5872b0a2621ec4048877025612c486340478f6613b4015847707520eac26a809b0e56144c43d8c4b10ee43cc34787270e86431c132857d018a011c0ff81d301ce1cc43aa409b8996256204bc86912fe0694385809709da026680b87c70f161bec412409790d224844bf870b034a203c0b68525073a0e941d383ab095a0374079889318f21f043df87370f5e1cec644842902a6026c08e811b065a0cbc18d802918be24144698c610716258c40284b9012e024c04c84570e3924861d383ab020e0414496409b99120e9c1d483ab12da46a485184e3124206240c586f10d261bcc1c38d57099210f462f8963128e026c4694c89824a04a4851896c8853141c449416d8c8e05b4434897f034a1c2c214849d129225b464484f1202d32263e087e9190a319a214c16d12fe21a43238893093a10a44124c798e160694283901698cf1c2c1d383ab18cd10a638581a5074e0eac196842918cf1a2c68f84f58cea24b2214c7ed0fde1f0c3c5885d072e46a41ad892082db191c214849d02da317c0d584f518ce20fc625832d0e65319e1d483ab06ea44f42848173065a1a4c34a84e310bd13d61d483ab111e0dd428481730d261a54271896882db10a424e87050c8e0ea41d58c7909c613d441291cd1fea1f043df87c70fd21f843c5816d111e25a41ba8c6682db05b441f8c4b065a1a2a0b6c37502da319c196885e98f7132c47a4c798c8e1a4c63d90a309ea05cc6448c79107d3226323869302e61c140d290170f821fa463c888f18961a2c642c32d1049312e1d383ab0ce619d46254c7b8de61a4c37887050a4a0e9c1d483ab024a06240c584c9087a31ec284883f111e21c4441887f034a0e2c04dc1070ce6026a63dc3a70de20eac0c484c90d26191c0b988251fea0dd43e0883f111e220c3f4832d1a3d026e2fe809a885310a424e80dd02d110a623b849d085203cc63d85051c7531fe1d383ab1982464c4ac8c6111f131ee1528c7b0a0a0e947208d831c2931ee1b9882488531294214417382e642ac0d2883e88531c141d383a9075631ec71b8e35190a38e471d8509187220fc85184e3034a04940c4818b0de21a4c37984c9087a220c214887e98f731ec27a8e2498f70ea41d5872b18de21ec63cc375104931d621a88568147028c21e4c73880a3d1a637c35d104931ae1238d8298cf1a5438386ba984715b46334c21984630823d3c28705fe0bf437887a69263166430f492d920a31844b148d9887e2362492c3a707522e2a3d0c3a907561e82412c92d074e0ea44928825171646ca492c451088e24c4631892498d30e9c21a4c63874e0ea44a944f5987213d44494c5f925a25548d84c5b91fa31844ae47098e1225d4387897c8e131c24385897098ab132c3414c51928e10fc4bc44f589ea25e2625c87718c2220a27ac4f512d9311e7638f11056e398a205c3a90756102a621c44d088624fa61ccc3909fa14244b34c39911213cc4424c37810e055a617c0f30959309e14382d88d7b0da435e49558c1e0e9c1d480ad087905960c4818102c9254e3018434929304d485149278a1613dc4b64859874a0ea43f1482b874a0ea420446d5815a1b52268cc2711b6428c4a5816902ce06b442c89271056253c268890f1292255c2798cb7065a25524a4c94f1faa1a8416986cf0e2a11444a944d1929e428c4a583a5075230dc268895709e63d0a268cc3702ce253c4938713035a20ac61388db02d22164851894b09a230bc459839912aa0e9c1d483ab077a111c4a4855b126d13461d483ab05aa25541968faf1e46) (ReplayFast.packedGroup 6 0xeac2e886f318d1028e29981a510d102561d483ab0d261a642e8896c812302441b48697012e050c02380a30a3e054c2aa85430cce026404a809106d202643818047129e067c59c85cf0205025638183a507520eac3278f651ece3d6435d8405090205643fd4091812e011c0518153070e0264046896d0d3225e4385809114f61ef42f987b31f86251c04a80e482a7143c28689568147050c04b80470a42028c85186f1074e06241d584c90257011c26640e581ca040c2e78127012e0264023812b129e25e4419850d0e06193c0c9412b8e16067c2268b391079040e02380970286148441540978206025c7cd87a08207025c3d0818b074e0ea421b80e7988620cc21f882881cb0d6c41240c5874a0ea41d58f4f1ec21204722409b8132011c1d383ab0135025e04b80c512ce0394226882e81cb0e9c7bb843f1275031604b80e5104a13c47fa87bd0f663f0c63186990a4e1c541c38099008e24dc22a80e70cea031418a85e31f5e0d6445840e5812e209404c870d008e253c27b833d0aaa150c00f85510a96318c49f8fc301ca1ee42fe878b119a3e8445d8235073240c441940c58e163fd43e087bd0fd21f2483885f31261026e33986751861025e04d809712e203062268836812f112c04b409b924a030438480c50136039621f83870132011c06187b5129d03162fb843f12e1030649f844b12850266060809912e903064ba844d1075028e1d483ab09d632742714047808e25d405180470182251441d845118c625f2060c047014620ec22389748147011c4ba804701330e9c1d48b8b0189011e26580470146257c2258098814702640238c63087e24e204cc04701c902561d383a90145011e023809881231c2c42e404782da011c0b983a50756041c0a98665012a22140cc80910e6a1ef406084ad01ba05d2060c17309da14cc4b34091808e05cc0b68095110a06640a981070a521dbc3d58091018224ec4aa88c907161c8c0928127122a44dc7ea88f904fa0c6c17440c182e6026e21f8966812312ec0238173012a02441d383a9084e10dc49d4095812a321441281070e1a068c5d24095812a1cdc3c28c85104a1c3461a409580be02540238153020e05b405d882502561994386832d1a96037441980610206227204ac04702a61994083816d0ce60e941d383ab0e16069404a8925018205e4642809b023905e602f80730fe2430a060c1a50e16041c29487350e6e1eac3e084b9097614cc42e84d302f221fc2138740812b054c0b68047012a03740bf80c1102905fe0d2870b020e21743e0873702eb321408e4095834a1c2c33281070a520e941d584ad09da14cc3e087af097602540ba83a7075202442138437089a20a204ac7c10ee21ef440a817902fe1c8c04a809310fe2554438417f824a04b443d8fd5226e09f4393887682f30e141c58c5f10e105d64028385104905ce288840a82a7054c0b9416d82a6011c0b6817391c205cc226881c82e723841d383a9171623620b6c517074a0eac3328c2e82a7054c04cc863089a10fc04c881282a7041c1938673008e209438681a319de054c8528157864e1cdc3f4811d05961a2a0a9c1a30e1a0c9c1d283ab072e33c43c2878901ba1fa43e1868b0c8e12b427685171fea2222060c451088e0304446412b8332068440a408d874e0eac33984f4808f023402388e712fe21a419389210aaa150c33483a50756209438681a3025612b406e8e768257068c193892109da25e47d785330f821cdc3f4811d0596319a046c15702da011c42a815310ce218c09590db0fce1c0c1c583a7075214947e3883f011a217c34a87c90be617f463a4153904a054c023816d10aa15542a1866906de05d40bc888e82a7011c0b688550aaa150c33488250e0e054a0abc16d02ae3db462f8847064e233a0abc16d0aaa150c023866902e6219c4678c5f0e0e055a0bcc08d12d225d42798fae82e705b42aa8543008e19a4381865102e60dbc0bc8673218231143f7878b0f1a218a0bcc5550a8615442a581750996216a0bac36f0ca21c0c1d283ab188a054c0d186db189605fc04684ed095a037427c8c7e82e7194462f88470996233446381a50ce61cca0b6c0471092209402389cb065a238468e8ff509e644f446e808d10e5055e85c87890f86054c447808d12ea25a42798ff482a7008c1d280130756050c8ca80f7234504ae2aa85430aa2152c1d383ab0ce619d442d8c611099046e191832f13950306631887e811b144c4a44047811a011c44480f3018225c4444811b1f36406a08dc83318c6310a081c2df227609f447e87790e4d0396265895c8183011c06040c3874e0eac339867518b50306220893f124a025e2278832811b011c4bc8047104a0dd4383819d0a1e050c4318975065a0e5c3c487830e7a1f840468103123102361d283a907561cac28e8967080e42c2023c3a507520eac0b68097008e050c060808d0e56147425680dd018625a48f58824811b030404b80470a121c140cf90170f7e1f8439d87bd0eee050c23b882506ea44f48d6891f0d2e055c1a28d5702e6201c04680e482070da40ab86bd0b9e3a0a073c3a7075623c4630893881871424382819f202e1efc39d8bc31049030604b804702da1424382819f202e1efc39d8143074a0ea41d580c1102630dc04388510e56217c28e8129230a12b2060c43f0133)) (q (ReplayFast.packedGroup 6 0x7261738007037a072412a85e31096099c1ad83098896222a133c1bd1d75072613381bf037a001c57981c911590b9e13381bf037a001c57988ab122e0a160df81bd000e2bcc12a85e304ff112c48d4267837e06f40038af304fe099c483427f837a09fc1b28eba84ff08e40df81bd000e2bcc0e4887c84cf08e40df81bd000e2bcc0e4c2651d75001e0038239037a12fc3c3412586ae0c2413f4007837e06f40e492011182001c0928375069a04cc4374007850a480446081c9000e155c2a285530a9a099c4228331115222fc18387070346095c3e84267a402155c2a288a70cd2099c7734285a402210c46081c9037e22fc142832d114e3b2c16b82d906ea232c079886e850b155c0df8545054a4632133c1bf1e4d095e0b9878481bf037c70e4245837e3b0a0e4d201115906962d8821482572ee449581a510a5049614288ac800f001c90088ad1182225445588b90e0e0d7429281ab20661e243c081d3071606fc0dd81bd1d423aec76181cd04c609841a088a921e605f404dc671235501e607982de800f06fc0de809b069e0d341738693024a04cc09589351146240c4b588910622001c03c84fb09ad01e63dc878b1f5a25da003c12b11460b9c48181bf037a0d340998891067a074c0e68935037e06ec0de82671d42393474c8e9d06da3f042dd80790a7223943ae87591c2e1dac3a482d5000e3ab2095c1bf037a0d34099812b04a621ba003c0070f6d04ae0e981bf037a0d34099812b03920b9c12281cd01360dd449484fd013606ec28e8ea6800b18c40028c40848b23b41ba8874839322641ba886a8257074c0e4812b039a480444a41c9837e06f41a68133069e1a4c173809b11da22a447b8875033a13f40e4412b837639440df8eaf037a3a6c1a68133069e1a4c04d833d240204aa0e4c25720e504ae4568895116e21bc18884fd033a1e940958a1700660adc2b581c904890b9e0df81bb037a0d3c1a686f122610b6e0838705065e19cc88f90c30d6a4032106ca8911f5074e0e982e718760b6c1068447068a20d2106c20d037606f444b894085cf074c1a2896f18760b6a172c34305ca0b9c7ec4345837606f444b42db83a608341a282db10610d160e9820d08a2112449e43159032114445c42e9910e0d6c48b42db888a209a142c35d11550996132886f06b622aa132c35906e221e2106c0ad0c1e10ca0e9c1d3240222940fac1bd0ec5074e90088a5118a0d641b988c302f223420dcc3d91eed06a634b9072832706f4559417f83763a8204dc13f013505e60df81bd15e505d60cc8e030689048e0098122813f004c04f41738cea041439b87710fd20474393868b01ba434a0b6c60f2385056e2c5820d1fb9056630285d282a715b42b08e6482571c1c65c839481cf3c9c77340c5829a3fca060c369171d026e0df81bd0d560d5204cc4eb09ca1a7c29040958ade179a048c1a31bfa352a046c5690759011e28280c2804707d436c401f8dd21b3a009c047012a004c04885550a86199c04d8c63011a02641d283a90756008c395851918a204ac32783f91eb1004e04d8c63011a011c1d483ab0026008c395851b2112039c38a801f0aa20e941d4824f0bc608cc8cc90108047246421f890a80270e941d48a3d02a6004c1fc8df88027026c63180c1087e02344858153012a011c011854300260312060c09b18c6102c0a98095011a011c01185430026246406080c5818a04ac62690bb01f1054e04a84ed09fe13dc205896682570e941d483ab1e9e3d8423f8f648253092462041038cea0c5434540c192ce0f9449f409b813625c404d843f12862494060409182a6142c048889281cb3ccc6f5409b874a0ea43f184ed01ca023404c8129104a246404d8315196d039604a8099008e150c1d283a907561cac07288590256056436481030a3642ec4128f85189a0c547668ecf08061b120acc12b10b20b8c1d583a90e56025404c80470aaa0e940a2851b2176209433583151db23b4423f8ecc825721641d583a90e56011c28c40e581ca04a6257812a82070e941d483ab1dda3bfc2018f0881cb0eac1d380e518c2112c4ae40e5889623f204dc3a70756244c63088ea812f1bc43674095808e253c0238c2b008e0234487809512ae1a841d583a90e5615542a18715104a025c2f18fed0da2191c336851b09da02643868047011a243c350809b2302253c4798ff5062a1cba051c08b0c45025e04c88250e1a011c1d583a9011a243c395894b1166028c04b88808147011c4598825012a255c1d583a9011a243c395894b003e1544099908909a208cc2768955129e24dc1f28047011a243c04c83a91dbe32dc1b5831511b644dc4794097825213ec1b887ca812b011c046890f0d5a0eac1d4872b0a322162046c095008e02640468703129e141404b840f01c9025e04b80470aaa150c333808d01321c0c04a80a3129e14141d283a902061acc1fe8f368207253c072c8250187302480f8ff48147028c1d28c6f1e7d028e1d483f918de3d1a04ac099011a142c0518825012a030c381809522be1cfc47e40a3874e0eac630812a812b1a5c0d58500812313b44a48926811b025c4bc80970122224c04a8099011a011c4ab8387074e0ea4292870b01ca25b427780a30f7a1f242f98103086a251a081c4ef0146056c3de40e5812e039421f894681cb025c04888930752) (ReplayFast.packedGroup 6 0x61c7ed4535830e3e3a299c1870fc914c60c386fe832b061c0ca440f9a9e2ea20c3c18707f233540c38411081e14c463e43fb88a22c320c3c3fb19b6061c38c8c82830f037466683fb030e336a294c03b0f2a433a293c74b0e3e0322292c5410b6504ae059812a8a3f00b43ba4509888e2c020f3c1e70049140601a83ac89fb127c266433f807a33a207bc03d01ed001619f800489eb00dc37a44db8a9e15042f543fb89b60fec66a44db8a62136a279c5770bd5137e5908651163d136e209841518f9135e26d84de89ab0c9c90144d386ba3eba268c00d1f4d12fe16281190fed107e20f8ef2896f2a2419b44b39b6a373c15b8de0896338ac70c82b71c1d126609f89f688db04fc35590d908e20d4222dc0830b9a08ca22bc0ab0049115638385d706e644ba222c44921ed10ce34f86cc8853169429a85a2884f16342c84013802636fa212c01317f1102e0098c12880f004c72a4403802642a21f5c01324090eee00983ba87d3004c3b243e58026195a0e7c013039d04f6009813c8173004c05c43db80262e1a1e6c0130b510eae0098eb4825f004c09743a9802641921d3c0131b8d0e960098f72873f004c507439d8026290a1ccc01315590e5e0098a12872b004c847438b802635921c3c0131a650e160098d8486ab004c5ca434d802635e21a1c01321c90d060098fe0862b004c7eb43098026382a174c0130d510b9e00984b685cb004c5c642b980261ffa142c0131ffd09fe0098a3e84d3004c401426780261a72132c0131ef1098e00985f0804b004c01242618026156212bc62707e220047a8424585723962121ca89067108763798624833b067c0ce420d80be35620bec70d02f907ee05583cc83eb15b424c41ab8ac6342a09cc1ab07d501a609c80688393004c12f81d31fed06763828b38832700ec1cf417f892e2dba0bec32d19dd05c61bd9178825b143446b412b840a393a093c19913a9026e1ab91f680f30c4c4fc40238e1a41c2010cba1221900760118e4d1cb607ec6b6400783a606f4010807920fe049c04d8007003a0f6c90088b9089a206200ec127000e06f455980070136154c00e83f31542008445788b707ca3b7a093c127240222f422588b8824f06f490085450aa6049a03cc1bf037a001c5798079115600840fa4079837a09540df81bd000e2bcc03c88210bc604aa03cc1bf037a001c5798079037e06f40038af302e2026a010c09b037e06f40038af3004204b40be835900f205c61ed817082fb008404d800704ce24ac1ed843f124505c648b843f121104b604d8007240222e4010844b087e22f41ed88ae824f17ac3c340799236112c48b4021824e01e40b8817f06b20084293812d0326069c0e98093071606fc0dd8843117e1c34196839b0f1205f4082810711522a2445a402180f205fc1ab835902e2069c00381270e2a026c2ab81bf004206ec0ce8fb51ea614b42f18647114e199445f8fd3089a291c106419d832622da0bfc171089a24aa0b8c079000e049c0de882306b22acc40c4079837e06f40038af3123a06fc0de800715e601e442741579b9208ec6da4079837e06f40038af300f21c34483407982ae06fc0de800715e620840b8807911d1055e0df81bd000e2bcc196890680f306fc0de800715e606ec54489110ce6041c0d0809b02ae23544838eb71c0a191c03c890c82af06840df81bd000e2bcc0ab87850736241a0b8c1bf037a001c579882103420c6c483839b0f0a438c0b988d4824f06fc0de800715e6049c410812b9236114448b412782fe049c1ab88df10361144471412782fe026c003812b04d2049c0b8412b824e04ac0b8c171102e113c44f4171803206ec0088075150d04ae38681bf037604ac0b8881103460cb45b587850fd205cc40f8a89066220b48b482d882e3113c095c96f0e2606fc0dd88650256085c16b805f01ba25ec19686a2825721940d58713060e0cc47d6897b04ae23fa093c59903a606fc0de812b024e0b64183817f033a17e40b8419d837e0b64183809b05be03cc4b7846d12a1049e0bf864702561664093417182e2173c12182550629049e093868d065a2184408845110c905fe495882308a224ba093c973107211444bd409b813606f40038127156605fa093c127125505fe4258127824e06fc0de800715e60ba40bf8309037e06f40038af3024e0ba40bf835b04fd05fe0c9809a824f026c0de8007043a049c0bf8ab3089623fa0bfc09b024e0a140bf81c90136049c132824503a609841318525000e0e2c0de834105ca2acc0ce42658356067c43e419d8e261c3c4974127843a026c0e481bf037a001c57981d3071606ec48b888711f6049c1228193125625bc0ce87110bf20004750826105c9087604d81c9037e06f40038af303a608744958917110e064c4b785f90e2227c43c581bf03762a244ad8529037a001c579891703a60e2c4b986730dca0d0c122421d8136064c4258bc50a0e0c220c9c193000d026e0e481bf037a001c57981d303760874455886f1172049c0cf8265048a3a841a1826304c20b9c454809b11590b9e0e9826104c614941c582e50e2622b2132c1bf037a001c57982651159026e29281d3071606fc0dd871320661e243c0817d01361f2210ec1c9037e06f40038af303a6087443c81f506e2241a133c84b1255072617381bd039224ac443835b1d75))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc82690310c4201e410e806f17e61edc406833301423f1438087b30d7a3f2431085410aea15dc8c38ac10c42330c00d811f0676427208fc5d500de087402f83331ad6037407c8493093e13ac9048ac71592405c3e08737023e205c5174127837202960f981f906760ccc3d98ac100f2461c7cd87e5060a0b3c80d8aa3158e02940a68a78817f3dbc76582c51c39029665b8b4e80f302940f987db00f20ccc5178b3d06722d642cc83331cb62d542dd81f71f6d029603c81f3066628bc59e833916b202fc0fc8b5b039602948638a770ee61f0c0938b5480f301e40f98339233202fe38a81f316ea1b7c0fc407980f20ccc0f98339039a32dc05f8f770e2502fe0f9866f07ae07e203cc0bf0666206403c40bf83e60ce419981cd014a07e41f08ac4814b06b405f81e90622188417581ad206202846b480a521da150c661431182b615420e6c329062228b203cc33314622d9c59f8079039607346b48b2690430da45a1481f8aa6441240ec35b15d1206e1ba8a749033453c5b4481381d203bc012470d8e1a1c1c5b64713887e14145b046a3902e3eb43c28737196e1c4c35188132185205e51a8375140920561b7836d1509204e083814f14f9204634084cc8f671ecc5ac832914651ece195832f145d1c160078558808f2b7c56c8ad70e0a011a29cc1cb03d60df60048538866702ec408871506fa1ecc0039053066618642d3824d10290cce7cd8157000e0df4829823916ea1e9410e907506a20a541998812902b0ce4409c7db0f550cce1478295066520461be81570b8608e42f7857707b23ddc407c6270ca520361a8822d05cd202e73f8d9f040a3d2a404c24115160dcc54a480789e2141c53643258a0a0c92402c5750ccd01a6012853b00d1045608a81948fb304f4325461d8c3a1f646dd48039b323cd41028e7484e3360420a840d04e12006580843f16051ffe58c84fb14dd103e20790cc8ff7005412843258a1e29ba08dc11b0ff60c741928a4e8ff7272c197832b14711f6630e87d88fef10342088dea87f30fe476747f19cbe3bd415b8ec4862f3ee46c6430b86160c5a1bec37d0c41012601580488fcb0c0c606830483ff158c01687e4809307fc02447ef8a7a152433347e5840a400a25fc02b097d0df61eb8f7707ba093c313878686cb0d941be8a9b06ce2ac23e5c00700491f261c782610e5a152c8c547c79412292a3dfcecb1cb6092476b4319871e0c623deca1b143e0c845134319822617e47c84317862e272c19583188f73044c340828706091ede03f8235046604dc30283da86fb0d641b98aa486e33c3476986891e210d961b8837d06ca2f1a3dac1df04991d8e70e82cd1dcd15460a581cb001206b480285508c630df431843778aa6152c16f424186d60ddc1bc8ab082af1d8c0ab82470482395a3d9c23905061e823d5cecb1ba2091c72d424d8bb2177c13382748497093472e8dd304963b92051c71501451e9638a85df01711e8665a905118c91e76180878d0dd21bdc7ba478d8e5a0c023c5c56f0bdd1e268598f7c8f031cb418247798aa2084205fc06b017d1a5e57e8697164115462c585508eef03b40124775968212b23b8c6ab21d1187e38a861e8ed7134412845e98aea2f442f44115802a04523b2c5551fa51d7638a808b0c490876373821c8dbb006c05742758e5a14c20cfc39104ea09dc02a819e84bf005436e41d384be074c1c8853104f21cb42c981ee8a1314244d3475594e62c245148b25235a2c820cfc53903dd066e0cf819b13551d0e29885390e5a07ba3a0c1af06720bcc0ca473f890e17da39ec5f709162bda39dc5bf0d4a098236ec00b0db919f6297867d04c11cd64cd89db13da44f44f7470b97561c2c5f54733899600841f1472f87ca466a396c67f0cf60982391c44b0e4517262e485308e4711344f4471d8036330a38cca9904e91c462e18260822b006c08a470f8896271a0b8ca0313f605c44ce470b8636292a384c07b015d1c0e2f7869b04c1131626283e28dff189c12746cd810214ea1d3c0070e2a0e9c36646f5800e1c541cc861e8dcb072c004854b05f2164413046e18a3a14841f291528dbb005c1ed46d9897a3fea368cd2d06751b16807837106e629ca236c28d004904fe09f8fb308d91af62f58b750bdd1aee2ba919c818f031c68746b585320982354c6c30aa51a76003869c85370bb488e40498092160414d469d85d20d4a34cc53903e11a566e186891b8919260688024848b192412242c585820b14734468f827a139a345c085004919de1f284e28caf1ba437b86228ca3035408a431397be0c4c5d84649859a293231ec841207a32c231dc2c7059238aa085c1370049036e08580da8c630dc45c7462f98e226222fec577084917ee02c80550329125e24b8cb28a5314a43e945f98692065211fc441047d03f600d80fc8bef17dc2fc8e49090a38fa2fcc47908f6390a2fbcbd71c9517ce35086ce8be3197c20545d3815a3ef22ddc70b224e3e0c60145b380fe06522d4c2cd1b210e2e198838a8b4b09b48e5431786160c5a0c3c1871701109e0c384268b47061c83b4591830e30122bec187182115b60c38c1e8a57061c2954561830e1b722acc1871019108e0c384228aaf061c7b84555830e18ea2a9c1871d7915460c389948a9b061c7c3454b830e18f22a1c18721290b960c382e48a73) (q (ReplayFast.packedGroup 6 0xafe0118bfd00ea00f4368429787be008c268829710da097c1f086250e2a0bac01184d107b20afc27ac53b0ca50afe5608bfd1f7a174c0c881ed057d13a62c084f48933178400383a504fe165a14bc6032386194a12fc29706720cec01183e1043a0f7c43685db0bc6134427483f304be17d48c084990a3a1f8a12fc02310da0a5c19c833b07c22b041ec80070c0a189412f8075007a094c2dd84cd0ce61e242cb828b074919ce6b5826b03ca17c22ddc5e10bb6132c6308bf71ad60b7c2cb916489d30a5c19c833b00460f6443684d10c0610d42e9857308fb12642fa42c5858a142c56744098a420c0455b83dba17a0b1455d429787be0a5a1c9c28b05ad0a5e329829704a50d8685f80490a0e14141948a7286030e4c7128eef0b52398a14bc02307c21344436853b0c062ff403a803d07b23ef40c1818b0bc6058410e830100ee0d440c8857315820a5c15fc3030fb62d2214bc075007a003c1ec90f5057e12641b084cd08ee0f6c14b43618996032c52883db1d960d8485e809e87b701e4197c44d13090c06302886d0bb60f642e9863f0ca50a5e7658e5b1ba23b3470d82c718d502be0578194850b1ecc3ee41f7804a056e09b81f6802717343ec801281b731c465840a19dea397c1668e1e813f19f4346836f06ea2a3a03cc32f0d45008e01180ba80df1e340dd82fc80d713ac27484950a41008e8cc80a120a6056c01180db00d601bc7cd9187158239f410e8301060a06ec19d809f03760f7c14280790fc50a1619d801304a5036e8cc80a120a6056c0118c3b206235a42dd860503ca0894310806f1f36461c560821d0f3a0e941ed833b234a19145fa80da82eb01e4204415988fa1cfc7aa40c3818640ac6ef40c3882e104477940a1913602843398f768143056c14280a1004617840df85db0e5a0e3c30c861b0a96461c1d2858b060502860df802302b602841458287050a178413e809f0172008c82987010bc6173c0618159065e10fc0ba41598046178c7cd821d04a6189c7658ac70046178c03c84e915923b4a061c1511d9605443aa83250185028614280230bc2056c0df85db0e5a414c8c380bb06060564029825300de0e5435a83410142079414b84248d6b413411b8549239105d635a8be1154e2ef40ba8a488d6b0cac1948a52865f1f1c194832f17d51a8e3518b0281872004351843f01862bea351cb1f065a288a346cb8906f62aaa33ecacf17da0db45d1428582b6008c0df838f0cfa186430d854b050919f60ad82ed05de008c2f081bf0bb61cb4829879b074a09fc2cb867387b202ea1d4d17b07510ba65c4843f1709056e17485b105d2056c8ba467192661c2a0fbc00703ee0d4a32ac0d703291936147834e8b77008c11390308a5f2c2c21f8b1289ab155c1d244d3801a17d2174c4d301750546174815089a7008c0ad83df07b21f6c7bb83830867189c12943618fee3caa199c33308662e241b08bc0886734ec1b68b7c86672aac69d8a9e85d32be41ba835b15fd0546539815114d50b16286850f180d0a162d383a484571c1c66287d083fb10cc28d41f784561ad41a841cd8eea0b7a060c0c116f1026e04d8bb282b70b1405d411d80fe08da081cd8f1d4e07dc73140a395ee1cf43d685f680f3451c28e40498a0a141c558402380f20ccc08180230b621f72011c1030b6201e4199802315aa286457181fd15b2068c44a81030b3201240518ad31cb61a3432a83dd0d0e3b32011c33300f2286457181fd15b2068c0818599020a008c4e787ed0fce1ce43b7811d0e4e037413e82b105ae2b4a090d151146646445ac410383fa45d4024833300f21c540e641018bbe1c5414282670a5d01260248d6900f20ccc080834703ae1f72080c0491ad2028481881fd00f20ccc08085990242075c56c8a1915ca2b8c56f8bef0a0a06b4269872115ae19cc0814121809204046b4815b009201e419985b1200a2fba081c31915b904060248d69014230ec03c83330c4233dc17585fd0202075c7e28bee820301246b481fd02020f8c0398fdc82030f6410d866e816f09fc29840b194622d9c1968b54809301242cc81fd00f20ccc2d385b1112a2b6450c8ae515c62b7c282832d09a61c8426a8ad70ce219d456982e913a62b52024c1fd22ea02ec310804905d64132024c1fd22fa01e41998ad914322b94571870d066607f403c8ad9065a068c560861301623a7c1cd8ed50f0a1cdc3f480b70606012456a40b78202423405b4049865a068c08281030242047432680488aa31c540e5800903761ed216dc67d0a6107f616d85b103f9150e59d881b1655091606e824483fb0cec16d81fd0b620ce41998079112a028e1c7808b0e2a169c12680a283fb0ccc03c854306620b6c1838adf17de06b40fe843f15b5150e16d85b106710b6e16d80ba862320548b68b5a833b0da40ce42db85b61d74039833a843f0dbc10f42db858a01cc19d807906662b9431085cf043a0c1c56c8adf227a011c8c08a64839b189430181cd15b50b160398338839b10fc56f41b98c0a3a5a0a6c5fb03d901e605d81f300f20534045860515960f840f9833b03f1053603c8715152501e603c80ba814b16b4130407987c201e430281f31596180c052407981760f8403c4127965a2cd208fc5d5023d01e605d862105d601e208fcac716961a8c5178b5b05b62d4a03cc625024e) (ReplayFast.packedGroup 6 0x444406404f8046001c5a487a7009e086408d87db02ea176c2f0872d05fe0a2c24c83a5078601e4207850882eb2d2402782190f4e046c3ed90dd060606447be82ff050e06246e586f504b21fb403b8174809f1e9c5a480070b621f6c02785a70b5a186430d85db074a1f2439680bd0c821e22027c7a716921f6c1eb8657060606447de804e8f4f1e9c10c8b4900f2008c10c8d23089a1eca3d3c5b10f4d1f762e086528f4f205c5a485a70c3615bc30c87db140e13343ed811b000e1e9c3ee87190f9217043f148178b62169c2d683d71692007414287870cae008c003811b0fb601e417f828b0a122eb41a7419d935626444d8819d1349022e041808a902b269c4d58c011361203605591ec900347bc8ff899882ab055454b8a0b06362aba1fac07d07e91ff64da89bf065a260a3f4c1830756058a193c07d03290c864d8844d16410c7e3f4831f0642292a18fc327063e2faa3fbc49f0a411e9e3ed87a702351fb61818189140e0c0c328c4cd030247a22fcc6510bf11fa64e58b89065a28ea190c32114bd1f9e249849105c23ea23eec49f093a0b82330c65b0cc209822bed015001e15f23e8c55314a91f2e30286a48f8f0b6466882e08f871814201464d963e2c0c1908aee8a131ecc28484470c9a2c423e0c9a916f626aa3c6c4471731005e00b878c811f023c044899a829b0df40a6412595b22b54569812515ad1dce3e08d5486533dbc3b983291dcd1f066f682051b6d1ef621d80ab20911ede2a682608f6b023c04489908f6726044d7832d134d1eb63428d6c8f3b162c52c440188023b32341c531084e1a0a3c6c015028217ea3bbc72d05fd1dd68c58fcc84f7062c13d44b181ea1dda194c2c31cb9035606a82a0863b0ca418e84b08ee73dbc765470f889e1c3a1a7c387086908b62ac8f690545042e1a78351045a042a3b7cb6b073633e460c46d196fa0d745d1437597f61dba1b4c3750da22f8c1b48bbe86c72f041b18bec8edf15d418486670bba1c9a3b5c44f23e50dd6368837506b62f3a3b1c763089a10fc4ec4763975e277204ac5910129061e01e815f02ba061a096c12d15751d7616482af1e3d1cfe79b83ff1bdd1cf614591f88e4f1b0c35f80bc8dff1c5c2c846a783122f32345c4391ff5195635b84cc897f12fc70745fd887e2d7a2fbc0d50049098e13183d90991035606a86548b9b12743f145c987b23182244c38f0fb6331a200c6851cb507e60fc84d082b3281c26640a3814617dc2448158823f17d41a4825281cb3ccc072811f080237a2165c2cb07dd16067cb854f14a10ca65958a2b06522b4a20fc5811d49107616583f488330b1c2e443238646375420f8eee86470c8c20c841b1bbd0c8e787841d1bb50c76191831d145d172615a8ec28b3b39743438eda83fb07f4290401f87be167400f811b1691171672d8e1b056a3b022cec01f067511468cb8552859717142e4403993462bc42288aee806b388477e82cb1db900c60188039006a36ba268cb71089a112c4d644bf859639a2258d0c514310c061808e648237046c3de84b1065a4642258cbff160d11f6870825288bf1d8c72e445d886e10d482e818303221bf2180ce27059a3c5213ac6c90bd1091612284b0835b1c9c22d412f835a04bc6ef41ad882e0ff46ec412f87fe3c1200fc3df003d047e7998de4817b0e3c13a409d825e1a2a00fc11f003e2d2422e844b00f1022e5cf872080eb173411b84c70745013e37f8258803f0ce400f83d90ca6094c31383a3010601d200fc04f0672047c1f083d91f36461c06186530bda170404e808b226e17ac05e843b1f9214f42ba81ad0a7632b431f869f209a055c18082cf03620c1424f801e8603030c32985c10bd615d42f6838f05be0bc42b68300809f0ce4268804f07b2030c329853b0ae601d682e847c809f030c08f8339097e134400383d90ca614ec82e876b02ae117c01e8075004a1bdc027843a88bf194c2e085eb0aea0e3c22285ed05be0bbc178845f0603167418084151bb9117e2b9853b0b823e5c288856d08be1332234c51502d1089e11385fc88bb117451286a716091176234845c8e7301dc393d05d0c4d1c861d184c700ed1c4e37b86f30c8a0e1a292c5490a491c361ae8afc8e173b6470d848b1d991b7e12985c301291b4654e8abd06ba2aa2222ca6916e50fee8838b0f220e11141fd46bd870e10ea35ac30904f100c66ea80311c3d1a9e1968b228d4b02a41a046a397421dfa2cec169018a2a04541859d14c91a3654484cc89c313843a0467d8a422ada339c53d141919361968a208bfb079413045bb8a9e1ff225fc00f1fc511563bf8595004101d67f884d1007a01d41d486a721a110be00385fc884b120c25f440b89f21152188c00708490906003840a82f30904188412382f2048a201d0ef08050fae00383ea879b0cb42174345868a0f321cbc681072d0c56003831484d3001c13444098d4a19321ccc4d9092a14fc1fa801b0a8211ca1cac07100da1f2a1c4c5df0bb2001c130437d83960df2140c38905010d560df8394857f001c1aa4297800e0e6212fce1b1d9a396c2d48ed8823f0f7c08f8652808f011c572411f8046097c268886d0a760a5c1f086030c4a1c54175800719ee1e4c15f90a104a22ff403a803d06720c1c560805f07b23ef40c5818303221f940b0815708122fbc265811f1545))) (q (q (ReplayFast.packedGroup 6 0xf640344017802e07b2351d0690be919561eb8587869e1c8a27dc4350e4513de27d8c14871b0f043914317852a202a105c07708b901d62668bd5066d01a603a80690dbd07de0038077010607da034c0bb00ea01a427b820b21760e342b78f931fca45dc29285870ada05a479e87e50cd5082e27b8069000e01d410585dd0ade16ac2038b7f062e0cda27bc0750caa3f942c3856f22ee13dc19c838f0ad9044685082530bea100c088465580ea082c12985f18806194a21ec3370caa12da1d5c8470cc2145c1d5918f04f101a621e806900ea3f942c38f93067644d419c443d80ea15bc2ee800700d2082c2d58407062e094c19b8bcb0746194a18bc72d052a44ca034c069000e177403a856f087a0e3c3968f9322ee15b42688103081a0c5a27bc0751f26094c20187e2887b01a419c4403976a01da0e7cf85096d01a603481af039e0a9403a85ab000e177421e866109ee100c2f8824489ef073c15281f304720ccc42e443d84a606bc152820b01f6100c1998723214201dc904440384a6001c2ee856f0e5a0e3c10586c90ada091417786fd04cf428439141cf80d20cc4387406980d20cda088c07b087901a600380750b56101c32e8069106a01a403a8253060e14441d183d708ba201a034c07504a6001c2d584070cba082c2b78069231e025c1eb84cd021a0444021840300ee1f8a088c007059e06c4397881680d301d412980070b56101c32e856f04ce082c2ee851b07ae13340e784670e5e13dc26482cf21420894088804300d113de03b811d013109a626887230d462a1a0e4c269021a07221b1c4f706c507260e4827282e305c44c6468b83b20092341c1cd207a20c2308c66f0fde199c266910f21da18cc26445f1908212b220dcef508363c422dac9651e81163602185f688f73bb477a847b1ddd12c634583e288eb189c5224123824641e2235ca8702a211d203ac0bb00e910b642b8d7487f70b7c6bf84b080eb0f8c03a83fb04a6170c2c68611085a194a1fdc25300ea09b454382150c1e0fea03ac46b04a60f8c41584cb0e2e17c43298077010616d42dd83a300ea1aac7d582f10d0517c6235882b0e2e132c1f18253037a0e44111822510ca0f0c1e28439015a428424085f109620ddc6b581cd14c61a0a432cffb042a2a1c1fd482b90560f8a27fc4390e45024627f809088d70f8c235882b84a6194c415862690b709b4425446b84a60f8c265846b10b62192434ca8709a1216e33285e5109616547fd826d04d610e418890590746144441a446b8bca094c2e181bd04720cdc19d872d042a077c737866110a2124c2468043108e216c23582290665219e0de8387239e0a3c37e411f839600240de83a307da004c08f85fa8bef072c00481bd04d6076411285f690cb2a1c10a84d090c71afc361865d0c2d212e425877e90c30914387446b866e12b419d81dd03be0094235840690bf0ac420c8e5890bb03ec23b859c90a7214c73144518d861144336485385921a1c77a448190a60cea082cab9020904b624086d0820b0414096485b87c639747718d8b1db61c8c10286870782317242cce5d1dc6362c76e8cfb19cd215e74591011d25215621b84350156349a429c1d7066d1dae88e83e2815f17ec17980ae8e471c8c3b54851880e099c32244b7896e1332427d18f109b3d5c3f1484b86624472424cdb50d0e3752405cc4f101520f60eb8214900f2f74403876a866720f419948478a2e05a241dd02d082a10346ea4781a24a2f443c08336906f062c0c181608e4b398c78682051b1d140603e853a88eb20dc23a8e811ca239ec6b881b50e4a140223acc530e1a20ea060cc7108e9026e060894d1842026a422c77f03d23a5c02a843c81833084060894c9087210c2278a5d02e62eda421c98b02e627423b5c76b13ce11044f4445793fa113c60d40a7814e115a41fc055087520f62258a909077071434387491e763acc8e98d9c907310ec0538572900f32dc225843f0a0e2ad23ffc8070ffd1d76343875c906f36e43438dee906b1a6c04b88330e7a0732419c493059e1912418ccbd05bd025e37480968ceb19d461944819e9238ec2408f38905f3684656461786fa101a2d4c5751512318431b910f080e17742c78726880b20bc20285a90c2d20be6398df4905b057c0ae819481fb003407e482b87821332121c2cf048520a62a68fe490170994182470d83ea15ac2b18f5a86d30da41ed86d1901639fc3438f3886df13c45cb43639732141c54643578da20d8c1b7835717b104b655c812c8da31b445c4468d96421c3458144f789fe1434547410589ee1434561409195ea288c58e8b03020a0242299c68d0671050629981950e5e0502413c00b19c5209627f84f71739208e4c48c71108110166d884051c6d14060fa8500903715d42ee83430e4d206632d86bf084e101a06dc2df095a036c0e646f98de21bdc37c82da8c971704325462f8c5e2d0240bc5730a361f8a387c70f13912036041834b046d1fb66a882071b851f267c884cb0ca91ece10082071d251e9e5758a6706b62bb2275c3e509d51e2603d81948ee337bc2068df08e57005466146f5894a441232ccb410d5626222ebc5d70cb10a5e38a82970c4519066e980b31b1516ce03d85b28a131dc422d872a884b1a242af842486bb130c34142ff96060dbc59042199362269c1ae89a482eb) (ReplayFast.packedGroup 6 0x9cc006803d107a0942139c7e308b6020c1738b9e815f02542f6826709b6001c0c7815d02be14547f3851701fa15cc13982e50e1e0ab419b838f055a133425b87f90d02044c8fd80ae85cb136c2f68c5701a20a7c670908905ca1abc128856f107909ce19d836284cf099c19b815484cf055419d8155012a17b40b4851708d209cc1d481d704cd0ea604a86af0ade136c2f6825120ea006c85d8473190e085414ec5c9099909ce04a81550bda05a428b8469106e422414e81d704e50a7604a84db0bda1c3c1c786c7048a0a7423e82f1099a10f47b1856c812b022c04a40a98a9219ec8c540958152179413d850f05b202a436f809501d203bc00383a90a920a2c5bf8253080e089430683950421101e2fa801503e21b521d4c2d9080e16ac0eac21b0426077c0ed867e82eb19c422681b6815316ec04a850f0dbe03a4077800704a605d41128223004a1f1c05481e30dee0ea20bac175012a143c36f80f3143a194a0bac50f05b2075436f809501e603a4077800704a601dc3138083050e00942fb81eb003e05d426646df85c2143a2fbc3950bed1b564f082128bcf3fbc60744598dd21be2197c32f063d0d8e08d8382812b022c194808b012a0b84387422d803e103a0fcc3630a420dc204ac50f012a022c16c81f9050e116404580950bca09ea0fcc095045a022c13d853d0ade07ac0fc427b803e0074268422d81160b6404a822d050e09ec22cc7f708b2179a345c1510eaa0c9479245e7803e169620781510eaa0c94770427b85b20a2c06880070b4a03d42f3422d8722022c16c80d104f61c5c840822c84f7022c04a85e504f619ae00f840f09a109ee6b391770a4a1f1c111827b1f9500762078d67003916962f283090d49025604a850f811613ee194870e85f70f741ef821a85470b0415d82c31c79055605f870e812b022c16c81550b761c5c3ea82a3050e06bc04a84fb04a617d42e1811d0f110a8e045815505c20a8c16c41558116001c0aa91dd080e16ac287415581160b847d182fb08ee05545a442fb81160b842f285dd1f46001c2d28d6f104e1b1c01e821b042216ac1eb81f120ba213a04ac2fb05ee025410942a38b76034415185f703ee094a0aac1f304720554424460d844a1a2a2fbc6df043505560db808702a9179e2f285dd0e5a46ec17091dd0362101c2fa860d03ca2e9a2d2c2d905c235bc0d8803d008a094c108821b0b56098414785a50a95143e0ef821289f745140eb89e089ef143c27b435b96ee265c4eb835b133d05f64cf89e3131e05f450141679c7639fc1668f4c8263043407c8f3d0aae06340c28166810b04c4042447d871e0bc42c8447186c604aa045c06907ba022a22ec66f0daa21121a0c4390efe21520ecc0a7070e1d5a095cddb1e1a398c6c7812b1ded031678a8e691dfa36540958de08117031419d8339003e022c6b58868823f385c1668e4c818b03141488068818b072c00480c5000e01a42bb811f05da0bd40ef81d9091e21420ecc6ff0bcd047e062806903b2022c19b83b1093605a40d787230aee094c88e85c305be219c21a880d023d076603481d903ae0a420ecc06903b20a461ef821483b307640ed833700d215dc1c880c501160ec414885e70b761c5c62a859085230b7c0038407052235ec1a0445785be17dc12940c5818a01a42bb808b08fa0cec19c913f0aee405400680070bba1cf43968d6b0bea101c18483d10b2d03160348577202a00fc10a80c51cde022c43043bb9b1e02cc6ed40c580d215dc062847c86ef3c1c71284831e21031619882a500d215dc80a803f042a07cc013800f0016022c00382390d5a177416f82531ff20ddc36383bb168211c48b28989067a12bc2bd8595207a189c21080c510b20dfc3bd877d0e361d341dc81c11cc10eee034808b0aee405401f8331000e002c10a8253001e0b7c7fc83770dd21bac071872286ef072c004869906fa0eec1368376880b0b3c84c4355868207c2045cfa300d301a4045820f003d07d600385bb0eb6161a0e4c70d03ea3a242af8e86822303b406680eb0391022e0888069000e007c104806d00e2194c045825282db39843438ee8811705b437980130116020c8e58355066d05b6850816c8807115c225844d140109e6053843a8223094c22e8069066e04442dd801f09f619ac85a807100da082411c835508060a8400d85f504f220dc04d84048cd701c4036866b18ae0d541294405880a1cfa36ec263099913ee03486fd04a6007c1048073011613ea22ec069022216ec0ea8073000e1bf422e85750b471e4c2c3445d80d2007c1988209022216ec183845d05be168c33fc2530b8607dc61f82a28b4701cc8508279106e201a22ec069003e082422e865288eb3bc43438e6488bb094c22e808301a20e5222ec08b04a50eae09e84ea82db11d40b6439f835e03dc36e85a283ef08a4146839483930cdc67491da82b703fc082411182221bf4034801f00da01c403980070de617940e487230c16094c0fb843708ba056c05341c9803e01b4038820900e6001c37986eb0bba1794184860d026e13341a183ab035e1b3c1a1860d0dee1794246825310a209bc112839e826f01c40e4810d044a0e52088c6fd00d201cc00f87230bca082412981110d4208a41ca815b026e165c1a8867f051a0cda405c7e30746094a039c073003d1f9636188188dfb)) (q (ReplayFast.packedGroup 6 0x4f403a848f0936132c2e7821b060e06a402483bb0c82026c04f90d9159101262ea8801139a05c40be821f13ba01243e6417d82fa27d20d4c075012a16c409e84a304360cdc1838215107a39bc0ef81a8827b0edc04a85b100ea1784003821b042a0c1c19b84811cde0e3c0ef81dd05e60e940d481af04a6010c390813d095a11942d98024827b147409e86e0835301d41228007012a0e942f085db0e5a173c0b485e709da12340cb86450dce1cec82a81a905d10ede03a8493012a16c4003821b042a2b0410e82b3076e0e920fcc021052501d60fc807506750f162d383d70c32135203ac0950b6207e456083c504120f6403a8498878b001c04a81f90bc213341e28a1d202a0f4400680950b62085410e81f9000e0cdc73781df107a318412283a50bea119c1a88519026611c21e2c5b1042a087456082b307c60e9425e83b79cde19120fcc09503f2046c00f83c5003e0edc26643c5943a0f7451b80bf081e268a1dbc5e10bb6001c22c804f0396002417785350b4e186c1eb8619074a1cec4c390ed0aad0bbe20783e307821f020fcc095076e16c410d807105de07e44e543b7812a16c4560821b00e2084c17d81d9000e13341d481690d4e146426484d908ce0e940ef830d07050ea607e90fd04c506760ce81510c810e36783847f1e210de600f836f950e1f020d4ccb703510dae19d837506710d8e563844d06b50d7e3d98da9040635d20b5c5750cda05ac22884cd0c6e47ea1abc3c30d790c4e1f1877f009d017602e809c810b20dc042409d82d239e4074809c84df196c35f86c30c2d06864e38a3b034206a65d18b8916fa0d5c0d4424d871e093211dc26f0625001611d800486bb141c27b43338376218a18dc0070d69056e0ad8b4c815702ac84d40d98b8e03620dfc1bf0c9106f60de871082e70c6c0b9424d8e2a0932193c1bf0dc900161578004860b1e9431042f18ade16ac1304247848e397a177c0bf19d20ab20c3c5ab07b2061a159c5ab07c6165410a42938ed60852088c11109610a0e16f804308d909be196875e84d30f1413c426797b6450c4dd844916b9091e76d82471ba907661ec80c0830f08242cb417f801a33b20adc36b06be0de45e340f181e203ac01241119f92020c22d90d907ee00941e2905c82133b6c3428e5c81830f5c10d40af80de3e440c48650812f061c262882c812b02bc7d18095012e111400f83e302b6026624f883a812f03041ec80af007a026404a85ed000e04248c78097022230a40bf84cd0362098a0bfcc291f4617b400380ed04f2059e41787e2822302542f68109231e03041ec80af007a026400380e904f21c8a084c0950bda136c05780c1007a05fc24f84cd07b209cc084855b0e4504260d681568183025405780c11f623e8c32940c1822202540578fa301320f8c060810902ce1f8c26d8fa307c63e740d785ed000e170409d882f01ea132c07680a7078a1f64012852b01061e820b3c49f02b70e34266413b836213341e0853a822302bc04c809509b6001c07780e9022215bc7d8811f83b21c8a088c099015e03cc2668fa3071a0f8a084c09504e503de04389b881af170c09d907481830cc410d40af812a030404c809501ae02bc08480f7101d042604a80d7088a007c13483e281ef0b7c19c8d6b050e428483a40d7812a035c1ef83d901ce06b432940e782ae09ca06bc09509b6001c06b856f1f62195206bc09509b6001c06b857707a217ac2e0858681af026416f80af06620c1c04a84db0bda035c141821503960f8c1db884b00b6216c13580f7012e042421c8dfb213e0e8c2fc83491f56065c38080e68213189c3f140e7887237ec1d180ff08a627fc073839b02222eac0848be4822311344ef40f78d8e1b041ae856c81cf1e143d784b51086113422589f281af0264057821506621c8c5d0876a815f0b8404cc09501ae111404c80af2026099a06bc70f012a17b404c80af200e025c07d8fa301ae047c073803d022203da08fcfb10fc5039e04a80af0132035c19b85ed107a085473780e706662bcc2e1813a81af03ec249900709b6001c1568c5719d20cfc86c800d0ae6086c2b786548133025404c82b281ab047c756409981320254060c5770bd6170426d800707a2161a04cc70f015e025412280bf1cde0cdc06080bf048a0bbc0f984db0bda06bc04c80d50d5e15bc06b871d0541035e1c783490526065403d83950429035612284db0bda208c05180d505422d1406b815b02cd0356638810502ce055c429409985e20bbc1c7851b0d8e15b423e826f104631c415080d50036035c04c843107e5030605f824505e20bbc1c784db0bda06bc06085c304de15b425684cb0c7a2ed422d426f871e036489480d481b309bc8ae40c1848a136c18284ad1082036426580c0860b02fc12282ef071e17b4288865305cf192c193857285cb20941b78b988567111400f833b017e103c01c427384e6112c22689bc84e726ec2278b64815f02540578445003e099e19d811b1d963744194840f1cb6091c56940af812a09cc05782670e1e07cc2f690bb012e3cf473c8007055a311c19b830503ae077483a84b301ce055c1598a1d168a1fc4242841a856712cc23b80f101d6009404285c10bd615dc20d875d05663962139c0af012a17b413384db18ae4224139833b09f509ce04a86af0ade15dc26d829f18ae) (ReplayFast.packedGroup 6 0x7cc11c816900f604142ce40498aea345c2e7800700921e040c4816506a2026c770404988ee0c1c11c82090da205a404f844d0091041626e813f0135040e03585b1002615d4003865f074a09fc5608103030e0852081c2090b2a005a035c01300d60b541878013094a01aa062c2ff15dd01ae035833a80ff0c9409e8a7280d7004c003806b0b4e186c30c83a50aa618dc31a865f072206142f3818d0a42139c03d8cd680d7007c035807f002615d488781690103087456085190ba210cc30180e280ff004c16880070cbe005c1d28595093a0ce40b290d680d7004c168830700d6131c28e807b07761c9440a407b86ba2b2456784f9158501ae00982d100d614cc290801305a215d411c80070c221334098910f0b520f4403ac363025901ae00980070cbe0e9400b859507860dba00bc4a107c5004e00985e30129004e04a801707c2087403a85db0bc2001c00f806d00e2004c16c82e1042603440df8cff04a6183403f807b00d613341cb87450f8d01ae0e58009099603cc0d780c505ee0652009c01700ea007c038806d012a0f8410e8ac107b20f7c2f08007041212642a4825300d6133409b80130206101439780808207152400382df0c860eac040c5190fc501ae1f08ac1043a094c00f820907be20cc16f81f70be1011665686528043139c34784e301022ff41f9401780ea0254003801705c20b7c035802100ea005c16f82e1012a176c2f0800706721cb46b5828b150e12641d283c30f81008602284cb00ea005c16f80950bb6001c10a913b03960024010849b076208740b481af04a6115c062828d19fe0d242fd8024818b08dc08e807b0229008603a80172276085402284cb05be03140d783e305260acc2c68020818b01d404a8007018a2dfc15983a4818b44ec10a81cd0a260f8c14982b30962008404183f0808b01d400b82df05c20254003804500d716c42d383a505160ce2022c075002e0254003804505be0b842ed85e1099a0ce422c8d6b051605c424c404580ea005c16f80950c26001c0f98215099a12bc02280c5051e0e942bd83c703c204c429082e1060e0b7c1528239000e094c6b1822906920d2c1418103020a2624210862700d504c61ed90bd058904161dd842d03821d243a5871b0e3e0ee47ae8f5f0abe167a081c52121b2041408140c5812a011429085e10bb6001c03a84cd08b2005c89d82e1060e0b7c11c8b41018a0f44264821d0312139c082852102070eec1bb8734818b14840518368808b01d42668215002e44ec16f82e1012a176c2f08045097a2d0432c91650c5e088c11486a306fa065c0c1870102d23ef427680c501bb03744f6844317e1037621f844d13c9031617083070ec627ac1528cb7018a0e6c3278785177605cc53040458bc2176c00384590d4e01141e884c8808b094c0b486a7008614648fd84c90c4e0f1c1e483aa802f01d404a85db0bc2001c0a085b10b4e186c1eb8619074a011407984cb093e03d40768279002e1cec14780bd06720b6200bc1af0c32186c2cc8fa301ba176c2f0800702a20ce41c780bd0d4a0f9400b87c102060d741d98ac9182e2aac1e68abe808b001c04a81410b4e0e9430c861b0b6201d42ed85e1008a1024111873b051e02f416c8fcd0a6501160988007012a05042d383a50c320f5c30d85b11f4601d42f081b1099a0114086854b078a054484985328263001c04a81410b4e0e9430c83d70c3601d42f080ef01d209e4098415185b2013c61683270ab104c607784cd04a604c43138c9d0a32119c2754141828201d407980ed092603d424f8fa302a24364405415184a611dc03a80950bb608e4003817d02a20ce4171838f0f9617d408e807b0e8211aa0a8c40f0d16054403c83610da105f610a821b0c1a0cc41494141812a05f42908fa300ea176c2f0817f0282094c1118fa3099a209c0f382cf0351079e027914b03d105060bf82530a42001c26681b1035e116402285f502820ce43ed840f0d1505060d884cd0226079c167853304d607940a0822683cf013c5f4822682ff094c2908007042a086c26681b1059e11640bf908103531c843f1417f84a6148400385f503b609ac18a872f07461f8a0becfa3099a05f40bf833905dd05fe00380950bc201d407780e9099a05fc8c087b923c2079c39d417f84a601d4266811301de025407487cb071e3e8c2fa807700f620b43f1417d800e025403a80ef01d213342f085db1f4608541cb82530c1a0a4a0b8c3c7074904f62838b2080eb01d409e801f0996173c19d811b02e228dc0d44171827a01d404a811b067605c424d84a302d105c600f84cb009e2b441c1849f0a260e8c22a817c827b02542d8813d15820f6403883df03e601d423b8239000e05c40bf8209066e126418b809b0b3905fe04a807502e204f40bf83df04720cbc12f41a9930a01220bfc5b1043a2b041ec807100da1784003849f092605fc19f868f0ae60e143228625086a0e9424c86ef03b60e7a0b8c0950b6204f456083d907be01d40b882090932118c0d4883704a63ef440741a987be127c4054171835205c409e83df0472097c226831e835302542d8813d043a0f6403883df00da01d42ed8007093e124c3478e791f7a0fbc3f14171827a0f7c03a898502e205a403a813d07be261404a817107b2144c0bec83707063ef46564171893e2b4209ec0950b62)))) (q (q (ReplayFast.packedGroup 6 0x85408b8c9b0fc5008602185b1002633dc0f985cf060e008485a8337042a20f4737883b08ee13b4246849f048a04240868123089a02d48758ba30342102c2848b9c8043132c02185b10026001c19880970926127c07a80ed042a0a4c0888020812f010c19884cb0b620f8c0098cf705d60854149802100b612c404b85c3010604b411a4115822a3bba096c0070505048e3d68d8c823b004c67b80430b62001c82a83e3017218942ba8605042a0a6c7fd86d91096132c05180fd09e9028e12281450145045e7ab85c122320fca08ac6851cc5043e24284791e1504365958cb7166904264e18cb7138d028e5c8878d138901d610e86ce808f136c3364043808e010c03a40478122010e19d8043008e004c2de8575000e0e742f740478086004c00380a3008e040e2ba8cf70cd1028e02180a30e2a197431285a70711028e0218013000e15d41758cf70cce1e4c2e640978aea06f439986668087010c19d40478e2a18942d3824d0669010e00f8043000e011c2d38619049a0ce2023c0430bbe1c5400383e316ea0c14312884b06721e6c145810f015d010e00f804300261f743c5404386760f8c0218047012e0b3c0798533099a1dfc1e086051099025e02183e3012e13341e084bd01460ce46b58a870a5d025e19c8477054a0b7c6b58287150e0424346844d0431011e0218047012e0f8c09d87e281cb38246ae82051b81025e023804306720f8c6b58131099a0f046c087c0808f010c02382cf035e0ce40098007012e03945a38c250f6a1dc2072c27100ad025e265838f07c60bcc3bf8ffb09620fec1f682e680af1b146124047808612b419c80130b9e0bac02381af09960ce41c783e305e61dfc258805709c20b9a023c2df050e040a021c33900260bac072809705be35ac14382890026010c2e78a870f8641d40ab8046812f0ce41c780e901de13f412182b9012d039619c80e505da0a1c2e78103950e0672072c7f705bd02be1c284bd079d024600985ec80eb004c26d8673000e0254035c6c900d31e4c3f140598a761f8a01cca151491008615981f907c500760188475109205b42088e5f0ac6149c0e24017888611345c94013800e016400985750042007400b8039072201a433686a90c1e178c39140698bba01ac3304017803e008402c801d0722004c36186bf0bba178c2ba80071052005c03483750e4e19b431c877704da094a034c01f0026008435f86c30bc600741c88829002e016436485750fb601a433686390fd601d43b4840f02d23b2c2e287a680eb004c01086c90d7e1b0c2f1801d072220a402c8239003e103c048406987221b0c2ee86c90aea0ccc1f58123214218fc07290150e0a01d200bc01d0722008400980070fca005a02cc0210026178c034801d0aea001c02c8103066e206c0eb81ce80b3178c19c881b06d500760038013004202bc00e85dd00b20434178865b0c724622086c5750072086c109826f0cda18dc14e40598026001c01085dd003a1afc36180af020a0bc432d85ab00720c342f183e1042216e40f8805902d5041610d821300da027e1be81f080731774199865d05e2084a00ec021015e004c36186bf0bba178c36486ad0aea191c11c8007003e00742448829020a1da4086872d013e046c72d8ecb1c360b1c01c410d803e1f6c29c8e5b1d963b4c76a8d891c363a7c2b18ce7058e053c27487490e9a147c3a9877d022e06d433a8380820b178c00f8575003a1b2411c8091020a046c72d8ed31d9a1a1c23c84770d223b42082c66506660562048c7db1cb63b4c7668687090e0242057c0210026178c0348575000e02bc0818337071e041480a82531f0a114400687210bea3f540c583d1086d04162508012820717742ba86650666197480a82f100e20852057c0210bc601a400985dd0aea001c19c872d0676027e2ba8665066644d4269901480d716ac0ed8212809307643e484cc8043004c02480210aea01ac0ec81f480d7004c02480210aea09ea024c013004201a42508c808043004c2ba8049004201ac2d8861b0c320c3c69887d100ea0e441c78fcd01030f84027406b8042004c187806b004201242ed80130aea086c038821300da076433387ef099a0e5c08681f10c0a0d52035c021002601ac1874075943a0b5a035c0210092004c0358575143a2e6a035c0210092004c03582d3003e013c2ba84cd1f221842035c0490042004c2ba8b9a8043004c25085db0026001c248849d00d642d431a8075010201c4010880a810316c4024821a80eb004c03590b50c6a18cc2ba8d17093a01242ed801f009e072c00485350626005c3f5866f015e1692035c013094a0124003865f074a169c03581d505ad01ae00380130cbe0e942d38049003e013c2ca83e28093004c02482d5201101260408007002601ac02485750cce18cc8878f850b62133403a821500e20f641ef82630992313c0c881651f7a10cc1b1920880eb01ac0098049061e133425780810aea199c319910f0b6207cc11c820900ea0f4480a84c9004e05a40c481310dc60eec1ad842d1e9616d46cf407580d608240098049061e133404080070aea199c31a8331221e1fbc7c285b105261fac6fd84330cee05a411c807b00e90206009806b009215d488785b10101026e10491bd18b20a4a040c0810a4101260818013216a01ac2d8821d09423efc265804908ee) (q (ReplayFast.packedGroup 6 0x242cc83070396084c09c417198ca104466441298b161dd2054c1bb04fe181405481b8811b029c21b407d8166377a035c06b0119018e0bd817f039100de0258062800b370c0fa84131c12001470380198732125480a800d001e1602002c0191b66104c70481f500fa38343e2803f1abe15e42538453006e159c1e88dff009632646f68df31f0a378c0948005067a1ce46e6407d803236cc01b84131c12159c0fa85cf059a074424184cf07463d143dd874f0e9a07dc39887d71f1a166c5b14019882638240fa80410ed212a480c83991c0e00646f18df3000a3734390862707a24172002c567000900662a28e0d082638240fa85cf01a237cc12486b303f201f4041802500322ff4375876d080607f403983b480fb173c0fa84131c1214fc2a29099059e07e4068807d14b615142a08c77105a05c428c876d18da038a0b8cc7107da05c20fcc62704b6010e0218023035101f603e80a707e507de3a687d7059a18ac358849b1c1107d61fe8f0283d7145c28a898883a30b342b2862b090607443d487a30ea21f7c2eb87ba83c3010425540198032078205bc0070396002438a80b683cf3eb43b741e1801609a2085c0070215075e2ba872683ab16cc11941cf8f6a04fc04389a08207006c0818fd51985073601d8444839315dc61e41c59f660fa20c4c0730025005e00b871520aa07142d88625236e011200bc7150bbe008c00385b1038a007405c865b0c4a18042ec85e320aa062419484ed065e005a0e2c4a1093606d638a85b100e906260038661031106b61ee804e8357127c0d841299b86378c6f981291c0d056e0ad81ab171e2cec1ac8b8283571ab4594836706e62de20d4c1a9137610fc4db41a9888611345ae41a189e213e4590419d886a036421b41978b8213ca0a7c9cb166a053c598411d8de21ba41be811c831f1b2424e8cf71941063641c8cac8313061436785ee830f27ac3b1832b0f8106162df870280cf08140d581190fe6019a0bfc023002505f622f863b097d00ee01183dd007505e669b824e82e709740098173031e0afa0b9c25d002620dc42391030f1d05c613287c682db1db430f416b87a210d20b2c25d02b304f4009415387ba093a087c47b021e0e32019c033005a354a0a8c1f30459053e0a7844b166d053e01189b314562cac1de86fa82831c542b886bf0bb2186435487b6827f29fc225844d1502008c4c9413da0a6007c05d413b892643f209cc38f0fb504de104801e825b447441f81f08247369c0a48d5c823b0bd40f541179b6a354c1028ddc80c7018c7e785a08223044450e41158a620bd434c411189460f8a084cedb081a3b82081c01b051a330a07ac82116b503b6292910481b7062c60e8f7a81ab38c479884831e5d028635b8f9081371de410d409986be200a04bc1790136150a035c569085500162db8004808708fc2fe8b6480431cdc3d7904722aa12ea00ec03b003a010c010820900260f64265806b0aea1e5c7c284b70cba0262035c09500770074021802100e2083c0038ac101b6040c1d4820f01ea184c257820903e60f6404b80ed007615d40e7403b814200ec06a806b0f9e1f4c38d87951f4a0eb477e848b1c41040e0218021041e03d4104801d0c2612bc0f982a507b2025a07ac1531cbe158c778409781da028461187490e961c6c38f80971df23e9475440a181423992076cee91d463e943cc87d301923bc2073c23d1cc9036e265801c814339840508e4c816b39943428ef0815f3bd43428e68814333cc0644017802e0422034c6c90129007600e84cc8063035c0ab401d80420f6400e8069006102662ba80070ce6168a034c575002600d635780e68063025400ec0430042083c01a81f30026001c309821d060a1c5432d9055003a11dc367849f006202d200ec0430042083c0038305043a196c5608833054a004c309847703e6007201ac0130bda004c01a80690205025e2cf80c9083d01a6003849d0026197c175806880d7035483d8300806b11dc057806b00860084107861307b207cc04c80318392028401a80310f2101ae009804300420f640f989cb19fa0c1c8758139073601ac04b89b2806b00d40648300816b01ac09340af808607cc010820f08ee0a94198821d07b201c40368013000e02bc05a849301e61a3c03d8114816b036c0d68682815f010c0f98021041e11dc30982a507b2004c24f801d803a01ae12381570d0a06b430e4047855e3862010c013004202bc2ba806b016a132c02340b5800e004c01080af00d617a435f86c304ea0cdc266838f0cb602d42138068816b004c010806b015e09d4021800707c616ac034409b8c622022035c007008602bc04d865d056601aa057c0210129028e84f872281370084048409793962cd459883bd1455016670e84191cb9008602185b1042a016402185b107c6008438a90550db2059a02cc0430b62026c1f18059012e00842ef800721aa0854302829b00b602ba04dc0430b6208540218021012e154419b40978086008438a85df0b620cc402c82150c4a16c4302809a80b3010c010871520aa16c48ac4021802633dc02185b1023a1b9c37583e30042025c85a8215016a13341e084bd1cde028c07e8058816b010c00986e70dd60f8c04b821519ee42d429084cd098a0f0425e8e6f1936140437680a2812f0f8c00982eb00860cc426683c1097a) (ReplayFast.packedGroup 6 0x5a402390890b063cf42ba800704c20d342c7821321ae0b5419b4047806201043648f3d02d215d409e8007008d012601880410aea1b2409e800702d23cf40ab80478b86011c31c879f05a603440de81d70e5a07842c7801d0605011e02085c3006215d435f86c302ca001c85d80d7046a011c10883090686197407e40478b8615d437b863303fa06f2022cec91cce0ad4714400180020a02020c24b008a01040e8404582ca022a020c031000e1bdc3758045008201447da823f02a501060b78047008a1614018857102ca001c3078607070e198431b86392176469c0b787870242015402040458062001c024860b0c0e1984028804500aa1da4191405581fa1bac37b80310a2a090c3b4824e808b001c018804900a2183c0b2805500b242ec8d3878702420184276804480c300c40038637070e15e4191405983d605ba02ac00700620124028860b0c0e198402a8639070e15e40308e6f00b2086a030c031000e012402a8639070e15e4028860b0c0e198410a805982f200c431c86f7000e4224150800f00361b7202ac031000e0124028860b0c0e198430781652176469c3c381210081014632e8663070d01260b780478dd61bdc28a823f025d010602081c3008b0434020c05910be011c707403182ca0124018804102f21e1a020c13d012a03ac36380490a2a018482a80448063012401880eb0a2e1454020806101861b1c02885df0bb241546568383023e0d1a028c13d00920254061404980820bec03040318082018417d803100820ca2018c0eb009201d409e8055006202842a78051029a08c40ab40518a9e012406880eb02ba057c03a804100c2422414a817b00a2026a050c51718ae422469b824f211203f41284031827a0534018824a80ab029c075804902ba057c28b80750082018409e80a100aa42ec7c8809b0452064411681570299015662b829f21120c6450382f900aa036407187088143029c07580490a2e145403a804100c2153c34d86790c8a028484480fd0465028685681d90141029e075804902ba057c28b851500ea010403080071fce034c0f5846f0a9e42ec7c8823102ae026c093803d014e08a2024c101027a01240208154823f0e5c266410180820b82024c04100c21c5407585170a2a01d408f86c10b62084c10d80530092027a075c6d3014606d4030407581d6463c075806100ea04041a286ca820303ac0b280750e2a17cc0308007002e1c640ed8101099901d603a80eb80c203ac0b6c71520c103ae0758439027a1c8a075c5151a6e2e8412b404180c20104075811f8b6205b2075c04104d1022e09e8272808304f404a804102d21b1c276830700c2001c2f185b101d618941828b75066e022c0ab8031052a469a075c0610b6217642f181a880eb04f404a86d28083010412e8041018601043699115027a05b41324041827a00742bb804102e6018409e8007143a005c07584db032e047a030c1ef00c23e8c0f7807504df04f400e42459f46007203ac24500ea059418e81ef00c23e8c5a44245848a01d408d87aa848b01d419d41ef80ea0cec03a816504961b4c276831d065204320e9c24505da02fa0cfc5390b2607bc395819e80c3074c0b28075027a007c18e817d13662b4c5158061067636220e9c16504de05a441b81570a2e1b0436385c31a6e194c80085770016003435782510c0a074a137c075027a09c40be870e829b26cc2268b34811705f4086407584de022c003801f04ea03cc13c871502da13342ec85df08b2287402780750e2a057c0ae86c1046e18140a64279811609bc09e866a84eb022c170426f8116007c137871507ba0b64027858b074e186410f838884df028c124c3dd0185028e09e8094811709240ac81cd011609240ac82cf01461c545ba86250062180c02140a38116092409e8159059e42ec13980a30061092604580ef01d204f4369825d0eda092404586d3222a030a045c08b04de09c61d3816c84df022c2f185d9007606a638a813d000e18941828b750c062dfc11881570351022e16f8169027a09a404584450e46134413981c102ae0bb469b845c84d304f412e8265849609ca131c2ed0a71088e2b8822304c1097e009818e844f2dcc3c585a70e2a0e2430c82268493001c30f872304e6029c3ab8d370f0d072e6e586ca81030f5c1ee81cb0101012e64a804b19e903b60768715049107f60ed81fc80cb2f24016806482f305e41914009801216ca0a0c0090281096e004857c822b002408a409b8012026a129c00910510936004882c8493002440f414d80120532123c0090ec9090e004841c847f002416541018012040211ec00905b508ee0048590846f00242b6422d80121582114c0090845089e0048554844700242a942218012153210fc0090a950866004853484230024298419580120652107c0090e8507f675f831a83f30d9409f80f5903a03d20fbc5c3027a004c2f741f5865a47620eac01304a9074638a908683872cbc59a850309de04fc2968b3283832a1c0f9801e80071dec3be87590e9a070c0e08537000608820ced05d08b606720e5c60320ba1ef20ddc61515c106e603983d5003905ee00481d481ef0aec15382bd1c21023e04780f7027d05c62b385631e2504e61e88efa807308ec01c8a52801305ec09c8cc702e200240e5838f05220ce209cc13919ba05ee1ee81708273))) (q (q (ReplayFast.packedGroup 6 0x4fc1a3838b13a606c40d5801701ea042202cc01d010601d402c8b4880a703341f080d301fa014a069c013019a0074041849f00722b42066c083200e20ea029c01f007a0074109805307b2001c01280cd0276000c078809115822f4a00ec01d0107128c881401b8036284436a801e8037007c1ef801d003609b436a401b8b8608c41ef801d07c2020c00d86f30dd61bdc00f810513a6034c7ca406d803e035c373809500da036400d8083003a036c02c838281b700f406980f881b3170c01e8251046a06fc08540d795260252069c49f0fc503462ba87f50bdd032e09a860303f611846d584e50de21b9c1f680cb01e20f2c1f281c707a2135a058cb1f016211344d740b18046112c59140a983da0de201cc003007217b2052c3e10359026e2bc8f84811b169c052408b8af218e401840899c3a38bc16082ab1cd902061618689225901ee09e824480ef0464045406180c201ac001813d000e1b1c36086c90b62177c7f685d9002e02f413f91dd130a048407d8089017e0202035c06100461b243608fed005e2d245668a3705f61eac20789a0805f1b1c36086c90d5a088403083dd1fda18642ec838907c2089c314821f1b123b3476c8ed11e3600bc23f806a80c31b24051405d9cce0adc7644055817e1002020c0130391001620b8004802b018424d848f07a20f741d883af002a3ef44a98603031601040c6862080832ff401180070d1e03fc0e28dcb00260baa00ac3d1091e126c03083dd015201841ee862107a2128424784a3093601841ee8015075e008c02e804100aa1c543e0800701720704560821d02a2098c3224041995a01040b4807a80bb32b40038b75204e017403d80419bb60ffc7804015875e008c03b862103ee004c02a87150f822dd41289075002a1a8402081c080ef254c2e9809a80c3126c24784a107a202c4003872307620ebc82e80d100c201dc1d18435011a0d3c14c871281a303441e880b10e4602ec12c40d187a202c439180bb033a1e1c13940bb8026065c6cd843481630f7c05d40a98c42087427184e703163ef436640498342012458d40a78f82254c26840a1962a2c842858b1281370e8c03bd0d900ee036c2724085822a1b0c04a407580060242034c0690121018682e820a80bb062c3f4405980ba00e601180090ffa11340584009807201640048061000601d404d8084813b3c5c3448f12813744e4310907502ad022e2af8fd0810b0c1c0ad8ee71dc61a2419489ca81032d5c4e5407582660184004830700b2000c560862120da084c0ef8cf70d3a01be22d81bd0aee194a030c02302e900e602c8621060e01bc030800900b2000c2ba82eb19ee06f401c8ba1025a084a01cc02300de06dc01c84470ce101be037807501e60c1c169918880eb01bc18380590012084c1c981df000e01d43c9862080eb0164183800900de0b5c143913900ea41d4310407580de0c1c16b828900b2002410d8085072901be0048059000618841878047216901862ff8059000601842f7862080c301642ba862080bb008c009806e80130c1c02c87db00120174560830280bb0c1c004801f009e01bc0bf80030392008c0c885af030d002602c86210046004c1838023001201643bf801f00060c4c0e48953030d00260118061060e1f6c08d80091f220b5c68182d8801301bc2e1826b060e1f6c08d805d03ca0bdc143828b1f9208d4120842f001235ac0af87e280df0164310405d83c60794003805d044a204c037405d8c0a001c13b825503222fa41d240598b620c1c08d805d0fb6016400f83dd009e162c003806f87260e9412e405d8b62046c3ed828500ba1bcc30285ff0c324604118878680bb16c4183828502361f6c00f83dd009e162c02e81ed002a01bc143822f0f0e15bc30d832680df16c4183811b00b20b5a02ec5b1003e0c1c3ed83dd009e162c02e86e90cf63dd431183110b62008c056818680bb16c4011805d00c32e840c3405d8b621f6c1ee811b00ba08648c08fc9049d01762d8801f060e046c02c83dd009e162c00386e70b96088c16e821f0149016618385b1003e0f74027858b0fb6046c2d68059050a01740c08be9049606f40ab405d8b620c1c08d801f07ba013c3ed80f307ae03bc2c580e90572133408987c9026a065202cc0230026195c07780e90b1616c43e581ed0252005460540558b62015201dc03b0101015600b81ca80a31bac37b823b16e501262828b18808f005c67b404186fa07b2018c00704fd000e018800300820cec00f804702ca046c3df8e5b1d9601242b883dd00a218e432d852501da02a40274051a20a1bd42658e1b058e053a024ced7081e3b5431081ba808f0104001833b00621b240b4800302ca12942ba8041000e011c08d84cd189a05443d58f9121760492023c6bf0d860504129404180621994331865d0006059409e8007003e010436486c30d7e05a45fa82d3217613347c887db0f56011c1c3839d04cd011e0b480ef1cf23cf4108823d033e130c2e185c100b901060b2824b027a0a5c1394003800e00c402086c90aea05a479e8051008e42242c1804902ca050c02a82a505aa03bc001806f05fa17040ee809c800707cc35683470f623ae47658e5b00060dfa02ac6330aea12943364051806201043648f3d027a014431b865b099a13240ec83d10039014601880410d7e1b0c108823b0d92) (ReplayFast.packedGroup 6 0x3c82f8715002e00545a4815905d633dc011800d008616c4560801302ea41b40378156802f003c82f8715004600344f585b102b2004c068852102620dc2007c00d0046004c00f8021081e1f02006c1590012008c30189530876067401d86250316060c10e871500820f8c00d835302c207e4291400982b2004c006800f07a2005c0128521008600245a44025801a33dc009800f002e0f641e8804f100a1b64011810f01b9005e1ec83d122ae013a007c3d902b2003467b83c307a20f5c00980170626003c0568240802f004c060400f80260f4402783d702b2008c189866f213e103c613832900a1003600380130bbe1c542ec83d1001a180c1ec804f00b6351c82a820e801b0f44009800d07b2013a006c3d10bb21c542ef80070026016c6a38ffb0db208f4302877f237a01840b3400b803e0f8a000c3df027a001c00e83dd02b215dc00987150bb24054008818f00160034007802900021afc04587c1017a05b400b401d8e460f4405d4001802200741ee8159002643ec17d83d1081e063c000812a803b004c00e876905590076009808901ee386c16382b11cd5006677d804d1d55004600983d11f460f7c0128037093640041ee800d004e0074008803f001a00641ff8048803b004c00e801907fe365c6b982031b4901260a48da2806f00941ef8fa307a2004c1ee8d63005200dc20a803f9ac235446aa8d5f0102356a01bc01307be00541ee80290aee4054012801100a500a604c8415003900961ee803707be3e8c1e88013007e012401484151d263a543d980248053004c1e88fa307be00dc1ee803f005201266b1801d1b8636f46d68dc50d2a01da014c037002a00fc2bb9015001a0f747d183ff00323a3c1038011005100660ac813d0026006402085730c1214b405f8766807f004c6db841507fe39d4739806b00c500de1ee8013041a0f7c1ee8159007e00dc0418ade806f00dc00a83dd0aee405400680e702b215dc0fb86af16ea094201fc013043500de00a8599040a00447d183d1002604f40ac80370c2602ec09e8be6806f158c102802d006a00dc70d8f311e5e03546f380c70286023a01bc2050b3200b415183bf0e961c7c214806d0d1202cc0338e2a806b032480187cf0886295a008c3df07a2004c09e81590022072410d80a68023028c247813d0aee394c008800f00160f7c00987150bb200d430086050c06086c054403584b6091c34f823c80533a4474684251c2500966e0802907a23a2c2af8689016600da00ec01d0ee5005e04f8025007e085a009c1590026000c00b80731ed5005e13785770026000c0ac800702ae17bc02183d10091004e0ac826f002600d400b83df0349005e00b807b0026008c01a85b1041201c4198883d23ea025c0d7864100ae055c09f89b3130601a44e0407184de005400b82eb04de15dc7b581c9202a002c0f8843900e9005e13780130aee00d400b8715202a41540068071034a417c508807582ae010a009c26f027a004c0cb8577000e00d439185ed0ce6366c0c280bb015610e41e981b9010a0852039c57704dd015e2e1817a806b04f400981cd00e6015c01a826f027a1f043018003008205aa039c26f006a04f400181c100f201041a04057806a04f403a4035827a09bc0398577002600d403f801f00ad01fe3018601008602a43fd815680af04f4009826f0aee00d403f862503821c540e780571ba501fe09e826f00e6004c2bb80070efe04740888015202a002c0f681e90a8e152433982eb03ae35ac11b80b702fa1a7c172876701ca0142039c073027a09bc5ba8041087201e609e826f002615dc0218f6b02ad01ce09e801304de065c27f406986f6037a02cc02301ba180c7bf803b0c4901464d1844d15dd012629f854f0b820d3a017c13d00d100861ee883b027a0f7400382490ade09bc12f801300a201a42d885a70c360614108802119ee087c33d802f05b20c2a010c0070fba023200ec7ed040608046af40018002000c050809109da000403f80870a0a01242688b031356069c09a80070f82104c0658b17003a169c2d681c4803b288c5818707026a01640108073075e060c00e81c480b31a343558092804302c45818a2300f2016401087848127361c8c084c706721f9a048c4ed000201fc043850500922c0c38380c501221b6c3498d871b56114c58b8b0313562d445118785020e4082048c0870a0a03145778b0300fe26ac0d3841309be19341154087864201fe024800109da04d40704073826a02c402c87850f061ebc3f080cd21b21a5c35c84df15de03cc0b1400180fe13b404880950a1a1ffc58980731356066c5818a23010e391c520814706da37dc2638aef01622b9c13e82870126000457a408780e626ac0438dd280e7288c0cc807300f202c45818a2300461a7c0f387850f5e03340a584e6819b114c23084b9162d025653780918a0e0244011844d132102462258a708107113422589a100462b82036c5891bfd002611c8008803b14f400e40518c32014201dc5b1007501660d181f480a700fc091401d8a920d5a00dc01d094a006a00ec18900b2014c01e801d000603e40678102803b024400dc0590312007400d808300d902460c480d080b3033402c8053003a020c01e8091094a0252048cd6f01221b2441d40cd80b2014c00e8007010600f400f81d51692055c2d8821d1582)) (q (ReplayFast.packedGroup 4 0x3bec025844103fd000e06180151cce0f743b081711e2638a46c9802b00060efc3a4874f0e961c6c394871f055204e2001ce67001a38a4166804500063c5a006ce29002a364c76b81191cce0b040108f13001a3bec1e880c2802b0f7c061401387be3bca008c3e11e25003e1648ee4801b08140324001800200bc003883a8017136462484970a9e13047cb83f5049a06aa004c6150009001e000813d0039000e250809a800300042ba80068003003c0ac8013000200e476680030bde17041fc400782b2001c000803908ee003c0048023002616b41f1815100360152003c00f0002056400480230026004400385ad07c6002c00d81f300721c2c02a400782b2000400182eb19ee004c00381851ed600c400685b1014a0864408879c801b05640068011001e0004004802300260f8c06e801b00721c2a008c1590002000c068400f82b200040018cf7000e15dc00a801107ba05dc05c4001801e005c2ff800d02b200942bb80010bdd00960118009001e18641f1801b0dd6005c02c81590bfe133401280270d7620ea013c1450dae2ada012c0230012003c30c83e300361bac00b8059000e0c14402867c802f056430286190de61bac00680090046004c23b801507c6002c4f5801b03e6011c0188575042604140e980b5015e1a2402a400f8026) (ReplayFast.packedGroup 3 0x80c3000a001c0014005882e0f74002855d07a20f7c6da81171bae354c0198009006900161ee80048007000c0068d931cce007c0f9800b08ee128c77986851cce000c00584a5001e3c5a005c00b1e2e00346c990fb0185002e0068d930022399c2b58647001a364c00183d91df60e8400f81f3036600f42cc857f0026027476b8137080a3b2402e862d07be3bcc0c986850e361d1c23f848500323c24787800b07ce3c12009c00d1b26007c0f983d91df6399c0098f0907be3bcc87f847f0a51004e0068d930006007c0f983d91df6399c01e813b054a322c009400d8186399c016802100be1d8478983d100fa))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25452 : (runProg 6 (evenMask 217) (s25452,get4 s25452 0) p25452).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h70 h76 h82 h88 h94 h96 h100 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25452 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3881,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z984,Z4902,Z984,Z984⟩,⟨(R u38 Z1929 38),(R Z5843 u112 112),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u127 Z2837 127),(R Z7008 u70 70),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4164,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1257,Z5085,Z1257,Z1257⟩,⟨Z2145,(R (R Z6114 u24 24) u88 88),Z2145,Z2145⟩,⟨(R u127 Z3063 127),(R (R Z7245 u82 82) u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z512,(R Z4464 u124 124),Z512,Z512⟩,⟨Z1390,(R Z5260 u96 96),Z1390,Z1390⟩,⟨Z2360,(R Z6495 u94 94),Z2360,Z2360⟩,⟨Z3264,(R (R Z7542 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z743 79),(R Z4734 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1526,(R Z5530 u124 124),Z1526,Z1526⟩,⟨(R u49 Z2598 49),Z6775,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1048,(R Z4929 u76 76),Z1048,Z1048⟩,⟨Z1977,Z5895,Z1977,Z1977⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7086 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4248 u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1286,Z5135,Z1286,Z1286⟩,⟨(R u108 Z2176 108),(R Z6202 u82 82),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3154 127),(R (R (R Z7309 u24 24) u88 88) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z590 u44 44),Z4512,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1407,(R Z5309 u112 112),Z1407,Z1407⟩,⟨(R (R Z2400 u102 102) u112 112),Z6571,(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3324,(R Z7635 u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z763 15),Z4768,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5582 u112 112) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6836 u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4056 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1084,(R Z4983 u76 76),Z1084,Z1084⟩,⟨(R u40 (R u38 Z2033 38) 40),Z5990,(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u113 Z2956 113),Z7133,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u88 88) u104 104),Z4310,(R (R (R Z405 u70 70) u88 88) u104 104),(R (R (R Z405 u70 70) u88 88) u104 104)⟩,⟨Z1302,Z5180,Z1302,Z1302⟩,⟨(R u108 Z2219 108),Z6342,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3211,(R (R Z7489 u24 24) u88 88),Z3211,Z3211⟩⟩,⟨⟨Z669,Z4638,Z669,Z669⟩,⟨Z1464,(R Z5350 u124 124),Z1464,Z1464⟩,⟨(R u113 Z2527 113),Z6670,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3460,(R Z7701 u94 94),Z3460,Z3460⟩⟩,⟨⟨Z885,Z4798,Z885,Z885⟩,⟨(R u100 Z1796 100),(R (R Z5659 u96 96) u112 112),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2732 113),(R (R Z6913 u70 70) u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3760⟩⟩,⟨⟨⟨Z158,(R (R Z4106 u76 76) u112 112),Z158,Z158⟩,⟨Z1141,(R (R Z5053 u76 76) u112 112),Z1141,Z1141⟩,⟨Z2110,(R Z6042 u70 70),Z2110,Z2110⟩,⟨Z3008,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3008,Z3008⟩⟩,⟨⟨Z472,(R Z4408 u112 112),Z472,Z472⟩,⟨(R (R Z1340 u82 82) u94 94),Z5205,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2339,(R (R Z6394 u24 24) u88 88),Z2339,Z2339⟩,⟨(R u63 Z3243 63),(R (R (R Z7518 u24 24) u88 88) u94 94),(R u63 Z3243 63),(R u63 Z3243 63)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4688 u124 124),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1506,Z5396,Z1506,Z1506⟩,⟨(R u49 Z2544 49),(R Z6730 u70 70),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3528,Z7804,Z3528,Z3528⟩⟩,⟨⟨Z953,(R (R Z4857 u96 96) u124 124),Z953,Z953⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5731 u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2792,(R (R (R Z6958 u24 24) u70 70) u88 88),Z2792,Z2792⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3902,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1004,(R Z4909 u76 76),Z1004,Z1004⟩,⟨(R u38 Z1933 38),(R Z5853 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u127 Z2847 127),(R Z7031 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4176 u112 112),(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1264,Z5103,Z1264,Z1264⟩,⟨Z2155,Z6135,Z2155,Z2155⟩,⟨Z3086,(R Z7256 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u15 Z531 15),Z4482,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1395,(R Z5267 u96 96),Z1395,Z1395⟩,⟨Z2364,(R Z6523 u94 94),Z2364,Z2364⟩,⟨(R u63 Z3269 63),(R (R Z7555 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4740 u76 76) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5538 u96 96) u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2623 113),(R (R Z6794 u24 24) u88 88),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4020,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1057,(R Z4936 u76 76),Z1057,Z1057⟩,⟨Z1989,Z5919,Z1989,Z1989⟩,⟨Z2912,(R (R Z7093 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z343 79),Z4262,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1290,(R Z5141 u96 96),Z1290,Z1290⟩,⟨Z2180,(R Z6222 u82 82),Z2180,Z2180⟩,⟨(R u127 Z3165 127),(R (R Z7317 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4534 u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1411,Z5328,Z1411,Z1411⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6587,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3357,Z7644,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z767 15),Z4776,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5600 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2680,Z6878,Z2680,Z2680⟩,Z3706⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4068 u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1094,(R (R Z5004 u76 76) u96 96),Z1094,Z1094⟩,⟨(R u40 Z2040 40),Z5998,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2966,Z7162,Z2966,Z2966⟩⟩,⟨⟨(R u1 Z420 1),Z4352,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1306,Z5186,Z1306,Z1306⟩,⟨Z2241,(R (R Z6362 u24 24) u88 88),Z2241,Z2241⟩,⟨Z3220,(R (R Z7499 u24 24) u88 88),Z3220,Z3220⟩⟩,⟨⟨Z682,Z4652,Z682,Z682⟩,⟨Z1490,Z5360,Z1490,Z1490⟩,⟨(R u113 Z2531 113),Z6703,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z7719 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z889,Z4823,Z889,Z889⟩,⟨(R u100 Z1800 100),(R Z5683 u112 112),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2743 113),(R (R (R Z6932 u24 24) u70 70) u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3765⟩⟩,⟨⟨⟨(R Z167 u36 36),(R Z4120 u76 76),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1153 u24 24),Z5061,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2122,(R (R Z6059 u70 70) u94 94),Z2122,Z2122⟩,⟨(R Z3013 u124 124),(R (R (R Z7214 u24 24) u82 82) u88 88),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z491,Z4422,Z491,Z491⟩,⟨Z1364,Z5222,Z1364,Z1364⟩,⟨Z2345,Z6410,Z2345,Z2345⟩,⟨(R u127 Z3249 127),(R (R Z7522 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),(R Z4704 u124 124),(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨Z1510,(R Z5414 u112 112),Z1510,Z1510⟩,⟨(R u49 Z2549 49),Z6744,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3557⟩,⟨⟨Z964,Z4880,Z964,Z964⟩,⟨(R u38 Z1879 38),(R (R Z5747 u96 96) u112 112),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2801,(R Z6974 u70 70),Z2801,Z2801⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3974 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4916 u76 76),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z5863 u112 112),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨Z2855,(R Z7040 u82 82),Z2855,Z2855⟩⟩,⟨⟨Z300,Z4186,Z300,Z300⟩,⟨Z1271,Z5112,Z1271,Z1271⟩,⟨(R u108 Z2165 108),Z6155,(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R Z3097 u44 44),(R Z7271 u82 82),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z556 79),Z4490,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1399,(R Z5290 u124 124),Z1399,Z1399⟩,⟨Z2380,Z6539,Z2380,Z2380⟩,⟨(R u63 Z3273 63),(R (R Z7563 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4751,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5559,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4034 u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1071,(R (R Z4948 u76 76) u112 112),Z1071,Z1071⟩,⟨Z2019,Z5959,Z2019,Z2019⟩,⟨(R u49 Z2932 49),Z7109,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z4284,Z353,Z353⟩,⟨Z1294,(R Z5147 u96 96),Z1294,Z1294⟩,⟨Z2203,(R Z6230 u82 82),Z2203,Z2203⟩,⟨Z3194,Z7340,Z3194,Z3194⟩⟩,⟨⟨(R u79 Z646 79),(R Z4544 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1422,Z5334,Z1422,Z1422⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6598,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3418,Z7659,Z3418,Z3418⟩⟩,⟨⟨Z811,Z4783,Z811,Z811⟩,⟨(R u100 Z1753 100),(R Z5630 u124 124),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u100 Z2692 100),(R (R Z6890 u70 70) u94 94),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4076 u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1100 u24 24),(R (R Z5032 u76 76) u112 112),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u40 Z2050 40),Z6019,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2978,(R (R Z7177 u82 82) u94 94),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z440 65),Z4366,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1318,(R Z5190 u124 124),Z1318,Z1318⟩,⟨Z2300,(R (R Z6370 u24 24) u88 88),Z2300,Z2300⟩,⟨(R Z3227 u94 94),(R (R Z7506 u24 24) u88 88),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z691,Z4662,Z691,Z691⟩,⟨(R Z1496 u94 94),(R Z5366 u96 96),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z6714 u70 70) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3496,Z7746,Z3496,Z3496⟩⟩,⟨⟨Z935,(R Z4834 u112 112),Z935,Z935⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5694 u112 112),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2762,(R (R (R Z6947 u24 24) u70 70) u88 88),Z2762,Z2762⟩,Z3794⟩⟩,⟨⟨⟨(R u100 Z183 100),Z4132,(R u100 Z183 100),(R u100 Z183 100)⟩,⟨Z1174,Z5070,Z1174,Z1174⟩,⟨Z2133,(R Z6070 u70 70),Z2133,Z2133⟩,⟨Z3018,(R (R Z7227 u82 82) u94 94),Z3018,Z3018⟩⟩,⟨⟨Z503,Z4440,Z503,Z503⟩,⟨Z1371,Z5232,Z1371,Z1371⟩,⟨(R u38 Z2350 38),Z6426,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3253 127),(R (R Z7528 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4712 u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1514,(R Z5490 u112 112),Z1514,Z1514⟩,⟨(R u113 Z2569 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3575⟩,⟨⟨Z969,(R Z4890 u112 112),Z969,Z969⟩,⟨(R Z1919 u102 102),(R Z5819 u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R Z2805 u102 102),(R (R Z6988 u70 70) u94 94),(R Z2805 u102 102),(R Z2805 u102 102)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3986,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1021 u88 88),(R Z4921 u76 76),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R u38 Z1941 38),(R (R Z5869 u112 112) u124 124),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2886,(R (R Z7082 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨(R u15 Z317 15),(R Z4210 u96 96),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1280,(R Z5125 u124 124),Z1280,Z1280⟩,⟨Z2170,(R Z6186 u82 82),Z2170,Z2170⟩,⟨(R u63 Z3140 63),(R (R Z7293 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z579,(R Z4500 u112 112),Z579,Z579⟩,⟨Z1403,(R Z5303 u112 112),Z1403,Z1403⟩,⟨(R (R Z2395 u102 102) u112 112),Z6559,(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨Z3317,(R Z7567 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z759 15),(R Z4757 u96 96),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1630 u24 24),(R Z5568 u112 112),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2647,Z6825,Z2647,Z2647⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4042 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,(R (R Z4968 u76 76) u96 96),Z1076,Z1076⟩,⟨(R Z2027 u104 104),(R (R Z5975 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),(R Z7122 u94 94),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R Z4298 u112 112),(R (R Z401 u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1298,Z5173,Z1298,Z1298⟩,⟨(R Z2212 u44 44),Z6310,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3199,(R (R Z7399 u24 24) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z657 79),Z4628,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),(R Z5338 u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2511 49),Z6623,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3437,(R Z7693 u94 94),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4792,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1786 u36 36),(R (R Z5648 u112 112) u124 124),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2718 49),(R (R (R Z6906 u70 70) u82 82) u94 94),(R u49 Z2718 49),(R u49 Z2718 49)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4096 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R Z5047 u76 76) u112 112),(R (R (R Z1126 u70 70) u88 88) u94 94),(R (R (R Z1126 u70 70) u88 88) u94 94)⟩,⟨Z2104,(R Z6030 u70 70),Z2104,Z2104⟩,⟨Z2990,(R (R (R Z7202 u24 24) u82 82) u88 88),Z2990,Z2990⟩⟩,⟨⟨(R u65 Z452 65),Z4392,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5197 u96 96),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2326,(R (R Z6387 u24 24) u88 88),Z2326,Z2326⟩,⟨(R u63 Z3235 63),(R (R Z7511 u24 24) u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z696,Z4676,Z696,Z696⟩,⟨Z1502,(R (R Z5371 u96 96) u124 124),Z1502,Z1502⟩,⟨(R u113 Z2540 113),(R Z6721 u70 70),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3517,Z7765,Z3517,Z3517⟩⟩,⟨⟨Z949,(R Z4851 u96 96),Z949,Z949⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5704 u112 112),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2781,(R (R (R Z6951 u24 24) u70 70) u88 88),Z2781,Z2781⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4142,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1180 u88 88),Z5080,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2141,(R Z6091 u70 70),Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R Z7237 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4452,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1382,(R Z5247 u96 96),Z1382,Z1382⟩,⟨(R u38 Z2356 38),Z6446,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u127 Z3259 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4720 u112 112),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1518,(R Z5521 u96 96),Z1518,Z1518⟩,⟨(R u113 Z2575 113),(R Z6762 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3595⟩,⟨⟨Z974,(R Z4898 u112 112),Z974,Z974⟩,⟨(R u40 (R u38 Z1925 38) 40),(R (R Z5833 u112 112) u124 124),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u63 Z2815 63),(R Z6997 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3882,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z985,(R Z4903 u124 124),Z985,Z985⟩,⟨(R u38 Z1930 38),(R Z5847 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2840 127),(R Z7012 u70 70),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z239 65),Z4168,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1259,(R Z5086 u124 124),Z1259,Z1259⟩,⟨Z2146,(R (R Z6116 u24 24) u88 88),Z2146,Z2146⟩,⟨(R Z3068 u124 124),(R (R Z7247 u82 82) u94 94),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u15 Z513 15),Z4466,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1392,(R (R Z5264 u96 96) u112 112),Z1392,Z1392⟩,⟨Z2361,(R Z6498 u94 94),Z2361,Z2361⟩,⟨(R u63 Z3265 63),(R (R Z7543 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4735 u76 76),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1553,Z5531,Z1553,Z1553⟩,⟨(R u49 Z2610 49),Z6776,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4006 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1051,(R (R Z4933 u76 76) u112 112),Z1051,Z1051⟩,⟨(R u40 Z1978 40),Z5903,(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R Z7089 u24 24) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z335 79),Z4250,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1287,(R Z5136 u124 124),Z1287,Z1287⟩,⟨(R u108 Z2177 108),(R Z6203 u82 82),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3162 127),(R (R Z7310 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4522 u96 96),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1408,(R Z5310 u124 124),Z1408,Z1408⟩,⟨Z2401,Z6578,Z2401,Z2401⟩,⟨Z3325,(R Z7637 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z764 15),Z4770,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5583 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2672 u36 36),Z6857,(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3697⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),(R Z4058 u76 76),(R (R Z87 u70 70) u82 82),(R (R Z87 u70 70) u82 82)⟩,⟨Z1085,(R (R Z4987 u76 76) u112 112),Z1085,Z1085⟩,⟨(R u40 (R u38 Z2034 38) 40),Z5991,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u113 Z2958 113),Z7136,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z411 1),Z4322,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1303,(R Z5183 u112 112),Z1303,Z1303⟩,⟨(R u108 Z2223 108),Z6346,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3214,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3214,Z3214⟩⟩,⟨⟨Z671,Z4640,Z671,Z671⟩,⟨Z1465,(R Z5352 u96 96),Z1465,Z1465⟩,⟨(R u113 Z2528 113),Z6691,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3463,(R Z7708 u94 94),Z3463,Z3463⟩⟩,⟨⟨Z886,(R Z4815 u96 96),Z886,Z886⟩,⟨(R u100 Z1797 100),(R Z5660 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2733 113),(R (R Z6914 u70 70) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3762⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4108 u76 76) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1142,(R (R Z5054 u76 76) u124 124),Z1142,Z1142⟩,⟨Z2115,(R Z6043 u70 70),Z2115,Z2115⟩,⟨Z3009,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3009,Z3009⟩⟩,⟨⟨Z475,Z4410,Z475,Z475⟩,⟨Z1341,(R Z5206 u124 124),Z1341,Z1341⟩,⟨Z2342,(R (R Z6395 u24 24) u88 88),Z2342,Z2342⟩,⟨(R u63 Z3244 63),(R (R (R Z7519 u24 24) u88 88) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z719 u70 70),Z4692,(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1507,(R Z5408 u112 112),Z1507,Z1507⟩,⟨(R u49 Z2545 49),(R Z6731 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3531,Z7813,Z3531,Z3531⟩⟩,⟨⟨Z960,(R Z4858 u96 96),Z960,Z960⟩,⟨(R (R u100 Z1867 100) u104 104),(R Z5737 u96 96),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2794,(R Z6968 u70 70),Z2794,Z2794⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3922,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R (R Z4910 u76 76) u96 96),Z1005,Z1005⟩,⟨(R u38 Z1934 38),(R Z5857 u112 112),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2849 127),(R Z7032 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z264,Z4178,Z264,Z264⟩,⟨Z1265,(R Z5104 u96 96),Z1265,Z1265⟩,⟨Z2156,Z6138,Z2156,Z2156⟩,⟨(R Z3094 u44 44),(R Z7261 u82 82),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z550 79),Z4484,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1396,Z5285,Z1396,Z1396⟩,⟨(R u38 Z2365 38),Z6534,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u63 Z3270 63),(R (R Z7556 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4747 u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5539 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2624 113),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4024,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1058,(R Z4938 u76 76),Z1058,Z1058⟩,⟨Z1990,Z5947,Z1990,Z1990⟩,⟨(R u49 Z2920 49),(R (R Z7094 u24 24) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4266,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1291,(R (R Z5144 u96 96) u112 112),Z1291,Z1291⟩,⟨Z2182,(R Z6223 u82 82),Z2182,Z2182⟩,⟨(R u127 Z3166 127),(R (R Z7318 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4538 u96 96) u112 112),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1412,(R Z5329 u96 96),Z1412,Z1412⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6591,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3359,Z7648,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z768 15),(R Z4780 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5604 u96 96) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2683 100),Z6881,(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4070 u76 76),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R (R (R Z5008 u76 76) u96 96) u112 112),Z1095,Z1095⟩,⟨(R u40 (R u38 Z2044 38) 40),Z6007,(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨Z2968,Z7169,Z2968,Z2968⟩⟩,⟨⟨(R u1 Z426 1),(R Z4354 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1307,(R Z5187 u112 112),Z1307,Z1307⟩,⟨(R u108 (R u100 Z2270 100) 108),(R (R Z6363 u24 24) u88 88),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3224,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3224,Z3224⟩⟩,⟨⟨Z688,Z4656,Z688,Z688⟩,⟨Z1491,(R Z5361 u124 124),Z1491,Z1491⟩,⟨(R u113 Z2532 113),Z6706,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,(R Z7727 u94 94),Z3489,Z3489⟩⟩,⟨⟨Z917,(R Z4824 u124 124),Z917,Z917⟩,⟨Z1808,(R Z5685 u124 124),Z1808,Z1808⟩,⟨(R u113 Z2744 113),(R (R Z6935 u70 70) u94 94),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3771⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4122,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1167,(R Z5062 u96 96),Z1167,Z1167⟩,⟨Z2125,(R Z6063 u70 70),Z2125,Z2125⟩,⟨(R Z3014 u124 124),(R Z7215 u82 82),(R Z3014 u124 124),(R Z3014 u124 124)⟩⟩,⟨⟨Z492,Z4424,Z492,Z492⟩,⟨Z1366,Z5223,Z1366,Z1366⟩,⟨Z2347,Z6411,Z2347,Z2347⟩,⟨(R u127 Z3250 127),(R (R Z7523 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4706,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨Z1511,(R Z5415 u124 124),Z1511,Z1511⟩,⟨(R u49 Z2550 49),(R Z6748 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3559⟩,⟨⟨Z965,(R Z4881 u124 124),Z965,Z965⟩,⟨Z1911,(R (R (R Z5748 u96 96) u112 112) u124 124),Z1911,Z1911⟩,⟨(R Z2802 u102 102),(R Z6978 u70 70),(R Z2802 u102 102),(R Z2802 u102 102)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3976 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R Z4917 u76 76) u112 112),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R (R Z5864 u112 112) u124 124),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨Z2859,(R Z7045 u82 82),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z308 15),Z4188,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1273,(R Z5113 u124 124),Z1273,Z1273⟩,⟨(R u108 Z2166 108),Z6159,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3124,(R Z7287 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z557 79),Z4492,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1400,(R Z5294 u112 112),Z1400,Z1400⟩,⟨Z2381,Z6547,Z2381,Z2381⟩,⟨(R u63 Z3274 63),(R (R Z7564 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4752,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1627 u24 24),(R Z5562 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2635 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4036 u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1072,(R (R Z4950 u76 76) u124 124),Z1072,Z1072⟩,⟨Z2022,(R Z5962 u82 82),Z2022,Z2022⟩,⟨(R u113 Z2940 113),Z7116,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u40 Z366 40),Z4288,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1295,(R Z5168 u112 112),Z1295,Z1295⟩,⟨Z2204,(R (R Z6238 u24 24) u88 88),Z2204,Z2204⟩,⟨Z3195,(R Z7343 u94 94),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4548 u96 96) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1441 u76 76) u96 96),Z5335,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R Z2477 u44 44),Z6618,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3420,Z7663,Z3420,Z3420⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4785,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u100 Z1754 100),(R Z5634 u112 112),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2695 u124 124),(R Z6898 u70 70),(R Z2695 u124 124),(R Z2695 u124 124)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4078 u76 76) u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R Z5034 u76 76) u124 124),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1123 u70 70) u82 82) u88 88) u94 94)⟩,⟨Z2083,Z6022,Z2083,Z2083⟩,⟨Z2979,(R Z7184 u82 82),Z2979,Z2979⟩⟩,⟨⟨(R u65 Z441 65),Z4368,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1324,Z5194,Z1324,Z1324⟩,⟨Z2302,(R (R Z6371 u24 24) u88 88),Z2302,Z2302⟩,⟨(R Z3228 u94 94),(R (R Z7508 u24 24) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z693,Z4664,Z693,Z693⟩,⟨(R Z1497 u94 94),(R Z5367 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2536 113),(R (R (R Z6717 u24 24) u70 70) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3498,Z7755,Z3498,Z3498⟩⟩,⟨⟨Z940,(R Z4836 u124 124),Z940,Z940⟩,⟨(R u100 Z1847 100),(R Z5698 u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u38 Z2767 38),(R (R (R (R Z6948 u24 24) u70 70) u88 88) u94 94),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3799⟩⟩,⟨⟨⟨(R u100 Z186 100),Z4136,(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R Z1176 u88 88),Z5072,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,(R Z6079 u70 70),Z2134,Z2134⟩,⟨(R u63 Z3024 63),(R Z7230 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z504,Z4444,Z504,Z504⟩,⟨Z1375,(R Z5236 u96 96),Z1375,Z1375⟩,⟨Z2351,Z6434,Z2351,Z2351⟩,⟨(R u127 Z3254 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4714 u112 112) u124 124),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1515,(R (R Z5504 u112 112) u124 124),Z1515,Z1515⟩,⟨(R u113 Z2570 113),(R Z6756 u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3578⟩,⟨⟨Z970,Z4891,Z970,Z970⟩,⟨(R Z1920 u102 102),(R Z5824 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,(R (R Z6989 u70 70) u94 94),Z2806,Z2806⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3994,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4923 u76 76),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u38 Z1942 38),(R Z5870 u112 112),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2896,(R (R Z7083 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R u15 Z320 15),(R Z4212 u96 96),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1282,(R Z5127 u96 96),Z1282,Z1282⟩,⟨(R u108 Z2173 108),(R (R Z6190 u82 82) u94 94),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3151 127),(R Z7296 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4502,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1404,Z5306,Z1404,Z1404⟩,⟨(R (R Z2396 u102 102) u112 112),Z6563,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3318,Z7577,Z3318,Z3318⟩⟩,⟨⟨(R u15 Z760 15),Z4761,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1631 u24 24),(R Z5573 u112 112),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2656,Z6826,Z2656,Z2656⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4044 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1081,(R (R Z4975 u76 76) u112 112),Z1081,Z1081⟩,⟨(R Z2028 u104 104),Z5978,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),(R Z7124 u94 94),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R (R (R Z402 u70 70) u88 88) u104 104),(R Z4300 u112 112),(R (R (R Z402 u70 70) u88 88) u104 104),(R (R (R Z402 u70 70) u88 88) u104 104)⟩,⟨Z1299,(R Z5174 u112 112),Z1299,Z1299⟩,⟨(R Z2214 u44 44),Z6311,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3200,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z658 79),Z4632,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z5339,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2524 49),Z6658,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3452,(R Z7694 u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4795 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1787 u36 36),(R Z5649 u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u49 Z2719 49),(R (R Z6907 u70 70) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4098 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R (R Z1127 u70 70) u82 82) u94 94),(R Z5050 u76 76),(R (R (R Z1127 u70 70) u82 82) u94 94),(R (R (R Z1127 u70 70) u82 82) u94 94)⟩,⟨Z2107,(R Z6031 u70 70),Z2107,Z2107⟩,⟨Z2997,(R (R (R Z7203 u24 24) u82 82) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z455,Z4396,Z455,Z455⟩,⟨(R Z1337 u94 94),Z5200,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2329,(R (R Z6388 u24 24) u88 88),Z2329,Z2329⟩,⟨(R u63 Z3237 63),(R (R (R Z7512 u24 24) u88 88) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z697,(R Z4678 u112 112),Z697,Z697⟩,⟨Z1503,(R Z5372 u96 96),Z1503,Z1503⟩,⟨Z2541,(R Z6722 u70 70),Z2541,Z2541⟩,⟨Z3521,Z7767,Z3521,Z3521⟩⟩,⟨⟨Z950,(R Z4852 u96 96),Z950,Z950⟩,⟨(R u100 Z1854 100),(R (R Z5728 u96 96) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2783,(R (R (R Z6955 u24 24) u70 70) u88 88),Z2783,Z2783⟩,Z3830⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4144,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1181,Z5081,Z1181,Z1181⟩,⟨Z2142,(R Z6095 u70 70),Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4454 u112 112),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1383,Z5250,Z1383,Z1383⟩,⟨(R u38 Z2357 38),(R Z6450 u94 94),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3260 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4722 u124 124),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1519,Z5525,Z1519,Z1519⟩,⟨Z2594,(R (R Z6765 u24 24) u88 88),Z2594,Z2594⟩,Z3598⟩,⟨⟨Z978,(R (R Z4899 u112 112) u124 124),Z978,Z978⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z5834 u112 112),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u63 Z2821 63),(R Z6998 u70 70),(R u63 Z2821 63),(R u63 Z2821 63)⟩,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3885,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z986,(R Z4905 u76 76),Z986,Z986⟩,⟨(R u38 Z1931 38),(R (R Z5848 u112 112) u124 124),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2841 127),(R Z7014 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z244 u70 70),Z4172,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1260,Z5087,Z1260,Z1260⟩,⟨Z2153,(R Z6125 u94 94),Z2153,Z2153⟩,⟨Z3073,(R Z7249 u82 82),Z3073,Z3073⟩⟩,⟨⟨(R u15 Z518 15),Z4468,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1393,(R Z5265 u96 96),Z1393,Z1393⟩,⟨(R u38 Z2362 38),(R Z6499 u94 94),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u63 Z3267 63),(R (R Z7544 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4737 u76 76),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5534 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2621 113),Z6785,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4008 u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1052,(R Z4934 u76 76),Z1052,Z1052⟩,⟨(R u40 Z1983 40),(R Z5911 u94 94),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7091 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z340 79),Z4254,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1288,Z5137,Z1288,Z1288⟩,⟨(R u108 Z2178 108),(R Z6211 u82 82),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3163 127),(R (R Z7311 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R Z4524 u96 96),Z618,Z618⟩,⟨Z1409,(R Z5312 u124 124),Z1409,Z1409⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6579,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3328,(R Z7639 u94 94),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z765 15),Z4772,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5584 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2673 u36 36),Z6860,(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3699⟩⟩,⟨⟨⟨Z88,(R Z4060 u76 76),Z88,Z88⟩,⟨Z1086,(R (R Z4989 u76 76) u124 124),Z1086,Z1086⟩,⟨(R u40 Z2038 40),Z5994,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨Z2961,Z7148,Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),(R Z4326 u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1304,Z5184,Z1304,Z1304⟩,⟨(R u108 Z2224 108),(R (R Z6350 u24 24) u88 88),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3215,(R (R Z7491 u24 24) u88 88),Z3215,Z3215⟩⟩,⟨⟨Z676,(R Z4644 u124 124),Z676,Z676⟩,⟨Z1470,Z5356,Z1470,Z1470⟩,⟨(R u113 Z2529 113),Z6695,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3465,(R Z7710 u94 94),Z3465,Z3465⟩⟩,⟨⟨Z887,Z4819,Z887,Z887⟩,⟨(R u100 Z1798 100),(R (R Z5661 u96 96) u124 124),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2738 113),(R (R Z6916 u70 70) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3763⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4110 u76 76),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1148,Z5057,Z1148,Z1148⟩,⟨Z2119,(R (R (R Z6046 u24 24) u70 70) u88 88),Z2119,Z2119⟩,⟨Z3010,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3010,Z3010⟩⟩,⟨⟨Z483,Z4418,Z483,Z483⟩,⟨Z1355,Z5207,Z1355,Z1355⟩,⟨Z2343,(R (R Z6399 u24 24) u88 88),Z2343,Z2343⟩,⟨(R u63 Z3247 63),(R (R (R Z7520 u24 24) u88 88) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4694 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1508,(R Z5412 u112 112),Z1508,Z1508⟩,⟨(R u49 Z2546 49),(R (R Z6734 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3536,Z7814,Z3536,Z3536⟩⟩,⟨⟨Z961,Z4876,Z961,Z961⟩,⟨(R u38 Z1873 38),(R (R Z5739 u96 96) u112 112),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2797,(R Z6972 u70 70),Z2797,Z2797⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3959 u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R Z4913 u76 76),Z1006,Z1006⟩,⟨(R u40 (R u38 Z1935 38) 40),(R (R Z5858 u112 112) u124 124),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R u127 Z2850 127),(R Z7035 u70 70),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z265 38),Z4180,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨Z1267,Z5108,Z1267,Z1267⟩,⟨(R u108 Z2163 108),Z6139,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3095 u44 44),(R Z7266 u82 82),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z551 79),Z4486,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1397,(R Z5288 u112 112),Z1397,Z1397⟩,⟨(R u38 Z2366 38),Z6535,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u63 Z3271 63),(R (R Z7561 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4749 u76 76) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5540 u96 96) u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R (R Z6796 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4026,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1063,(R Z4939 u76 76),Z1063,Z1063⟩,⟨Z2015,(R Z5954 u70 70),Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z7106,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4270 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1292,(R Z5145 u96 96),Z1292,Z1292⟩,⟨Z2187,(R Z6226 u82 82),Z2187,Z2187⟩,⟨Z3177,(R (R Z7319 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4540 u96 96) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1413,Z5332,Z1413,Z1413⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6594,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3412,Z7650,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z786 79),Z4781,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1736 u36 36),(R (R Z5606 u96 96) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u100 Z2685 100),(R (R Z6884 u70 70) u82 82),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4072 u76 76),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1096,(R (R Z5009 u76 76) u96 96),Z1096,Z1096⟩,⟨(R u40 (R u38 Z2045 38) 40),Z6014,(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨Z2976,(R (R (R Z7174 u24 24) u82 82) u88 88),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z434 65),(R Z4356 u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1308,(R (R Z5188 u112 112) u124 124),Z1308,Z1308⟩,⟨(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R (R Z6364 u24 24) u88 88),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124)⟩,⟨(R Z3225 u94 94),(R (R Z7502 u24 24) u88 88),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z689,(R Z4658 u112 112),Z689,Z689⟩,⟨(R Z1494 u94 94),Z5362,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2533 113),Z6710,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3493,(R Z7729 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z922,Z4825,Z922,Z922⟩,⟨Z1809,(R Z5689 u112 112),Z1809,Z1809⟩,⟨(R u113 Z2745 113),(R Z6943 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3773⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4124,(R u100 Z177 100),(R u100 Z177 100)⟩,⟨Z1168,Z5068,Z1168,Z1168⟩,⟨Z2128,(R Z6066 u70 70),Z2128,Z2128⟩,⟨(R Z3015 u124 124),(R (R Z7216 u82 82) u94 94),(R Z3015 u124 124),(R Z3015 u124 124)⟩⟩,⟨⟨Z495,(R Z4426 u96 96),Z495,Z495⟩,⟨Z1369,(R Z5224 u96 96),Z1369,Z1369⟩,⟨Z2348,Z6414,Z2348,Z2348⟩,⟨(R u127 Z3251 127),(R (R Z7525 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4708,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1512,(R Z5417 u124 124),Z1512,Z1512⟩,⟨(R u49 Z2551 49),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3560⟩,⟨⟨Z966,(R Z4885 u112 112),Z966,Z966⟩,⟨Z1912,(R (R Z5749 u96 96) u112 112),Z1912,Z1912⟩,⟨(R Z2803 u102 102),(R Z6979 u70 70),(R Z2803 u102 102),(R Z2803 u102 102)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3980,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4919 u76 76) u124 124),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z5865 u112 112),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R u40 Z2871 40),(R Z7049 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u15 Z309 15),Z4190,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1274,Z5114,Z1274,Z1274⟩,⟨Z2167,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2167,Z2167⟩,⟨(R u63 Z3127 63),(R Z7289 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4496,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1401,Z5297,Z1401,Z1401⟩,⟨Z2384,Z6555,Z2384,Z2384⟩,⟨(R u127 Z3292 127),(R (R Z7565 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4754,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1628 u24 24),(R Z5564 u124 124),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2636 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4038,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1074,(R Z4951 u76 76),Z1074,Z1074⟩,⟨(R Z2024 u104 104),Z5970,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),(R Z7119 u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u40 Z371 40),Z4290,(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1296,Z5169,Z1296,Z1296⟩,⟨(R Z2210 u44 44),(R (R Z6294 u24 24) u88 88),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3196,(R Z7350 u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z648 79),(R Z4550 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1442 u96 96) u124 124),(R Z5336 u112 112),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u49 Z2509 49),Z6619,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3432,Z7682,Z3432,Z3432⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4788 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1763 u102 102),(R Z5643 u112 112),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2706 49),(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4080 u76 76) u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z5038 u76 76) u112 112),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2084,Z6023,Z2084,Z2084⟩,⟨Z2981,(R Z7185 u82 82),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z446 65),Z4374,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1330,Z5195,Z1330,Z1330⟩,⟨Z2318,(R (R Z6372 u24 24) u88 88),Z2318,Z2318⟩,⟨(R Z3229 u94 94),(R (R Z7509 u24 24) u88 88),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z694,(R Z4668 u124 124),Z694,Z694⟩,⟨Z1499,(R (R Z5369 u96 96) u112 112),Z1499,Z1499⟩,⟨(R u113 Z2537 113),(R Z6719 u70 70),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3505,Z7758,Z3505,Z3505⟩⟩,⟨⟨Z941,(R Z4838 u96 96),Z941,Z941⟩,⟨(R u100 Z1848 100),(R Z5702 u112 112),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u38 Z2769 38),(R (R (R Z6949 u24 24) u70 70) u88 88),(R u38 Z2769 38),(R u38 Z2769 38)⟩,Z3800⟩⟩,⟨⟨⟨(R Z188 u76 76),Z4138,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R Z1177 u88 88),Z5074,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,(R Z6087 u70 70),Z2135,Z2135⟩,⟨(R u63 Z3025 63),(R Z7234 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z505,Z4448,Z505,Z505⟩,⟨Z1376,(R Z5243 u112 112),Z1376,Z1376⟩,⟨Z2352,Z6438,Z2352,Z2352⟩,⟨(R u127 Z3256 127),(R (R Z7530 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4716 u112 112) u124 124),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1516,(R Z5510 u96 96),Z1516,Z1516⟩,⟨(R u113 Z2572 113),(R Z6760 u82 82),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3579⟩,⟨⟨Z972,Z4893,Z972,Z972⟩,⟨(R Z1922 u102 102),(R Z5828 u112 112),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2808 63),(R (R Z6991 u70 70) u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3996,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1025,(R Z4924 u76 76),Z1025,Z1025⟩,⟨(R u38 Z1943 38),(R (R Z5871 u112 112) u124 124),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R Z2906 u104 104),(R (R (R Z7084 u24 24) u88 88) u94 94),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4240 u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1283,Z5131,Z1283,Z1283⟩,⟨(R u108 Z2174 108),(R Z6194 u82 82),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3152 127),(R (R Z7307 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4506 u124 124),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1405,(R Z5307 u112 112),Z1405,Z1405⟩,⟨(R (R Z2398 u102 102) u112 112),Z6566,(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3319,(R Z7587 u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u15 Z761 15),(R Z4766 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1659,(R Z5577 u112 112),Z1659,Z1659⟩,⟨Z2665,(R Z6829 u94 94),Z2665,Z2665⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4048,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,(R (R Z4977 u76 76) u124 124),Z1082,Z1082⟩,⟨Z2029,Z5982,Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R Z7127 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u88 88) u104 104),Z4302,(R (R (R Z403 u70 70) u88 88) u104 104),(R (R (R Z403 u70 70) u88 88) u104 104)⟩,⟨Z1300,Z5177,Z1300,Z1300⟩,⟨(R u108 Z2217 108),Z6314,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3201,(R (R Z7408 u24 24) u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z659 79),(R Z4634 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1447,(R Z5341 u96 96),Z1447,Z1447⟩,⟨(R u113 Z2525 113),Z6659,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3456,(R Z7695 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4796,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1788 u36 36),(R Z5655 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z6908 u70 70) u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3758⟩⟩,⟨⟨⟨Z139,(R Z4100 u76 76),Z139,Z139⟩,⟨(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R Z5051 u76 76) u112 112),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94),(R (R (R (R Z1128 u70 70) u82 82) u88 88) u94 94)⟩,⟨Z2108,(R (R Z6034 u70 70) u82 82),Z2108,Z2108⟩,⟨Z2998,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z459,Z4404,Z459,Z459⟩,⟨(R Z1338 u82 82),Z5202,(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2330,(R (R Z6390 u24 24) u88 88),Z2330,Z2330⟩,⟨(R u63 Z3239 63),(R (R (R Z7513 u24 24) u88 88) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z704,(R Z4680 u112 112),Z704,Z704⟩,⟨Z1504,(R Z5393 u112 112),Z1504,Z1504⟩,⟨(R u49 Z2542 49),(R Z6727 u70 70),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3522,Z7791,Z3522,Z3522⟩⟩,⟨⟨Z951,(R (R Z4855 u96 96) u112 112),Z951,Z951⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5729 u96 96),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2788,(R (R (R Z6956 u24 24) u70 70) u88 88),Z2788,Z2788⟩,Z3832⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4146 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1235,Z5082,Z1235,Z1235⟩,⟨Z2143,(R Z6096 u70 70),Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R (R Z7240 u82 82) u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4456 u112 112),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1388,(R Z5254 u112 112),Z1388,Z1388⟩,⟨Z2358,Z6458,Z2358,Z2358⟩,⟨(R u127 Z3261 127),(R (R Z7538 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4724 u124 124),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1520,(R Z5528 u112 112),Z1520,Z1520⟩,⟨(R u49 Z2595 49),Z6767,(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3602⟩,⟨⟨Z979,(R Z4900 u112 112),Z979,Z979⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z5835 u124 124),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u63 Z2826 63),(R Z6999 u70 70),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3886,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z990,(R Z4908 u76 76),Z990,Z990⟩,⟨(R u38 Z1932 38),(R Z5849 u112 112),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2846 127),(R Z7024 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z4174 u112 112),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1262,(R Z5098 u112 112),Z1262,Z1262⟩,⟨Z2154,Z6134,Z2154,Z2154⟩,⟨Z3082,(R Z7254 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R u15 Z519 15),(R Z4470 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1394,(R (R Z5266 u96 96) u124 124),Z1394,Z1394⟩,⟨(R u38 Z2363 38),(R Z6519 u94 94),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u63 Z3268 63),(R (R Z7553 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4738 u76 76),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5535 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2622 113),Z6789,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3617⟩⟩,⟨⟨⟨Z35,Z4018,Z35,Z35⟩,⟨Z1053,(R (R Z4935 u76 76) u124 124),Z1053,Z1053⟩,⟨(R u40 Z1984 40),Z5915,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7092 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z341 79),Z4258,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1289,(R Z5140 u96 96),Z1289,Z1289⟩,⟨Z2179,(R Z6219 u82 82),Z2179,Z2179⟩,⟨(R u127 Z3164 127),(R (R Z7316 u24 24) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4528 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1410,(R Z5323 u112 112),Z1410,Z1410⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6586,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3352,(R Z7642 u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z766 15),(R Z4773 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5586 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2679 100),Z6870,(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3703⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4064 u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1093,(R (R Z4998 u76 76) u112 112),Z1093,Z1093⟩,⟨(R u40 Z2039 40),Z5995,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2965,Z7159,Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4348,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1305,(R Z5185 u124 124),Z1305,Z1305⟩,⟨Z2229,(R (R Z6354 u24 24) u88 88),Z2229,Z2229⟩,⟨Z3217,(R (R Z7497 u24 24) u88 88),Z3217,Z3217⟩⟩,⟨⟨Z681,Z4648,Z681,Z681⟩,⟨Z1471,(R Z5359 u112 112),Z1471,Z1471⟩,⟨(R u113 Z2530 113),Z6702,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R Z7711 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z888,(R Z4822 u112 112),Z888,Z888⟩,⟨(R u100 Z1799 100),(R Z5662 u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2739 113),(R Z6922 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3764⟩⟩,⟨⟨⟨(R Z166 u36 36),(R (R Z4116 u76 76) u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1151 u24 24),Z5059,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2121,(R Z6050 u70 70),Z2121,Z2121⟩,⟨(R Z3012 u124 124),(R (R (R Z7213 u24 24) u82 82) u88 88),(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨Z484,Z4420,Z484,Z484⟩,⟨Z1356,(R Z5218 u112 112),Z1356,Z1356⟩,⟨Z2344,(R Z6406 u94 94),Z2344,Z2344⟩,⟨(R u127 Z3248 127),(R (R (R Z7521 u24 24) u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4696 u112 112),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨Z1509,(R (R Z5413 u112 112) u124 124),Z1509,Z1509⟩,⟨(R u49 Z2548 49),(R Z6737 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,Z7839,Z3553,Z3553⟩⟩,⟨⟨Z963,(R Z4879 u112 112),Z963,Z963⟩,⟨(R u38 Z1874 38),(R (R Z5743 u96 96) u112 112),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R Z2800 u102 102),(R Z6973 u70 70),(R Z2800 u102 102),(R Z2800 u102 102)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3970,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1016,(R Z4915 u76 76),Z1016,Z1016⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z5859 u112 112),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u127 Z2852 127),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4184 u124 124),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1268,(R Z5111 u112 112),Z1268,Z1268⟩,⟨(R u108 Z2164 108),Z6147,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R Z3096 u44 44),(R Z7269 u82 82),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z555 79),Z4488,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1398,Z5289,Z1398,Z1398⟩,⟨(R u38 Z2368 38),Z6538,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u63 Z3272 63),(R (R Z7562 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4750 u76 76),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5541 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R (R Z6802 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4032,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1070,(R (R Z4941 u76 76) u96 96),Z1070,Z1070⟩,⟨Z2016,(R Z5955 u70 70),Z2016,Z2016⟩,⟨(R u49 Z2926 49),(R Z7107 u94 94),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z349,Z4282,Z349,Z349⟩,⟨Z1293,(R (R Z5146 u96 96) u124 124),Z1293,Z1293⟩,⟨Z2189,(R Z6227 u82 82),Z2189,Z2189⟩,⟨Z3182,(R Z7321 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z645 79),(R Z4542 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1414,Z5333,Z1414,Z1414⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6595,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3417,Z7654,Z3417,Z3417⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4782 u124 124),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R u100 Z1752 100),(R Z5628 u112 112),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2686,(R (R (R Z6887 u24 24) u70 70) u88 88),Z2686,Z2686⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4074 u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1098 u24 24),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6018,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z2977,(R Z7176 u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z437 65),(R Z4364 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,(R Z5189 u112 112),Z1317,Z1317⟩,⟨Z2295,(R (R Z6366 u24 24) u88 88),Z2295,Z2295⟩,⟨(R Z3226 u94 94),(R (R Z7504 u24 24) u88 88),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z690,(R Z4660 u112 112),Z690,Z690⟩,⟨(R Z1495 u94 94),(R Z5365 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2534 113),(R Z6713 u70 70),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3495,Z7744,Z3495,Z3495⟩⟩,⟨⟨Z934,(R Z4827 u96 96),Z934,Z934⟩,⟨Z1817,Z5692,Z1817,Z1817⟩,⟨Z2753,(R (R (R Z6946 u24 24) u70 70) u88 88),Z2753,Z2753⟩,Z3793⟩⟩,⟨⟨⟨(R u100 Z180 100),Z4126,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨Z1171,(R Z5069 u112 112),Z1171,Z1171⟩,⟨Z2131,(R Z6067 u70 70),Z2131,Z2131⟩,⟨(R Z3017 u124 124),(R Z7226 u82 82),(R Z3017 u124 124),(R Z3017 u124 124)⟩⟩,⟨⟨Z502,(R Z4428 u96 96),Z502,Z502⟩,⟨Z1370,(R Z5231 u112 112),Z1370,Z1370⟩,⟨Z2349,Z6418,Z2349,Z2349⟩,⟨(R u127 Z3252 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4710 u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1513,(R (R Z5460 u96 96) u112 112),Z1513,Z1513⟩,⟨(R u113 Z2568 113),(R Z6752 u82 82),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3572⟩,⟨⟨Z967,Z4888,Z967,Z967⟩,⟨(R Z1918 u102 102),(R (R Z5750 u96 96) u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2804 u102 102),(R (R Z6982 u70 70) u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3982,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1020 u82 82),(R Z4920 u76 76),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z5868 u124 124),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨(R Z2881 u24 24),(R (R Z7054 u24 24) u88 88),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u15 Z314 15),Z4208,(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1277,(R Z5116 u96 96),Z1277,Z1277⟩,⟨Z2169,(R Z6182 u82 82),Z2169,Z2169⟩,⟨(R u63 Z3128 63),(R Z7291 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z576,(R Z4498 u112 112),Z576,Z576⟩,⟨Z1402,(R Z5299 u112 112),Z1402,Z1402⟩,⟨Z2393,Z6558,Z2393,Z2393⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R Z7566 u24 24) u88 88),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨Z758,Z4756,Z758,Z758⟩,⟨Z1629,Z5567,Z1629,Z1629⟩,⟨Z2645,Z6821,Z2645,Z2645⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4040,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1075,(R Z4966 u76 76),Z1075,Z1075⟩,⟨(R Z2025 u104 104),(R (R Z5974 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),(R Z7120 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z4294,(R (R Z400 u70 70) u88 88),(R (R Z400 u70 70) u88 88)⟩,⟨Z1297,(R Z5170 u124 124),Z1297,Z1297⟩,⟨(R Z2211 u44 44),Z6298,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3198,Z7392,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z656 79),Z4624,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z5337,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u49 Z2510 49),Z6622,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3434,(R Z7689 u94 94),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4791,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1765,(R Z5647 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2707 49),(R (R Z6905 u70 70) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4092 u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R Z5043 u76 76) u112 112),(R (R (R Z1125 u70 70) u82 82) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨Z2096,Z6026,Z2096,Z2096⟩,⟨Z2989,(R (R (R Z7188 u24 24) u82 82) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z449 65),(R Z4380 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5196,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2319,(R (R Z6386 u24 24) u88 88),Z2319,Z2319⟩,⟨(R u63 Z3233 63),(R (R Z7510 u24 24) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z695,Z4672,Z695,Z695⟩,⟨Z1501,(R Z5370 u96 96),Z1501,Z1501⟩,⟨(R u113 Z2538 113),(R (R Z6720 u70 70) u94 94),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3506,Z7764,Z3506,Z3506⟩⟩,⟨⟨Z948,Z4848,Z948,Z948⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5703 u112 112) u124 124),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u38 Z2773 38),(R (R (R Z6950 u24 24) u70 70) u88 88),(R u38 Z2773 38),(R u38 Z2773 38)⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4140,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R Z5077 u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,(R Z6090 u70 70),Z2136,Z2136⟩,⟨(R u63 Z3037 63),(R Z7235 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4450,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1381,(R Z5245 u124 124),Z1381,Z1381⟩,⟨(R u38 Z2353 38),Z6442,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u127 Z3257 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4718 u112 112),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1517,(R Z5519 u124 124),Z1517,Z1517⟩,⟨(R u113 Z2573 113),(R Z6761 u82 82),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3589⟩,⟨⟨Z973,(R Z4894 u112 112),Z973,Z973⟩,⟨Z1923,(R Z5832 u112 112),Z1923,Z1923⟩,⟨(R u63 Z2814 63),(R Z6993 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3998,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1038,(R (R Z4926 u76 76) u96 96),Z1038,Z1038⟩,⟨(R u38 Z1944 38),(R Z5879 u70 70),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z2907 u88 88),(R (R Z7085 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u79 Z331 79),Z4242,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1285,(R Z5134 u112 112),Z1285,Z1285⟩,⟨(R u108 Z2175 108),(R Z6199 u82 82),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3153 127),(R (R Z7308 u24 24) u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4508 u124 124),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1406,(R (R Z5308 u112 112) u124 124),Z1406,Z1406⟩,⟨(R Z2399 u102 102),Z6570,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3320,Z7596,Z3320,Z3320⟩⟩,⟨⟨(R u15 Z762 15),Z4767,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5581 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6835 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4052 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1083,(R (R Z4980 u76 76) u96 96),Z1083,Z1083⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z5986 u94 94),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨(R u113 Z2955 113),Z7131,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4306 u124 124),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨Z1301,(R Z5179 u112 112),Z1301,Z1301⟩,⟨(R u108 Z2218 108),Z6318,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3208,(R (R Z7409 u24 24) u88 88),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z660 79),(R Z4636 u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1452,(R Z5348 u112 112),Z1452,Z1452⟩,⟨(R u113 Z2526 113),Z6663,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3458,(R Z7696 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4797 u124 124),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1789 u36 36),(R Z5656 u96 96),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2731 113),(R (R Z6909 u70 70) u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3759⟩⟩,⟨⟨⟨Z141,(R Z4104 u76 76),Z141,Z141⟩,⟨Z1129,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1129,Z1129⟩,⟨Z2109,(R (R Z6035 u70 70) u82 82),Z2109,Z2109⟩,⟨Z3001,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3001,Z3001⟩⟩,⟨⟨Z471,(R Z4406 u112 112),Z471,Z471⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5204 u112 112),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2338,(R (R Z6391 u24 24) u88 88),Z2338,Z2338⟩,⟨(R u63 Z3242 63),(R (R (R Z7514 u24 24) u88 88) u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z710,Z4684,Z710,Z710⟩,⟨Z1505,Z5394,Z1505,Z1505⟩,⟨(R u49 Z2543 49),(R Z6728 u70 70),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3527,Z7793,Z3527,Z3527⟩⟩,⟨⟨Z952,(R Z4856 u96 96),Z952,Z952⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5730 u96 96) u124 124),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨Z2790,(R (R (R Z6957 u24 24) u70 70) u88 88),Z2790,Z2790⟩,Z3842⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4160,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1236,(R Z5084 u112 112),Z1236,Z1236⟩,⟨Z2144,(R Z6103 u82 82),Z2144,Z2144⟩,⟨(R u127 Z3062 127),(R (R Z7244 u82 82) u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z511 u76 76),Z4458,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1389,Z5257,Z1389,Z1389⟩,⟨(R u38 Z2359 38),(R Z6494 u94 94),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3263 127),(R (R Z7540 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4732 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1525,Z5529,Z1525,Z1525⟩,⟨(R u49 Z2597 49),(R Z6768 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3613⟩,⟨⟨Z980,(R Z4901 u124 124),Z980,Z980⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z5839 u112 112),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u127 Z2834 127),(R Z7006 u70 70),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3880⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25452 ok25452)
