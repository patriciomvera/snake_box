import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33438 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277107) (lf 972875381952970802) (lf 57349)) (node (lf 1269911) (lf 981902379597906006) (lf 1269911) (lf 1269911)) (node (lf 118760746287240) (lf 8855355989767643299894) (lf 118760746287240) (lf 118760746287240)) (node (lf 16040911047) (lf 107761266884616) (lf 16040911047) (lf 16040911047))) (node (node (lf 4899086345) (lf 3375457) (lf 118760409858116) (lf 4899086345)) (node (lf 10994736881380318601250) (lf 13422362648) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 120410953375891) (lf 1004411577682149384) (lf 120410953375891) (lf 120410953375891)) (node (lf 1974385) (lf 107761535320076) (lf 1974385) (lf 1974385))) (node (node (lf 7600842263877932630150) (lf 1335320) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1499191) (lf 8855247889082935050268) (lf 1499191) (lf 1499191)) (node (lf 136904298930377) (lf 1004403883919212594) (lf 136904298930377) (lf 136904298930377)) (node (lf 141303956054201) (lf 8707773011286746021908) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 31337759301653) (lf 16644595832) (lf 31337759301653) (lf 31337759301653)) (node (lf 581699) (lf 13422461000) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 7231754255613330292744) (lf 1826911) (lf 1826911)) (node (lf 2105593) (lf 120957285662756) (lf 2105593) (lf 2105593)))) (node (node (node (lf 1204363) (lf 3227973) (lf 990889781536456754) (lf 1204363)) (node (lf 15100813469) (lf 918813493921251344) (lf 15100813469) (lf 15100813469)) (node (lf 8634058124478159274122) (lf 9150593976835685220424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255283307) (lf 7969939270536971042824) (lf 8255283307) (lf 8255283307))) (node (node (lf 9597722763) (lf 3342701) (lf 115462277578826) (lf 9597722763)) (node (lf 11745452175) (lf 1080962874132037656) (lf 11745452175) (lf 11745452175)) (node (lf 51132995510293) (lf 9396019212) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990867) (lf 972854492306014220) (lf 1990867) (lf 1990867))) (node (node (lf 1204243) (lf 123158389325848) (lf 1204243) (lf 1204243)) (node (lf 1107986675685179542) (lf 981870486714220572) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 138003542139083) (lf 1004418177973239864) (lf 138003542139083) (lf 138003542139083)) (node (lf 9298289549712696230074) (lf 7305658340891777351716) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107127827) (lf 918841538581725238) (lf 6107127827) (lf 6107127827)) (node (lf 1026932878649893058) (lf 117661569302606) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 123709890961569) (lf 666607518621007880) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244301) (lf 7231925408891845099558) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630814725) (lf 3408207) (lf 945857083797553208) (lf 4630814725)) (node (lf 98967120789636) (lf 117657408552976) (lf 98967120789636) (lf 98967120789636)) (node (lf 121509793849485) (lf 8855446073854818779212) (lf 121509793849485) (lf 121509793849485)) (node (lf 110016824881924623630630988) (lf 7969660049559096819724) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 9887797112474035109892) (lf 3187075) (lf 129757136912476) (lf 9887797112474035109892)) (node (lf 92487031301390908245950482) (lf 119852807913496) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 9076798002144061571270) (lf 1004418175557320724) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 138555110080692) (lf 747678906030800916) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 15944596496403) (lf 981891931620196380) (lf 15944596496403) (lf 15944596496403)) (node (lf 136351858475188) (lf 123156980039726) (lf 136351858475188) (lf 136351858475188)) (node (lf 51133398294605) (lf 1004418178778546244) (lf 51133398294605) (lf 51133398294605)) (node (lf 1056879) (lf 8117369123332002562084) (lf 1056879) (lf 1056879))) (node (node (lf 51129237020685) (lf 1116994973108994106) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 136354072559706) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925349) (lf 6567788562548890320904) (lf 1925349) (lf 1925349)) (node (lf 3490073) (lf 8707745999584586399782) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9597689991) (lf 3408215) (lf 15838576700) (lf 9597689991)) (node (lf 1035927981061849222) (lf 9298077826646756917264) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 1135030259721961556) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135037413930598604) (lf 7969741114352389636108) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1140973579) (lf 878287698908119056) (lf 1140973579) (lf 1140973579)) (node (lf 29140480991253) (lf 102265050841116) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287332425) (lf 1004423674189283364) (lf 53332287332425) (lf 53332287332425)) (node (lf 16577781943) (lf 8117396136133673811988) (lf 16577781943) (lf 16577781943))) (node (node (lf 810733704834072708) (lf 13691805772) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 33539064504349) (lf 112162400469046) (lf 33539064504349) (lf 33539064504349)) (node (lf 105181121531399715726917660) (lf 14967046232) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2023647) (lf 1062939679261163556) (lf 2023647) (lf 2023647))) (node (node (lf 990878240020267148) (lf 1135019269370642508) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57730333745221) (lf 8265042163909842763828) (lf 57730333745221) (lf 57730333745221)) (node (lf 7047258181) (lf 7969795155348894924808) (lf 7047258181) (lf 7047258181)) (node (lf 3309861) (lf 7969822195638356869162) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 155655) (lf 3473719) (lf 107764085456946) (lf 155655)) (node (lf 1826967) (lf 1008926174237950042) (lf 1826967) (lf 1826967)) (node (lf 99739700883462732043010058) (lf 7896125307828606435400) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15503777959) (lf 882780300735184904) (lf 15503777959) (lf 15503777959))) (node (node (lf 79174032212100) (lf 3490145) (lf 7969939303522319876164) (lf 79174032212100)) (node (lf 1053944579064422562) (lf 14362001432) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1089988771729391762) (lf 1004418174752014344) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1657395039200723052) (lf 8707745985290935238668) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10035172900632860393480) (lf 102265520603160) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 8043681221830785957916) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354006221000) (lf 1004411580500721714) (lf 136354006221000) (lf 136354006221000)) (node (lf 8389615675) (lf 9932963860) (lf 8389615675) (lf 8389615675))) (node (node (lf 31337759285257) (lf 878304193596047406) (lf 31337759285257) (lf 31337759285257)) (node (lf 1630403) (lf 131954818023496) (lf 1630403) (lf 1630403)) (node (lf 778319) (lf 8117197971152999383048) (lf 778319) (lf 778319)) (node (lf 3162371) (lf 8117513238520078680100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597587) (lf 3211591) (lf 990893079265771576) (lf 1597587)) (node (lf 303139) (lf 85771570872336) (lf 303139) (lf 303139)) (node (lf 42336231399437) (lf 9150512914241415659596) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 972852293282758664) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476787339) (lf 3441009) (lf 129755928952906) (lf 11476787339)) (node (lf 16040452239) (lf 1008908577555300376) (lf 16040452239) (lf 16040452239)) (node (lf 48934106587207) (lf 1004423672578670604) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846315731) (lf 6125057704176870785044) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570453523) (lf 10940022812) (lf 5570453523) (lf 5570453523)) (node (lf 31339772813337) (lf 1134992876326518812) (lf 31339772813337) (lf 31339772813337)) (node (lf 138003407855771) (lf 122608700391484) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227422780) (lf 7969741127546529169444) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550643867) (lf 981891933365026870) (lf 12550643867) (lf 12550643867)) (node (lf 1026932878448541828) (lf 136353267253326) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214564941984) (lf 6567779555349635563528) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440913) (lf 101166210285606) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221568645) (lf 3539279) (lf 1062950674377801784) (lf 13221568645)) (node (lf 1026919682161262724) (lf 136349106503696) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130305886822541) (lf 9298239989218691383372) (lf 130305886822541) (lf 130305886822541)) (node (lf 13429788193594314358860) (lf 6789140486433576091660) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 112710479093899) (lf 3441021) (lf 1062968266563846232) (lf 112710479093899)) (node (lf 102816485367955) (lf 981902372551442456) (lf 102816485367955) (lf 102816485367955)) (node (lf 9076798001593970114710) (lf 828752495617966116) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 8117315071340380995604) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 1116999920441557020) (lf 29139004497941) (lf 29139004497941)) (node (lf 67623924949035) (lf 102266661453876) (lf 67623924949035) (lf 67623924949035)) (node (lf 68725718605853) (lf 1004413780866187334) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 101166076067876) (lf 974959) (lf 974959))) (node (node (lf 85837127663781805736280084) (lf 963880284506996808) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 138553498501216) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925351) (lf 7453232278088559411208) (lf 1925351) (lf 1925351)) (node (lf 3440925) (lf 120957419880486) (lf 3440925) (lf 3440925)))) (node (node (node (lf 11208351879) (lf 3178841) (lf 120953259130940) (lf 11208351879)) (node (lf 7046750245) (lf 918820090991050776) (lf 7046750245) (lf 7046750245)) (node (lf 1071978770998018190) (lf 9298167939321234718810) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7584210991) (lf 801717703512834060) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301723147) (lf 878301992559493136) (lf 5301723147) (lf 5301723147)) (node (lf 33538661720085) (lf 10469670940) (lf 33538661720085) (lf 33538661720085)) (node (lf 48933972287513) (lf 1004410480183771174) (lf 48933972287513) (lf 48933972287513)) (node (lf 66527500640313) (lf 990873288056471572) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 810733704834072708) (lf 1335380) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1423171021246464028) (lf 131953610063926) (lf 1423171021246464028) (lf 1423171021246464028)) (node (lf 123709890977949) (lf 1826920) (lf 123709890977949) (lf 123709890977949)) (node (lf 8658067577) (lf 7969876235535350530084) (lf 8658067577) (lf 8658067577))) (node (node (lf 778273) (lf 1008919579315667022) (lf 778273) (lf 778273)) (node (lf 12101460469257547055112) (lf 963869282075836468) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 6778560549) (lf 828737102253850632) (lf 6778560549) (lf 6778560549)) (node (lf 3457321) (lf 7969876238833885413418) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1138821) (lf 3506491) (lf 118759201898546) (lf 1138821)) (node (lf 2214830105) (lf 1080987068958376032) (lf 2214830105) (lf 2214830105)) (node (lf 129206509478091) (lf 9298077857433082495048) (lf 129206509478091) (lf 129206509478091)) (node (lf 66528037642341) (lf 891787499989942280) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 109960827576454) (lf 3195235) (lf 972885278631592004) (lf 109960827576454)) (node (lf 1433647) (lf 16643981336) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 1004384090159480844) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248952557) (lf 8707773006888699510796) (lf 17248952557) (lf 17248952557))) (node (node (lf 1224996691971784712) (lf 112161125400600) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 101717107859607) (lf 8043699236229295472668) (lf 101717107859607) (lf 101717107859607)) (node (lf 51133398278219) (lf 1004418177570586674) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 8117540251321749930004) (lf 16980599027) (lf 16980599027))) (node (node (lf 84628054144109948558278664) (lf 107214061338670) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 46734412161093) (lf 13690896460) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 6124985639985762959368) (lf 1827023) (lf 1827023)) (node (lf 3260675) (lf 990882084955062308) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409359877) (lf 3342663) (lf 8117450199120411656248) (lf 1409359877)) (node (lf 1351843) (lf 8264843985735028801552) (lf 1351843) (lf 1351843)) (node (lf 59929625468997) (lf 1080976068271833164) (lf 59929625468997) (lf 59929625468997)) (node (lf 15906726059) (lf 1062924286098735112) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624500363) (lf 3539313) (lf 118761349382226) (lf 13624500363)) (node (lf 1071952929991475342) (lf 1117002666804314136) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 103367511432038939215052822) (lf 1004393986301149204) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712097973) (lf 7305649324896429572116) (lf 16712097973) (lf 16712097973))) (node (node (lf 14161191059) (lf 878301993364799516) (lf 14161191059) (lf 14161191059)) (node (lf 3825639449) (lf 9298140883638609985564) (lf 3825639449) (lf 3825639449)) (node (lf 9224371956933029675162) (lf 1826876) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139105067180253) (lf 7453250307880231714852) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12550627467) (lf 1116999922186387510) (lf 12550627467) (lf 12550627467)) (node (lf 98531217821735768226848834) (lf 16107044948) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 942181) (lf 7453223270889304653832) (lf 942181) (lf 942181)) (node (lf 3178773) (lf 891803990382575654) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11074183301) (lf 3277139) (lf 990899676335603772) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 7527091316375616405520) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062962225558880396) (lf 981902372551442516) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104396091621) (lf 7453223273088327909388) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 112710479093893) (lf 3383707) (lf 112710479093893) (lf 112710479093893)) (node (lf 8929061900174174208146) (lf 1135026961187029016) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 66526426882133) (lf 1004411579561197604) (lf 66526426882133) (lf 66526426882133)) (node (lf 7986667575) (lf 93468420816916) (lf 7986667575) (lf 7986667575))) (node (node (lf 83417800140907063963435012) (lf 13087703092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138001260109995) (lf 12080283700) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057741) (lf 1004421477447696454) (lf 68725987057741) (lf 68725987057741)) (node (lf 2105595) (lf 828752498369429540) (lf 2105595) (lf 2105595))) (node (node (lf 88521223348365) (lf 1117002669690388552) (lf 88521223348365) (lf 88521223348365)) (node (lf 8486466157489704943750) (lf 7379508373079091216430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990891) (lf 747672311913824264) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 945847188192903206) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13356032135) (lf 3391835) (lf 7969885260326791331908) (lf 13356032135)) (node (lf 3825508361) (lf 981870486713761816) (lf 3825508361) (lf 3825508361)) (node (lf 47834460741651) (lf 1004384089891045384) (lf 47834460741651) (lf 47834460741651)) (node (lf 16175194319) (lf 101164465455116) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731956871) (lf 927848735286345744) (lf 9731956871) (lf 9731956871)) (node (lf 99517816152213) (lf 131951865233436) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526963769369) (lf 14966636582) (lf 66526963769369) (lf 66526963769369)) (node (lf 113643749955258445145505848) (lf 7748515297854340235284) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 5838675991) (lf 14362894422) (lf 5838675991) (lf 5838675991)) (node (lf 516155) (lf 112162668904506) (lf 516155) (lf 516155)) (node (lf 139103322218701) (lf 1004421478253002834) (lf 139103322218701) (lf 139103322218701)) (node (lf 8658034785) (lf 108862657576996) (lf 8658034785) (lf 8658034785))) (node (node (lf 188431) (lf 117660831105108) (lf 188431) (lf 188431)) (node (lf 110514274869385) (lf 1135006070466052148) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876165) (lf 8117396129536604045320) (lf 1876165) (lf 1876165)) (node (lf 3309867) (lf 120957688315946) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1138823) (lf 3350935) (lf 8117513246216660074546) (lf 1138823)) (node (lf 6509830169) (lf 1135043458626453624) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478226456770) (lf 1117002666804412488) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 7584161865) (lf 118756383326216) (lf 7584161865) (lf 7584161865))) (node (node (lf 1812045835) (lf 3211625) (lf 118760544075846) (lf 1812045835)) (node (lf 11142328850567594852390) (lf 918833285130780696) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 46734814781461) (lf 1004403881369075724) (lf 46734814781461) (lf 46734814781461)) (node (lf 8255332435) (lf 9396092940) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731940489) (lf 117658683621400) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 927827290783072284) (lf 135801968320663) (lf 135801968320663)) (node (lf 104576584825608357357895706) (lf 1004411580903374904) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 6272640672762163413028) (lf 16846315739) (lf 16846315739))) (node (node (lf 84628054252200188107194376) (lf 1080971124630487086) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 97926681079912863791333380) (lf 131955086458956) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 106390194929471084095537184) (lf 81372987424776) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3326211) (lf 7231889380094826070054) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483134469) (lf 3244363) (lf 120958627840056) (lf 2483134469)) (node (lf 1351717) (lf 109960827043856) (lf 1351717) (lf 1351717)) (node (lf 121509793849541) (lf 8265123241897275113548) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250155) (lf 6789068428839538032652) (lf 16846250155) (lf 16846250155))) (node (node (lf 42333143965709) (lf 3449251) (lf 120960775323736) (lf 42333143965709)) (node (lf 1974417) (lf 1117004865827602456) (lf 1974417) (lf 1974417)) (node (lf 135804250415303) (lf 1004411578487455764) (lf 135804250415303) (lf 135804250415303)) (node (lf 16711983285) (lf 8117306064141126238228) (lf 16711983285) (lf 16711983285))) (node (node (lf 14161240211) (lf 89620667334684) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 112161863598126) (lf 12416639157) (lf 12416639157)) (node (lf 53332555817045) (lf 1004411581708681284) (lf 53332555817045) (lf 53332555817045)) (node (lf 16980484317) (lf 801730897652367396) (lf 16980484317) (lf 16980484317))) (node (node (lf 1286173) (lf 963877535123947578) (lf 1286173) (lf 1286173)) (node (lf 98531217821735768159698950) (lf 131955757547606) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 843811) (lf 8117306057544056471560) (lf 843811) (lf 843811)) (node (lf 3375385) (lf 1062940778772791334) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1105927) (lf 3391829) (lf 14093533244) (lf 1105927)) (node (lf 127005875298439) (lf 918813494458548240) (lf 127005875298439) (lf 127005875298439)) (node (lf 1695823) (lf 1008926169741606996) (lf 1695823) (lf 1695823)) (node (lf 9298240007368016167116) (lf 8707601870102859120652) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 918820095555379338) (lf 3506559) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 31339638579237) (lf 1117024657037197336) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332287348761) (lf 14966620196) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130743) (lf 801722104512135188) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980840616371454885892) (lf 13087752250) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 137451504287914) (lf 131953475846196) (lf 137451504287914) (lf 137451504287914)) (node (lf 51132995575837) (lf 14966931530) (lf 51132995575837) (lf 51132995575837)) (node (lf 2056439) (lf 11006345252) (lf 2056439) (lf 2056439))) (node (node (lf 720662262378037388) (lf 963882483530252364) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 7527172400960118521908) (lf 40136939708425) (lf 40136939708425)) (node (lf 1990819) (lf 7969759126551875895304) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 990883184466690086) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1677795335) (lf 3539291) (lf 7969903274725300846660) (lf 1677795335)) (node (lf 1333122668064718884) (lf 11677319192) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 102157552558725185994768402) (lf 1004400582565707784) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16040911055) (lf 9395732492) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892706443) (lf 1008913528579162128) (lf 13892706443) (lf 13892706443)) (node (lf 12416622757) (lf 7379508363183486566428) (lf 12416622757) (lf 12416622757)) (node (lf 103972048106303450790821912) (lf 91266445205542) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 136905775325369) (lf 8707745989688981749780) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 12282159239) (lf 15033983072) (lf 12282159239) (lf 12282159239)) (node (lf 2105529) (lf 131953878499386) (lf 2105529) (lf 2105529)) (node (lf 1135030266232520908) (lf 6124949611188743929864) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 17249050849) (lf 909817291662245924) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319067) (lf 123158389325908) (lf 1319067) (lf 1319067)) (node (lf 972888033719779464) (lf 7527172402059630149686) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7986815079) (lf 990866690986704904) (lf 7986815079) (lf 7986815079)) (node (lf 3457327) (lf 101167015591986) (lf 3457327) (lf 3457327)))))) (node (node (node (node (node (lf 90117) (lf 3309875) (lf 990889780730888242) (lf 90117)) (node (lf 1269903) (lf 1008923977362178134) (lf 1269903) (lf 1269903)) (node (lf 1663051) (lf 9150503894947532996662) (lf 1663051) (lf 1663051)) (node (lf 16040911015) (lf 7748515291257270468616) (lf 16040911015) (lf 16040911015))) (node (node (lf 4899151881) (lf 3408225) (lf 120959433146436) (lf 4899151881)) (node (lf 10994736874783047434250) (lf 13690830872) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 133605092909203) (lf 9127583752) (lf 133605092909203) (lf 133605092909203)) (node (lf 62129856946281) (lf 7969876222341210996748) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1187857) (lf 548888) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 819740899725983772) (lf 30239992635415) (lf 30239992635415)) (node (lf 1117015867454570696) (lf 97860763222066) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 1153058410315055288) (lf 115458653700116) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 48929945346069) (lf 16912769148) (lf 48929945346069) (lf 48929945346069)) (node (lf 614467) (lf 117661166649416) (lf 614467) (lf 614467)) (node (lf 794719) (lf 7453115184498247565320) (lf 794719) (lf 794719)) (node (lf 17248952545) (lf 11006705700) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 1335435) (lf 3260741) (lf 1062947375842918450) (lf 1335435)) (node (lf 1319057) (lf 927820693310210064) (lf 1319057) (lf 1319057)) (node (lf 1679437) (lf 927853679062138956) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 8117513223126915891208) (lf 7315742795) (lf 7315742795))) (node (node (lf 10403029131) (lf 3285391) (lf 118760812511306) (lf 10403029131)) (node (lf 16040452267) (lf 918834384642424856) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429731860) (lf 14966423564) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1990835) (lf 990868890815528972) (lf 1990835) (lf 1990835))) (node (node (lf 1543675923) (lf 131954482479128) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 1008892084881096732) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 121510733373595) (lf 1004421476508172344) (lf 121510733373595) (lf 121510733373595)) (node (lf 2072701) (lf 7453232293481722200100) (lf 2072701) (lf 2072701))) (node (node (lf 6107389979) (lf 927848737836482614) (lf 6107389979) (lf 6107389979)) (node (lf 918844288368394372) (lf 119860592590926) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1153045214564942040) (lf 8707529810309797806088) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3293453) (lf 97867675353126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9463472261) (lf 3440975) (lf 972878681561825336) (lf 9463472261)) (node (lf 125356406513826) (lf 119856431841296) (lf 125356406513826) (lf 125356406513826)) (node (lf 130305886871693) (lf 9150593979034708475980) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429734148749317144652) (lf 666609717644263436) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474236461060) (lf 3219847) (lf 15838576744) (lf 9887797112474236461060)) (node (lf 92487031319405306755432466) (lf 123151745450008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 8191327264458147414166) (lf 1004423673115541524) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136355684057268) (lf 7231871355800711905300) (lf 136355684057268) (lf 136355684057268))) (node (node (lf 29139004465171) (lf 1008895937198424092) (lf 29139004465171) (lf 29139004465171)) (node (lf 1531963) (lf 131953073193006) (lf 1531963) (lf 1531963)) (node (lf 68725718605909) (lf 1004421477313478724) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 801730900605157412) (lf 1056863) (lf 1056863))) (node (node (lf 51131384569877) (lf 918844288233209928) (lf 51131384569877) (lf 51131384569877)) (node (lf 118210990497927) (lf 138553095848026) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990885) (lf 747672308961034248) (lf 1990885) (lf 1990885)) (node (lf 3522841) (lf 891803992664358950) (lf 3522841) (lf 3522841)))) (node (node (node (lf 10134560903) (lf 3424599) (lf 972892974139195452) (lf 10134560903)) (node (lf 8486322024707295297670) (lf 981863889644453904) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 1117024657037197396) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1135039063399366860) (lf 747674510937079820) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1140973575) (lf 10939924496) (lf 1140973575) (lf 1140973575)) (node (lf 33538930286629) (lf 109961632350236) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526963769429) (lf 90166933577764) (lf 66526963769429) (lf 66526963769429)) (node (lf 16577650871) (lf 882786895388966932) (lf 16577650871) (lf 16577650871))) (node (node (lf 85771907383428) (lf 13825761358) (lf 85771907383428) (lf 85771907383428)) (node (lf 68723570860085) (lf 12214501430) (lf 68723570860085) (lf 68723570860085)) (node (lf 105181121517887267174711324) (lf 14764728412) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 1958111) (lf 7453367401470543560740) (lf 1958111) (lf 1958111))) (node (node (lf 990879889489035404) (lf 113262784577614) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 48933166948361) (lf 8855337974269622157364) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047258149) (lf 8117369107938839773192) (lf 7047258149) (lf 7047258149)) (node (lf 3326245) (lf 828755796904312874) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155659) (lf 3506487) (lf 7969876243231931924530) (lf 155659)) (node (lf 1826959) (lf 1008926176385433690) (lf 1826959) (lf 1826959)) (node (lf 99740291179273090748661770) (lf 8043699260418551283784) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1108016365720617126) (lf 8707745983091911983112) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 900799099506311300) (lf 3514795) (lf 8117513256112264724548) (lf 900799099506311300)) (node (lf 1053937981793255562) (lf 14630469656) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1089990970752647314) (lf 1004421473286946824) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1657395039200723048) (lf 111060070252556) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 10035172900632860393480) (lf 107214866432024) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 101717107957927) (lf 8265042150715703230492) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454570696) (lf 1004413779524010034) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 8255332443) (lf 129752305074196) (lf 8255332443) (lf 8255332443))) (node (node (lf 48929945329673) (lf 900827139535339566) (lf 48929945329673) (lf 48929945329673)) (node (lf 1663171) (lf 136352864600136) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 630578721601978376) (lf 1843423) (lf 1843423)) (node (lf 3187075) (lf 945846088681275428) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7158066364012550996100) (lf 3227975) (lf 101162049568824) (lf 7158066364012550996100)) (node (lf 319523) (lf 6641530507245635469328) (lf 319523) (lf 319523)) (node (lf 59929625469003) (lf 9298086866831360507980) (lf 59929625469003) (lf 59929625469003)) (node (lf 16040960235) (lf 8707836055084459556872) (lf 16040960235) (lf 16040960235))) (node (node (lf 13624270987) (lf 3457393) (lf 8117540281008563880010) (lf 13624270987)) (node (lf 96218744414351) (lf 109956800512024) (lf 96218744414351) (lf 96218744414351)) (node (lf 103367511432038939215151174) (lf 122604942589964) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16846315699) (lf 6272631656766815633428) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 13087506460) (lf 10134659219) (lf 10134659219)) (node (lf 3825655833) (lf 8043744272225569259548) (lf 3825655833) (lf 3825655833)) (node (lf 138003407790235) (lf 122608834625596) (lf 138003407790235) (lf 138003407790235)) (node (lf 114852675792889672121417788) (lf 8117315080136474017828) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698127515) (lf 1008913531129298998) (lf 14698127515) (lf 14698127515)) (node (lf 1630279) (lf 14362001492) (lf 1630279) (lf 1630279)) (node (lf 1153045214564909216) (lf 6789140484234552836104) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3457297) (lf 7969822193439333613606) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3162451) (lf 13153894460) (lf 10000375941)) (node (lf 1368103) (lf 138548129792016) (lf 1368103) (lf 1368103)) (node (lf 130306960629901) (lf 9298276018015710412876) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104396091627) (lf 738667308729532428) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86321394720901) (lf 3506557) (lf 1062970465587101788) (lf 86321394720901)) (node (lf 6863008549520194945170) (lf 1008923970718318616) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1777753) (lf 1004403882979688484) (lf 1777753) (lf 1777753)) (node (lf 8121147495) (lf 747678908983590932) (lf 8121147495) (lf 8121147495))) (node (node (lf 46731190542357) (lf 1135014318951071772) (lf 46731190542357) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 109963242962996) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 53332555767885) (lf 13288333382) (lf 53332555767885) (lf 53332555767885)) (node (lf 909407) (lf 7748461263454904713252) (lf 909407) (lf 909407))) (node (node (lf 86322065875085) (lf 1008916278633300040) (lf 86322065875085) (lf 86322065875085)) (node (lf 7896134315035445444742) (lf 136355548954736) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1990887) (lf 91268592222216) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 11140923430) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13355835527) (lf 3211609) (lf 129749620686908) (lf 13355835527)) (node (lf 3825524745) (lf 927827290380009496) (lf 3825524745) (lf 3825524745)) (node (lf 8781650092016033906830) (lf 9150666047623862812768) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7449731119) (lf 97865930522636) (lf 7449731119) (lf 7449731119))) (node (node (lf 5301723143) (lf 878304191582781456) (lf 5301723143) (lf 5301723143)) (node (lf 101716973740197) (lf 117658213859356) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526426865689) (lf 1004411579695415334) (lf 66526426865689) (lf 66526426865689)) (node (lf 13872528070710259417176) (lf 81370840268820) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 98966516703364) (lf 688195) (lf 98966516703364) (lf 98966516703364)) (node (lf 11658900734477227950108) (lf 136351656640566) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 139103053766861) (lf 15838576735) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067569) (lf 8117450188125295378468) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 1080977173353726030) (lf 221207) (lf 221207)) (node (lf 12101532535098123534344) (lf 981883680853753908) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1941733) (lf 101164197019656) (lf 1941733) (lf 1941733)) (node (lf 3522857) (lf 882798992432857130) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204357) (lf 3244349) (lf 120958225186866) (lf 1204357)) (node (lf 2214830097) (lf 1117015863829921888) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 963880277192114248) (lf 113813212455051) (lf 113813212455051)) (node (lf 7584161893) (lf 111059801817096) (lf 7584161893) (lf 7584161893))) (node (node (lf 109960827576452) (lf 3309923) (lf 990899677141106756) (lf 109960827576452)) (node (lf 25841409253391) (lf 16912449560) (lf 25841409253391) (lf 25841409253391)) (node (lf 48933972369429) (lf 1004392886252634124) (lf 48933972369429) (lf 48933972369429)) (node (lf 140753663541484) (lf 115458116829196) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1224996691971768328) (lf 112163272884248) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135802102669479) (lf 8265060165114212745244) (lf 135802102669479) (lf 135802102669479)) (node (lf 104576584825608357357961290) (lf 1004421476105519154) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 16980599019) (lf 972858890352525332) (lf 16980599019) (lf 16980599019))) (node (node (lf 84628054252200188107210772) (lf 963877534318641198) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 55531042086981) (lf 117661435084876) (lf 55531042086981) (lf 55531042086981)) (node (lf 1843297) (lf 6789068426640514777096) (lf 1843297) (lf 1843297)) (node (lf 3285391) (lf 8707854084876131860516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483101701) (lf 3424585) (lf 882806689014251576) (lf 2483101701)) (node (lf 1368227) (lf 98965710602256) (lf 1368227) (lf 1368227)) (node (lf 51132458639373) (lf 1117004865827668044) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943819) (lf 6051198665889813790732) (lf 16040943819) (lf 16040943819))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 120960372670546) (lf 7453250302387237781643)) (node (lf 1433745) (lf 927853678659469336) (lf 1433745) (lf 1433745)) (node (lf 119311441748167) (lf 1004403881905946644) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980533429) (lf 90169885884436) (lf 16980533429) (lf 16980533429))) (node (node (lf 12013723795) (lf 900827138327379996) (lf 12013723795) (lf 12013723795)) (node (lf 8120639541) (lf 9298167905236374257692) (lf 8120639541) (lf 8120639541)) (node (lf 9224371956933029609626) (lf 122609640030268) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17249050861) (lf 93469494558756) (lf 17249050861) (lf 17249050861))) (node (node (lf 14698111115) (lf 1135014320695902262) (lf 14698111115) (lf 14698111115)) (node (lf 98530627489893313900199942) (lf 16643981396) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 876647) (lf 90169080578056) (lf 876647) (lf 876647)) (node (lf 3277077) (lf 11140562982) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3293523) (lf 107759119401020) (lf 13221666949)) (node (lf 100617059360903) (lf 7527109330774125920272) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472097464460) (lf 1008923970718318676) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132507057823949) (lf 90169349013516) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 702640716170477700) (lf 3408255) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 8929061901273685835922) (lf 1080987063388209176) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106603545) (lf 1004413778584485924) (lf 48934106603545) (lf 48934106603545)) (node (lf 16712130803) (lf 765693307493105684) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980732527781374738436) (lf 12215148598) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001260109979) (lf 117659824472116) (lf 138001260109979) (lf 138001260109979)) (node (lf 53332555702301) (lf 1004423676470984774) (lf 53332555702301) (lf 53332555702301)) (node (lf 2105591) (lf 8707691955289546227748) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682645) (lf 1117002671837872200) (lf 121506840682645) (lf 121506840682645)) (node (lf 1646665) (lf 9298077843139431333934) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 8707610875103090622472) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 8117540261217354580006) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7305658333200028598407) (lf 3440987) (lf 891820485338775620) (lf 7305658333200028598407)) (node (lf 7046897701) (lf 1008892084880637976) (lf 7046897701) (lf 7046897701)) (node (lf 63228026200147) (lf 1004392885984198664) (lf 63228026200147) (lf 63228026200147)) (node (lf 16175194287) (lf 7969822179145682452492) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745239183) (lf 107212048072720) (lf 11745239183) (lf 11745239183)) (node (lf 12148170917) (lf 136349911810076) (lf 12148170917) (lf 12148170917)) (node (lf 66526426767385) (lf 1004418176765280294) (lf 66526426767385) (lf 66526426767385)) (node (lf 13872528070709319761976) (lf 7969876226739257507860) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 5838921751) (lf 14631067738) (lf 5838921751) (lf 5838921751)) (node (lf 516151) (lf 113262180548666) (lf 516151) (lf 516151)) (node (lf 123709890863261) (lf 115455701016658) (lf 123709890863261) (lf 123709890863261)) (node (lf 8657969249) (lf 8117459195324550135844) (lf 8657969249) (lf 8657969249))) (node (node (lf 516119) (lf 119857706909780) (lf 516119) (lf 516119)) (node (lf 119310502125705) (lf 8265105214304626065460) (lf 119310502125705) (lf 119310502125705)) (node (lf 1876133) (lf 828737105206640648) (lf 1876133) (lf 1876133)) (node (lf 3326251) (lf 11409358890) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204359) (lf 3547567) (lf 945853785262669874) (lf 1204359)) (node (lf 6509830161) (lf 702640708586242064) (lf 6509830161) (lf 6509830161)) (node (lf 8043708269824413548682) (lf 8265105225299742343240) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8121032777) (lf 120955406614536) (lf 8121032777) (lf 8121032777))) (node (node (lf 2885787659) (lf 3178861) (lf 13288407110) (lf 2885787659)) (node (lf 11142328850567594852366) (lf 98961684070424) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133264076869) (lf 122604942229516) (lf 51133264076869) (lf 51133264076869)) (node (lf 7718199347) (lf 129751768203276) (lf 7718199347) (lf 7718199347))) (node (node (lf 10805715085) (lf 117660831105048) (lf 10805715085) (lf 10805715085)) (node (lf 828762948696850582) (lf 8043708243428550230044) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 121510733439179) (lf 1004413779926663224) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846315707) (lf 6567788577942053109796) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 837769597188259894) (lf 1269787) (lf 1269787)) (node (lf 97926681115941660810297348) (lf 136353133035596) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12987084341976450695200) (lf 7748299118475156291592) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3482023) (lf 93469628776486) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630618117) (lf 3293515) (lf 12348883000) (lf 4630618117)) (node (lf 3557072901) (lf 112159850332176) (lf 3557072901) (lf 3557072901)) (node (lf 130305886871749) (lf 8855419052257054507084) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 7231790286609372577804) (lf 15772246187) (lf 15772246187))) (node (node (lf 9887580933094851559428) (lf 3473785) (lf 14496366680) (lf 9887580933094851559428)) (node (lf 16107552912) (lf 981897974504865816) (lf 16107552912) (lf 16107552912)) (node (lf 119311441649815) (lf 9932890132) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980418741) (lf 738671709728833556) (lf 16980418741) (lf 16980418741))) (node (node (lf 14161436819) (lf 107212853379100) (lf 14161436819) (lf 14161436819)) (node (lf 136901614297269) (lf 113261375242286) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555817037) (lf 1004413780731969604) (lf 53332555817037) (lf 53332555817037)) (node (lf 1153060609606910172) (lf 97867541135396) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 15944730714125) (lf 981891933633462330) (lf 15944730714125) (lf 15944730714125)) (node (lf 118211393167559) (lf 136353804124246) (lf 118211393167559) (lf 118211393167559)) (node (lf 942187) (lf 738665112659066888) (lf 942187) (lf 942187)) (node (lf 3408153) (lf 107763280150566) (lf 3408153) (lf 3408153)))) (node (node (node (lf 2617319431) (lf 3424597) (lf 14496235580) (lf 2617319431)) (node (lf 819750800901554310) (lf 8265060158517142978576) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339945998) (lf 1080983764853276756) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1135039063399416036) (lf 747674507984289804) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 918820095354028164) (lf 3539327) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 31339638579221) (lf 95667980976156) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882121) (lf 945846088077295652) (lf 66526426882121) (lf 66526426882121)) (node (lf 16577880279) (lf 8707664924895688933396) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840616371656237060) (lf 13423108168) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 137451504287898) (lf 136351522422836) (lf 137451504287898) (lf 137451504287898)) (node (lf 68725718556701) (lf 14093639762) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056431) (lf 972867685371576356) (lf 2056431) (lf 2056431))) (node (node (lf 8117288054694580748428) (lf 981896882039767116) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 57730333745223) (lf 7600959377255090946100) (lf 57730333745223) (lf 57730333745223)) (node (lf 1597603) (lf 765686710423339016) (lf 1597603) (lf 1597603)) (node (lf 3195173) (lf 1062940778773151782) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1140924421) (lf 3244381) (lf 8117477227315245695044) (lf 1140924421)) (node (lf 1333122668064718856) (lf 12080021528) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 102158438002440724053245970) (lf 1004403881100640264) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16040911023) (lf 972854491232043020) (lf 16040911023) (lf 16040911023))) (node (node (lf 11745222791) (lf 1080971122617221136) (lf 11745222791) (lf 11745222791)) (node (lf 12416622741) (lf 810733700471226396) (lf 12416622741) (lf 12416622741)) (node (lf 123709622509769) (lf 1062972118746890278) (lf 123709622509769) (lf 123709622509769)) (node (lf 17249018073) (lf 108861583835156) (lf 17249018073) (lf 17249018073))) (node (node (lf 14429642887) (lf 16107462768) (lf 14429642887) (lf 14429642887)) (node (lf 17181376672) (lf 136351925076026) (lf 17181376672) (lf 17181376672)) (node (lf 1008927827197264028) (lf 6567671468958578475016) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 2105597) (lf 8707773020082839044132) (lf 2105597) (lf 2105597))) (node (node (lf 1319063) (lf 131954482479188) (lf 1319063) (lf 1319063)) (node (lf 110514207752328) (lf 7600977392753112088630) (lf 110514207752328) (lf 110514207752328)) (node (lf 7047274567) (lf 74773770502152) (lf 7047274567) (lf 7047274567)) (node (lf 3506479) (lf 7748461271151486107698) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3359031) (lf 97863514685490) (lf 155653)) (node (lf 1826971) (lf 1080981571400237142) (lf 1826971) (lf 1826971)) (node (lf 50033081294923) (lf 7527172404258653405242) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577781959) (lf 7969876220142187741192) (lf 16577781959) (lf 16577781959))) (node (node (lf 110510650499207) (lf 3440993) (lf 13154189380) (lf 110510650499207)) (node (lf 10994736881380117200906) (lf 13825064984) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1089990970954113218) (lf 14966390792) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13577380161132323242088) (lf 8117450174931155845132) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9346855575561) (lf 1597464) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633258023) (lf 7600959364060951412764) (lf 65424633258023) (lf 65424633258023)) (node (lf 123159866687688) (lf 122607492366386) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056315) (lf 118757188632596) (lf 2056315) (lf 2056315))) (node (node (lf 31338296188949) (lf 16913031292) (lf 31338296188949) (lf 31338296188949)) (node (lf 680003) (lf 119860189937736) (lf 680003) (lf 680003)) (node (lf 778331) (lf 76974940848136) (lf 778331) (lf 778331)) (node (lf 2105585) (lf 129753378816036) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1597579) (lf 3342661) (lf 12348522552) (lf 1597579)) (node (lf 15100813457) (lf 79170474541072) (lf 15100813457) (lf 15100813457)) (node (lf 51132458688581) (lf 8265069198701746569292) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742763) (lf 945830695518486536) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476770955) (lf 3375473) (lf 120959835799626) (lf 11476770955)) (node (lf 11745419407) (lf 1116992771199516696) (lf 11745419407) (lf 11745419407)) (node (lf 12544200349672429617172) (lf 1004418175020449804) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16577880275) (lf 8707854071681992327180) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 136350381572120) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 1080949679992766492) (lf 1515577) (lf 1515577)) (node (lf 138003407855819) (lf 1004423675531460664) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 91270471270436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361555) (lf 107214598209590) (lf 10537361555) (lf 10537361555)) (node (lf 8412634141899923931268) (lf 123159127523406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764448) (lf 6125057697579801018376) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326221) (lf 801732000116785190) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000343173) (lf 3457359) (lf 8707836081472738623544) (lf 10000343173)) (node (lf 125355399856260) (lf 123154966773776) (lf 125355399856260) (lf 125355399856260)) (node (lf 130306960629957) (lf 9298167931624653324364) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788193594314408012) (lf 8707529812508821061644) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 86321394720907) (lf 3391869) (lf 8117540285406610391122) (lf 86321394720907)) (node (lf 102816619602099) (lf 131948912214040) (lf 102816619602099) (lf 102816619602099)) (node (lf 9076798002144061571222) (lf 1004393987374891044) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 138554707312820) (lf 91269397528596) (lf 138554707312820) (lf 138554707312820))) (node (node (lf 46731190509587) (lf 1008913529384468508) (lf 46731190509587) (lf 46731190509587)) (node (lf 33539064487979) (lf 136351119769646) (lf 33539064487979) (lf 33539064487979)) (node (lf 51133398294557) (lf 1004423676336767044) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 828752495416639524) (lf 1007735) (lf 1007735))) (node (node (lf 51131384569869) (lf 927851487487967304) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 131956428636256) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876163) (lf 7231871349203642138632) (lf 1876163) (lf 1876163)) (node (lf 3375389) (lf 115459861659686) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 990910671452045372) (lf 11208302727)) (node (lf 3825524773) (lf 10469212184) (lf 3825524773) (lf 3825524773)) (node (lf 999912930287337614) (lf 8265123247394833252438) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1957999) (lf 8707610877302113878028) (lf 1957999) (lf 1957999))) (node (node (lf 3154255887) (lf 13087408144) (lf 3154255887) (lf 3154255887)) (node (lf 33538930286613) (lf 112160655638556) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287332377) (lf 1004400584578973734) (lf 53332287332377) (lf 53332287332377)) (node (lf 9150697582724241866934) (lf 9932603412) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 98966516703378) (lf 13826023502) (lf 98966516703378) (lf 98966516703378)) (node (lf 68723570860061) (lf 117659958689846) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890977997) (lf 14967079004) (lf 123709890977997) (lf 123709890977997)) (node (lf 1153058960071049438) (lf 107763145932836) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 270359) (lf 963883583041880142) (lf 270359) (lf 270359)) (node (lf 57729259970569) (lf 918833285667848244) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315693637) (lf 801715507442368520) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 93465468174378) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522871) (lf 882803390479368242) (lf 77978150488493595035746308)) (node (lf 999887088542466190) (lf 1080983770423492698) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 99740291233316286277107722) (lf 8855355999663247949896) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66528037642343) (lf 108860778528776) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 900799099506311300) (lf 3539297) (lf 945863680867319876) (lf 900799099506311300)) (node (lf 1053944578863022218) (lf 15033171992) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056095482002) (lf 1004423672310235144) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1657395039200706664) (lf 7969903243938975268876) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224988445433233416) (lf 109962102112280) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 101717107957911) (lf 7600977378459460927516) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354476007624) (lf 11946156082) (lf 136354476007624) (lf 136354476007624)) (node (lf 8255332411) (lf 7969939277134040809492) (lf 8255332411) (lf 8255332411))) (node (node (lf 48932092846101) (lf 918841538044854318) (lf 48932092846101) (lf 48932092846101)) (node (lf 1728707) (lf 138551887888456) (lf 1728707) (lf 1728707)) (node (lf 1827035) (lf 8707493781512778776584) (lf 1827035) (lf 1827035)) (node (lf 3219847) (lf 8117540260117842952228) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1089541) (lf 3260743) (lf 107764488110136) (lf 1089541)) (node (lf 352291) (lf 7526974222785304559632) (lf 352291) (lf 352291)) (node (lf 51132458688525) (lf 981896874993287244) (lf 51132458688525) (lf 51132458688525)) (node (lf 16846266603) (lf 990866691792273416) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3482023) (lf 8707854105766852788298) (lf 11476885643)) (node (lf 131403384971431) (lf 963880277192015896) (lf 131403384971431) (lf 131403384971431)) (node (lf 103366625961301253300994070) (lf 1062972117002059788) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16309182643) (lf 738671706776043540) (lf 16309182643) (lf 16309182643))) (node (node (lf 10403094675) (lf 878297595318222876) (lf 10403094675) (lf 10403094675)) (node (lf 8120639543) (lf 8265105201110486532124) (lf 8120639543) (lf 8120639543)) (node (lf 9224371956933029675210) (lf 122609103093820) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599021) (lf 8707610890496253411364) (lf 16980599021) (lf 16980599021))) (node (node (lf 12550627475) (lf 1080971125167358006) (lf 12550627475) (lf 12550627475)) (node (lf 47834058006599) (lf 14630469716) (lf 47834058006599) (lf 47834058006599)) (node (lf 843877) (lf 738665109706276872) (lf 843877) (lf 843877)) (node (lf 3490065) (lf 8117396146029278461990) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11074117765) (lf 3195219) (lf 945863679390810172) (lf 11074117765)) (node (lf 3691372583) (lf 7379508356586416799760) (lf 3691372583) (lf 3691372583)) (node (lf 1062970472097464516) (lf 981897974504915022) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507057873101) (lf 7231862344203410636812) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 112709673787525) (lf 3539325) (lf 112709673787525) (lf 112709673787525)) (node (lf 8929061901273753084066) (lf 1117010363385823256) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 53332287348821) (lf 122606552842276) (lf 53332287348821) (lf 53332287348821)) (node (lf 8121147479) (lf 8707610881700160389140) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801155093) (lf 11678277678) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124558541550600218) (lf 112162266251316) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 68725987057749) (lf 14966898758) (lf 68725987057749) (lf 68725987057749)) (node (lf 909375) (lf 7969822192339821985828) (lf 909375) (lf 909375))) (node (node (lf 121506572230805) (lf 1008916280780783688) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486430125394151096454) (lf 138554572243056) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 7969741112153366380552) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 129753513033766) (lf 3522845) (lf 3522845)))) (node (node (node (lf 11208417415) (lf 3277145) (lf 7453376426261984362564) (lf 11208417415)) (node (lf 7046897703) (lf 85767544340504) (lf 7046897703) (lf 7046897703)) (node (lf 1728595) (lf 122608834625599) (lf 1728595) (lf 1728595)) (node (lf 16175194347) (lf 801717706465624076) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301985295) (lf 900827137522073616) (lf 5301985295) (lf 5301985295)) (node (lf 101716973740181) (lf 119857237147676) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769417) (lf 1004413778718703654) (lf 66526963769417) (lf 66526963769417)) (node (lf 13872528070710259286072) (lf 7453367392674450538516) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 1237015) (lf 1597524) (lf 1237015) (lf 1237015)) (node (lf 11658900734477227950108) (lf 138550679928886) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 121510733389981) (lf 15839518828) (lf 121510733389981) (lf 121510733389981)) (node (lf 8658067553) (lf 882795693897973796) (lf 8658067553) (lf 8658067553))) (node (node (lf 221199) (lf 1117005970372755534) (lf 221199) (lf 221199)) (node (lf 12101532535098123517960) (lf 1008905279020630068) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 15906676933) (lf 7748461248061741924360) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 115460130095146) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3277117) (lf 11946229810) (lf 1335429)) (node (lf 6509830173) (lf 1117015865977405536) (lf 6509830173) (lf 6509830173)) (node (lf 120410282221707) (lf 981894675970031688) (lf 120410282221707) (lf 120410282221707)) (node (lf 66528037642313) (lf 8707773004689676255240) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1138699) (lf 3342691) (lf 8707854102468317904964) (lf 1138699)) (node (lf 61026049810471) (lf 819754091852234776) (lf 61026049810471) (lf 61026049810471)) (node (lf 51132995625029) (lf 1004393985764278284) (lf 51132995625029) (lf 51132995625029)) (node (lf 1990771) (lf 118756651761676) (lf 1990771) (lf 1990771))) (node (node (lf 9731956877) (lf 113262784528408) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 9150503880653881835548) (lf 135802102669463) (lf 135802102669463)) (node (lf 104575551798932480008470554) (lf 122607895019576) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599003) (lf 990873288862040084) (lf 16980599003) (lf 16980599003))) (node (node (lf 84628054252196339615170568) (lf 981891932828155950) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 46734412128261) (lf 119860458373196) (lf 46734412128261) (lf 46734412128261)) (node (lf 12987084341976450695256) (lf 666607515668217864) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 3293443) (lf 1062939679261524004) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630585349) (lf 3162443) (lf 108863999754296) (lf 4630585349)) (node (lf 1400995) (lf 100065222246416) (lf 1400995) (lf 1400995)) (node (lf 59928551661581) (lf 1135019264605585484) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943787) (lf 6124985642184786214924) (lf 16040943787) (lf 16040943787))) (node (node (lf 1155085) (lf 3375481) (lf 14093713490) (lf 1155085)) (node (lf 1974447) (lf 112155823800344) (lf 1974447) (lf 1974447)) (node (lf 135804250415315) (lf 122605479100436) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980582629) (lf 7748371182666264117268) (lf 16980582629) (lf 16980582629))) (node (node (lf 14161207443) (lf 918841536836894748) (lf 14161207443) (lf 14161207443)) (node (lf 66524279119897) (lf 98967723868206) (lf 66524279119897) (lf 66524279119897)) (node (lf 9224371956382669815962) (lf 122610042732604) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050845) (lf 7969759141945038684196) (lf 17249050845) (lf 17249050845))) (node (node (lf 14698373275) (lf 918841538850160698) (lf 14698373275) (lf 14698373275)) (node (lf 98531217785703672605851654) (lf 16912449620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942183) (lf 7748371176069194350600) (lf 942183) (lf 942183)) (node (lf 3293461) (lf 972868784883204134) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13221798021) (lf 3342675) (lf 108858631045180) (lf 13221798021)) (node (lf 127005875364007) (lf 7527172381168909221904) (lf 127005875364007) (lf 127005875364007)) (node (lf 8707854107422429315212) (lf 1080981565829988436) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 7969732107153134878732) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 7526974222789667537028) (lf 3441023) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 1117015860944044056) (lf 1482805) (lf 1482805)) (node (lf 53332287348809) (lf 11006369828) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130791) (lf 97866467393556) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371656237074) (lf 13087719478) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 138001260044443) (lf 119858847760436) (lf 138001260044443) (lf 138001260044443)) (node (lf 68725987057693) (lf 1062972120894373958) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 882795691481989156) (lf 2105583) (lf 2105583))) (node (node (lf 121506840682637) (lf 927853686511222860) (lf 121506840682637) (lf 121506840682637)) (node (lf 48933166964805) (lf 7379517383576880857140) (lf 48933166964805) (lf 48933166964805)) (node (lf 1925283) (lf 7231889363602151653384) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 972868785957175334) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1122313) (lf 3473755) (lf 111063828348996) (lf 1122313)) (node (lf 7046733833) (lf 1080949679992307736) (lf 7046733833) (lf 7046733833)) (node (lf 50033618214931) (lf 747672311309844488) (lf 50033618214931) (lf 50033618214931)) (node (lf 16040943823) (lf 8117396131735627300876) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892722831) (lf 963877532305375248) (lf 13892722831) (lf 13892722831)) (node (lf 12148170901) (lf 138548935098396) (lf 12148170901) (lf 12148170901)) (node (lf 103972048137830297584173128) (lf 1004421475300212774) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16712130777) (lf 8117450179329202356244) (lf 16712130777) (lf 16712130777))) (node (node (lf 12282159251) (lf 14631329882) (lf 12282159251) (lf 12282159251)) (node (lf 516143) (lf 12482936890) (lf 516143) (lf 516143)) (node (lf 139103322218653) (lf 5460866824533992112136) (lf 139103322218653) (lf 139103322218653)) (node (lf 17249050873) (lf 111061680865316) (lf 17249050873) (lf 17249050873))) (node (node (lf 778255) (lf 119859854393428) (lf 778255) (lf 778255)) (node (lf 119310502109321) (lf 8855401024664405458996) (lf 119310502109321) (lf 119310502109321)) (node (lf 15369543845) (lf 9127297032) (lf 15369543845) (lf 15369543845)) (node (lf 3359023) (lf 129753781469226) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1335431) (lf 3178821) (lf 8117540267814424346674) (lf 1335431)) (node (lf 10805813393) (lf 9663873040) (lf 10805813393) (lf 10805813393)) (node (lf 8634004080183119200394) (lf 9150548940839411433544) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 108807751488355205487820872) (lf 9127657480) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 5033271307) (lf 3244397) (lf 972886378143219782) (lf 5033271307)) (node (lf 11142328850567594819598) (lf 963869282075574296) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076821) (lf 1004410478438940684) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023667) (lf 945832894541742092) (lf 2023667) (lf 2023667))) (node (node (lf 10805715081) (lf 119859854393368) (lf 10805715081) (lf 10805715081)) (node (lf 1107986675685277862) (lf 8265069172313467502620) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 138003542139091) (lf 12348809272) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846250203) (lf 747687702123823140) (lf 16846250203) (lf 16846250203))) (node (node (lf 3959660571) (lf 878304194132918326) (lf 3959660571) (lf 3959660571)) (node (lf 97926681115943859833552900) (lf 138552156323916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12987084341976450662432) (lf 7969660047360073564168) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3383707) (lf 765703203097755686) (lf 3383707) (lf 3383707)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 129754720993336) (lf 2483200005)) (node (lf 6778429477) (lf 113259361976336) (lf 6778429477) (lf 6778429477)) (node (lf 112713566560397) (lf 9150566957436944203852) (lf 112713566560397) (lf 112713566560397)) (node (lf 1941613) (lf 7453151215494289850380) (lf 1941613) (lf 1941613))) (node (node (lf 9887797105876965343236) (lf 3506553) (lf 129756868477016) (lf 9887797105876965343236)) (node (lf 1466419) (lf 1008919572671741976) (lf 1466419) (lf 1466419)) (node (lf 135804250415255) (lf 14966489108) (lf 135804250415255) (lf 135804250415255)) (node (lf 138555110080740) (lf 8707601874500905631764) (lf 138555110080740) (lf 138555110080740))) (node (node (lf 7748434236364146507923) (lf 963877533110681628) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 11677630510) (lf 16711622839) (lf 16711622839)) (node (lf 68725987057755) (lf 13154115652) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056891) (lf 7748434241857140441124) (lf 1056891) (lf 1056891))) (node (node (lf 33537051025421) (lf 1008913531397734458) (lf 33537051025421) (lf 33537051025421)) (node (lf 127007486189767) (lf 123159932829786) (lf 127007486189767) (lf 127007486189767)) (node (lf 106994141370981130044981282) (lf 8707601867903835865096) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3424537) (lf 8117450189224807006246) (lf 3424537) (lf 3424537)))) (node (node (node (lf 4764803079) (lf 3539285) (lf 14764703804) (lf 4764803079)) (node (lf 1035927981531652258) (lf 8855355968876922372112) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322920488879339913230) (lf 1135026961187029076) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1080994218402152652) (lf 7231871351402665394188) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 918820095555379332) (lf 117660831105059) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33538661834789) (lf 98966515908636) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106505241) (lf 1004418176631062564) (lf 48934106505241) (lf 48934106505241)) (node (lf 16577880247) (lf 828743699323617300) (lf 16577880247) (lf 16577880247))) (node (node (lf 99516339626131) (lf 13423370312) (lf 99516339626131) (lf 99516339626131)) (node (lf 137451504222362) (lf 102266795671606) (lf 137451504222362) (lf 137451504222362)) (node (lf 68725718491165) (lf 14966997074) (lf 68725718491165) (lf 68725718491165)) (node (lf 2056415) (lf 990882084149493796) (lf 2056415) (lf 2056415))) (node (node (lf 990879889489084564) (lf 1008918479804039244) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 48933166964745) (lf 900818887158333492) (lf 48933166964745) (lf 48933166964745)) (node (lf 8929278100447367282850) (lf 97865662087176) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227941) (lf 801734199140040746) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1677860873) (lf 3277149) (lf 8707773037675025088580) (lf 1677860873)) (node (lf 1400875) (lf 12214255640) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 122604673794056) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040714415) (lf 76972793757708) (lf 16040714415) (lf 16040714415))) (node (node (lf 13892706439) (lf 107212852920344) (lf 13892706439) (lf 13892706439)) (node (lf 12148056213) (lf 8043591149838238384156) (lf 12148056213) (lf 12148056213)) (node (lf 136904298930391) (lf 11409285162) (lf 136904298930391) (lf 136904298930391)) (node (lf 17249018041) (lf 111060607123476) (lf 17249018041) (lf 17249018041))) (node (node (lf 14429905047) (lf 16107724912) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 112163608428616) (lf 1597507) (lf 1597507)) (node (lf 1135030266232520860) (lf 6789032397843495747592) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 17249018097) (lf 115459727441956) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319055) (lf 136352529055828) (lf 1319055) (lf 1319055)) (node (lf 972888033719779464) (lf 7896125297933001785398) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7047274535) (lf 7305793433487435923464) (lf 7047274535) (lf 7047274535)) (node (lf 3162419) (lf 8117396152626348228658) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 90119) (lf 3424567) (lf 1062947375842558002) (lf 90119)) (node (lf 1237135) (lf 1117010368419266646) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 8265105217603160948794) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781927) (lf 8117450172732132589576) (lf 16577781927) (lf 16577781927))) (node (node (lf 110510650499205) (lf 3473761) (lf 129755526299716) (lf 110510650499205)) (node (lf 837765199679471754) (lf 688152) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 981902380672499858) (lf 945830694914506760) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1657386792662171752) (lf 882782499758440460) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 18143082815497) (lf 107214597963800) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 900805693018800156) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136354476007638) (lf 1004410480989077554) (lf 136354476007638) (lf 136354476007638)) (node (lf 8389615707) (lf 120956211920916) (lf 8389615707) (lf 8389615707))) (node (node (lf 48930482233365) (lf 878301994572759086) (lf 48930482233365) (lf 48930482233365)) (node (lf 1614019) (lf 123158724870216) (lf 1614019) (lf 1614019)) (node (lf 778327) (lf 7969624018563054534664) (lf 778327) (lf 778327)) (node (lf 2105569) (lf 7969939285930133831716) (lf 2105569) (lf 2105569)))) (node (node (node (lf 1335443) (lf 3162439) (lf 972878680487854136) (lf 1335443)) (node (lf 1843361) (lf 1008885487810838544) (lf 1843361) (lf 1843361)) (node (lf 59928551710789) (lf 8855365009061525962828) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255266891) (lf 8117540244724680163336) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624254603) (lf 3408241) (lf 13556842570) (lf 13624254603)) (node (lf 16040452263) (lf 963872580610506776) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 1004421473555382284) (lf 1761367) (lf 1761367)) (node (lf 16577880243) (lf 1062926485121990668) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 136352529055768) (lf 5570207763) (lf 5570207763)) (node (lf 3825655861) (lf 1116978477548601372) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 101162049855544) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227553884) (lf 7748380198661611896868) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 10537361547) (lf 963877534855512118) (lf 10537361547) (lf 10537361547)) (node (lf 1026930679425286276) (lf 131955220676686) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9445746397716005191840) (lf 6272631650169745866760) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3375377) (lf 7231952430489609371686) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11074084997) (lf 3490127) (lf 990893080071340088) (lf 11074084997)) (node (lf 1026919682161262724) (lf 131951059927056) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 121509793800333) (lf 9150666036628746534988) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944845590604) (lf 6125057699778824273932) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 112709673787531) (lf 3416479) (lf 990907373722501202) (lf 112709673787531)) (node (lf 100617462112403) (lf 136347495596056) (lf 100617462112403) (lf 100617462112403)) (node (lf 9076798002144061472918) (lf 1004400584444756004) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 138555109966004) (lf 7969741118750436147220) (lf 138555109966004) (lf 138555109966004))) (node (node (lf 15944596496389) (lf 1080971123422527516) (lf 15944596496389) (lf 15944596496389)) (node (lf 67624059232299) (lf 100067638165556) (lf 67624059232299) (lf 67624059232299)) (node (lf 51133398229021) (lf 1062972120760156228) (lf 51133398229021) (lf 51133398229021)) (node (lf 1007727) (lf 7231952429390097743908) (lf 1007727) (lf 1007727))) (node (node (lf 85837127537679366701088780) (lf 109964249694280) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 118211393151111) (lf 136354475212896) (lf 118211393151111) (lf 118211393151111)) (node (lf 1876131) (lf 7305658325498614562824) (lf 1876131) (lf 1876131)) (node (lf 3391773) (lf 118758396592166) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355786375) (lf 3539287) (lf 118754235842620) (lf 13355786375)) (node (lf 2617548809) (lf 810733698323546136) (lf 2617548809) (lf 2617548809)) (node (lf 1071978770998050958) (lf 9150593984532266614870) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 7584211023) (lf 93467883945996) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301739535) (lf 878297594512916496) (lf 5301739535) (lf 5301739535)) (node (lf 31339638464533) (lf 113260167282716) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426865737) (lf 1004403883113906214) (lf 66526426865737) (lf 66526426865737)) (node (lf 2039929) (lf 972858889278554132) (lf 2039929) (lf 2039929))) (node (node (lf 98966046916740) (lf 688163) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570810909) (lf 123157516910646) (lf 68723570810909) (lf 68723570810909)) (node (lf 139103322218715) (lf 852063) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105473) (lf 7748515306650433257508) (lf 2105473) (lf 2105473))) (node (node (lf 270351) (lf 981897981551394894) (lf 270351) (lf 270351)) (node (lf 57730333745161) (lf 927840484922605620) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693605) (lf 8707664918298619166728) (lf 7315693605) (lf 7315693605)) (node (lf 3424553) (lf 107763548586026) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 111062620389426) (lf 1106053)) (node (lf 1318945) (lf 1135026965952036954) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 9150503904843137646664) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584161895) (lf 7969885227341442498568) (lf 7584161895) (lf 7584161895))) (node (node (lf 109960357789828) (lf 3162467) (lf 8117540277710028996676) (lf 109960357789828)) (node (lf 8633913991695749628042) (lf 16107044888) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51133264076883) (lf 74773770788872) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194349) (lf 8117477196528920117260) (lf 16175194349) (lf 16175194349))) (node (node (lf 1224996691971784716) (lf 109964249595928) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135802102669491) (lf 918820091528314908) (lf 135802102669491) (lf 135802102669491)) (node (lf 1794139) (lf 14966734898) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 8117513229723985657876) (lf 8255135803) (lf 8255135803))) (node (node (lf 84626873552489231146975240) (lf 927848737299611694) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1613893) (lf 113263388508236) (lf 1613893) (lf 1613893)) (node (lf 1827031) (lf 6051198663690790535176) (lf 1827031) (lf 1827031)) (node (lf 3227907) (lf 972867686445547556) (lf 3227907) (lf 3227907)))) (node (node (node (lf 872488965) (lf 3293511) (lf 7969876246530466807864) (lf 872488965)) (node (lf 417827) (lf 702640712344371216) (lf 417827) (lf 417827)) (node (lf 59928551710733) (lf 1008918473160163404) (lf 59928551710733) (lf 59928551710733)) (node (lf 15906726091) (lf 8707854069482969071624) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624369291) (lf 3506545) (lf 1062960569982451786) (lf 13624369291)) (node (lf 131403384971407) (lf 1008916274136809496) (lf 131403384971407) (lf 131403384971407)) (node (lf 103367511432038939215151126) (lf 1004392886789505044) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980582643) (lf 7231862348601457147924) (lf 16980582643) (lf 16980582643))) (node (node (lf 12013707411) (lf 878300893853155356) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 8265123215508996046876) (lf 66524279136281) (lf 66524279136281)) (node (lf 8191345281055680184474) (lf 778300) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599005) (lf 765702100633337892) (lf 16980599005) (lf 16980599005))) (node (node (lf 14698111123) (lf 1116992774085738550) (lf 14698111123) (lf 14698111123)) (node (lf 47834057990151) (lf 15033172052) (lf 47834057990151) (lf 47834057990151)) (node (lf 876645) (lf 7231862342004387381256) (lf 876645) (lf 876645)) (node (lf 3522833) (lf 882796790993616934) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13221601413) (lf 3227987) (lf 972885277557686332) (lf 13221601413)) (node (lf 3691307015) (lf 810727103401459728) (lf 3691307015) (lf 3691307015)) (node (lf 990904631520952460) (lf 8265123242996786741326) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127639757) (lf 7305649320498383061004) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 112710479126669) (lf 3359103) (lf 112710479126669) (lf 112710479126669)) (node (lf 8929043885775664726162) (lf 1008926169741606936) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106603593) (lf 1004410480049553444) (lf 48934106603593) (lf 48934106603593)) (node (lf 8121147447) (lf 6567806583544469602324) (lf 8121147447) (lf 8121147447))) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816351084699) (lf 113261777895476) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555767837) (lf 1004418178912763974) (lf 53332555767837) (lf 53332555767837)) (node (lf 115457138689183988937637950) (lf 8117396144929766834212) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 121506572230797) (lf 1080973874818842696) (lf 121506572230797) (lf 121506572230797)) (node (lf 8486466154191170060422) (lf 138555109113976) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 8117315064743311228936) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 7969939287029645459494) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13355901063) (lf 3359067) (lf 108864805060676) (lf 13355901063)) (node (lf 7046750217) (lf 963856087935844376) (lf 7046750217) (lf 7046750217)) (node (lf 50033618231379) (lf 1004379691844468744) (lf 50033618231379) (lf 50033618231379)) (node (lf 16175194343) (lf 828739301277106188) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731956875) (lf 918841536031588368) (lf 9731956875) (lf 9731956875)) (node (lf 12416622771) (lf 123155772080156) (lf 12416622771) (lf 12416622771)) (node (lf 53332287234073) (lf 11140849702) (lf 53332287234073) (lf 53332287234073)) (node (lf 13872496543862660726840) (lf 107762072190996) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 3691192343) (lf 14362632278) (lf 3691192343) (lf 3691192343)) (node (lf 1423205656064065564) (lf 109963645616186) (lf 1423205656064065564) (lf 1423205656064065564)) (node (lf 139103053766813) (lf 972892974609006674) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 8707745998485074772004) (lf 8658034801) (lf 8658034801))) (node (node (lf 516123) (lf 1135020368882270286) (lf 516123) (lf 516123)) (node (lf 119310502125765) (lf 1080962874132299828) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676901) (lf 7969822176946659196936) (lf 15906676901) (lf 15906676901)) (node (lf 3244331) (lf 118758665027626) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597573) (lf 3326269) (lf 129754318340146) (lf 1597573)) (node (lf 2214797329) (lf 1117024662070427760) (lf 2214797329) (lf 2214797329)) (node (lf 129206375243915) (lf 1008916274136907848) (lf 129206375243915) (lf 129206375243915)) (node (lf 8121098345) (lf 115457848393736) (lf 8121098345) (lf 8121098345))) (node (node (lf 1006739467) (lf 3178857) (lf 1062957271447568452) (lf 1006739467)) (node (lf 61026049810447) (lf 900818886352863256) (lf 61026049810447) (lf 61026049810447)) (node (lf 51132995624981) (lf 1004400582834143244) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986896979) (lf 120955675049996) (lf 7986896979) (lf 7986896979))) (node (node (lf 9731956873) (lf 13086916632) (lf 9731956873) (lf 9731956873)) (node (lf 100617327796375) (lf 9298077833243826683932) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 1004410481391730744) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980598971) (lf 1062930883168501780) (lf 16980598971) (lf 16980598971))) (node (node (lf 84628054252200188107210760) (lf 1008913530592428078) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 97926681115943860034904130) (lf 123158993305676) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 12986944728738600517664) (lf 7231790284410349322248) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3318163) (lf 765703200144965670) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409392645) (lf 3195211) (lf 118759604551736) (lf 1409392645)) (node (lf 1466531) (lf 102264245534736) (lf 1466531) (lf 1466531)) (node (lf 59929625468941) (lf 8265105227498765598796) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846250187) (lf 6567707499954620760076) (lf 16846250187) (lf 16846250187))) (node (node (lf 15944059559941) (lf 3424633) (lf 129756465823826) (lf 15944059559941)) (node (lf 16174669969) (lf 1080976068271767576) (lf 16174669969) (lf 16174669969)) (node (lf 119311441748119) (lf 1004410478975811604) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980582581) (lf 7969732111551181389844) (lf 16980582581) (lf 16980582581))) (node (node (lf 12013756563) (lf 927848736091652124) (lf 12013756563) (lf 12013756563)) (node (lf 8120639513) (lf 109962840309806) (lf 8120639513) (lf 8120639513)) (node (lf 1810525) (lf 122610311200828) (lf 1810525) (lf 1810525)) (node (lf 141304224653533) (lf 765702103586127908) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 8043618171440365453450) (lf 107214866645050) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821732469624815622) (lf 123159664394326) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 843843) (lf 7969732104954111623176) (lf 843843) (lf 843843)) (node (lf 3326229) (lf 91266444918822) (lf 3326229) (lf 3326229)))) (node (node (node (lf 7231862348606289805445) (lf 3375445) (lf 13556596796) (lf 7231862348606289805445)) (node (lf 127005338427527) (lf 900799095949033488) (lf 127005338427527) (lf 127005338427527)) (node (lf 1062970472097415308) (lf 1117010363385823316) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 139104127590605) (lf 738667311682322444) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 918813498284261508) (lf 3473791) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 33538930286643) (lf 1135030259721961496) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526963769431) (lf 11006631972) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130775) (lf 7969795161945964691476) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840614172431630340) (lf 12483584058) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 102816283967642) (lf 123157382692916) (lf 102816283967642) (lf 102816283967642)) (node (lf 68725718556749) (lf 13556768842) (lf 68725718556749) (lf 68725718556749)) (node (lf 2105567) (lf 891802890870947876) (lf 2105567) (lf 2105567))) (node (node (lf 121506572181645) (lf 112163272949836) (lf 121506572181645) (lf 121506572181645)) (node (lf 57729259987013) (lf 819754093865517108) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990851) (lf 93467615510536) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 8707836071577133973542) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1140924423) (lf 3490139) (lf 7748542345840383574084) (lf 1140924423)) (node (lf 7046897673) (lf 1134992876326060056) (lf 7046897673) (lf 7046897673)) (node (lf 102158438020456222141603906) (lf 1004393985495842824) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16040943791) (lf 828739304229896204) (lf 16040943791) (lf 16040943791))) (node (node (lf 11745222795) (lf 981891930814890000) (lf 11745222795) (lf 11745222795)) (node (lf 101716973625493) (lf 6715425576528734748700) (lf 101716973625493) (lf 101716973625493)) (node (lf 103971162662587912732344344) (lf 1004423674323501094) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16712130745) (lf 882786897804951572) (lf 16712130745) (lf 16712130745))) (node (node (lf 14429642899) (lf 15033720928) (lf 14429642899) (lf 14429642899)) (node (lf 1515681) (lf 123157785346106) (lf 1515681) (lf 1515681)) (node (lf 139103053652125) (lf 6051162634893771505672) (lf 139103053652125) (lf 139103053652125)) (node (lf 17249050865) (lf 7969903257133114802212) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 123156241842260) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118760746303684) (lf 8855446060660679245876) (lf 118760746303684) (lf 118760746303684)) (node (lf 1892455) (lf 972852292208787464) (lf 1892455) (lf 1892455)) (node (lf 3440943) (lf 945849387216158762) (lf 3440943) (lf 3440943))))) (node (node (node (node (lf 1597575) (lf 3195205) (lf 972875383026942002) (lf 1597575)) (node (lf 1319069) (lf 810727101253746704) (lf 1319069) (lf 1319069)) (node (lf 8634058123378647646346) (lf 8265123239698251857992) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1925227) (lf 129751499767816) (lf 1925227) (lf 1925227))) (node (node (lf 5033517067) (lf 3309933) (lf 990900776652734534) (lf 5033517067)) (node (lf 11745452199) (lf 1008905279020367896) (lf 11745452199) (lf 11745452199)) (node (lf 48933972254741) (lf 1004411577950584844) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056435) (lf 8117540246923703418892) (lf 2056435) (lf 2056435))) (node (node (lf 720655664502898824) (lf 123156241842200) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1107986675685277846) (lf 963856087936303132) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 121510733439131) (lf 14966784056) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846119099) (lf 7231871364596804927524) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 900827140072210486) (lf 6107144219) (lf 6107144219)) (node (lf 112713432342661) (lf 13825114190) (lf 112713432342661) (lf 112713432342661)) (node (lf 141302345474265) (lf 8117233999950018412552) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178765) (lf 801731997163995174) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3359055) (lf 8117513249515194957880) (lf 4630683653)) (node (lf 10773348927598900822020) (lf 9664364560) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130306960629963) (lf 9298140910026889052236) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 81373255860236) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797112474236461066) (lf 3539321) (lf 14764802140) (lf 9887797112474236461066)) (node (lf 32439284441139) (lf 117653516222488) (lf 32439284441139) (lf 32439284441139)) (node (lf 135804116164807) (lf 945837291984273428) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461781422260) (lf 6567788569145960087572) (lf 1135043461781422260) (lf 1135043461781422260))) (node (node (lf 1220629) (lf 981874339434151964) (lf 1220629) (lf 1220629)) (node (lf 16711622837) (lf 117659421818926) (lf 16711622837) (lf 16711622837)) (node (lf 53332555816989) (lf 14966882372) (lf 53332555816989) (lf 53332555816989)) (node (lf 1056887) (lf 7969795170742057713700) (lf 1056887) (lf 1056887))) (node (node (lf 33537050976269) (lf 1080971125435793466) (lf 33537050976269) (lf 33537050976269)) (node (lf 113812943986823) (lf 131956025983066) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892581) (lf 6272640657369000624136) (lf 1892581) (lf 1892581)) (node (lf 3473689) (lf 882796793409601574) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4765048839) (lf 3359063) (lf 852028) (lf 4765048839)) (node (lf 1035923583015338118) (lf 9150503874056812068880) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 1117015860944044116) (lf 131405532717255) (lf 131405532717255)) (node (lf 1135039063399416012) (lf 91268860657676) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 1171471) (lf 107212047581200) (lf 1171471) (lf 1171471)) (node (lf 33538661834773) (lf 100066027552796) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882073) (lf 1004421475165995044) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577781975) (lf 101165002326036) (lf 16577781975) (lf 16577781975))) (node (node (lf 99516339626117) (lf 13691543628) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126002723126591642) (lf 109963377180726) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105180088500219139439820828) (lf 14496292952) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 2023663) (lf 90166933291044) (lf 2023663) (lf 2023663))) (node (node (lf 990879889489084556) (lf 1080976073842098252) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 57729259986953) (lf 8043681235024925491252) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315726437) (lf 7748434226463977652232) (lf 7315726437) (lf 7315726437)) (node (lf 3260709) (lf 101166478721066) (lf 3260709) (lf 3260709)))) (node (node (node (lf 40133852274697) (lf 3318163) (lf 115461874925636) (lf 40133852274697)) (node (lf 58827831894059) (lf 12482723864) (lf 58827831894059) (lf 58827831894059)) (node (lf 102158438020456222074355730) (lf 1004410478170505224) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8855513644349823500462) (lf 7453367388276404027404) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968591) (lf 286744) (lf 13892968591) (lf 13892968591)) (node (lf 828761849185206420) (lf 8264952078723155656732) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 136903762043081) (lf 14966669354) (lf 136903762043081) (lf 136903762043081)) (node (lf 16711884985) (lf 7969903248337021779988) (lf 16711884985) (lf 16711884985))) (node (node (lf 963870385950048390) (lf 16644333688) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 113263120072776) (lf 565315) (lf 565315)) (node (lf 1135030266232406172) (lf 630578718649188360) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 17249018081) (lf 118758262374436) (lf 17249018081) (lf 17249018081))) (node (node (lf 1826977) (lf 138551552344148) (lf 1826977) (lf 1826977)) (node (lf 118760746303624) (lf 8265060179407863906358) (lf 118760746303624) (lf 118760746303624)) (node (lf 6912794663) (lf 7453367386077380771848) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 11945869362) (lf 3227955) (lf 3227955)))))))
set_option maxRecDepth 524288 in
private def p33438 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x722903c1b301de0832902c7710b0e4804237886f10e22344463888110c246840f284aea4071dc4271854f1b2a085444681c90f9b206c3e6520183461c3c2378516a3ff1c5c1ac4fb5a38e3d9c75784971ed516762c1859c874f01241d34ec79d8e3ed40df8e60a3fb13ac27184d1159547ee337866d0bb947e60d2802aa3ef160c3b891a10dd637e644288b7917222da6cac583042a153c2cc4d7f9afe36540e181c51ae936566cf81bf1b1135fe6ca8d7f038237e28fac06523e7011404451a98bea46a28f8c37f007e055c8d5839a89131ab409d8488a3df067c2378514a3db0e2c31d85dca3d7173400f8260a24f013c89351e9808e019404447f390321fca1d4c4390751479e02a83a8a3cb04c424551e3802e007c04451e1a3a6475a8efc04502c6477600d8088a3b7163c2c58506a3b31d54315873aa3af019413051d58b1a163c24251d38c0e180c3b242c1845e0b028e8c493093238128e7cbbb08de2f028e6c38d026212228e5c71706b5418e82683f520c547268e48e230926389a8e4c49d092e38828e3d1c71d6a125475c51c7894212647c451c58c4a08b489e51c38ef60dea8e0c38d091146fe2f78244a37b011404750fb864205e404747f5a1f61fd28ddc0e5053946e638b835ca36f06a40ef509d8c7602c41464249846217cc1798248a0e346dc747405b8456016c1284ea58cf619dc2ee44f9895213e2747c22d01360a122d5c7830b553a26744909107be41c2744c3e507b2427260dc4f31835308626f84d909ba308273fce7f1d123a142138ea49d1339fc74784251d113a461f285e107353a3e2158e7f9d223a3c2188e7ea36f21443cf51b58eb21d443815095885a10a484a51b3807646b28d8c69f0d460d628d7c22d013e0a128d6c5e50739091e2fa8055048d1ed643f87b48483013412051ab904a1ede40c87b6a353015412251a7886210cc6c651a58b92172c39050e58c1243928d1c14f0391095e3ad825705614686271859888cf162c07a8466a33f1e1c113837aa33b1e1c2d4519b8ef61cea8ccc5830ee6166a8c6c23105fa46328cbc5e70c4a08b404d913b050621443ec5195a2da1dd43b25193871216442c783d0a3171e1c8c55191856202ac07f841ca31f027c14147fd91821ff28c6c051048d462e2c582270b55462607a811ea30f04ec246430786e60c1a8c2c0350731460e1c4806b01fe0f4212fc23300e20a9c12f5181861643928bfd081086242e28bed081086a3a528bdc0a7083545e60d581a7083545de2408c4ca2eb163c331802b034a08328b9c8d10fe945c644187c7918e1f1a8a8c6cf22a145be87d883ea2db1c4c38885dc81bb18cc33f40d981b2004406e516b8466097a8b4c0a70839439611990e4a2cf459c843916120e9459e8b38429084e3a6a8b3d0a9086a3a2a8b2c1ed021d458e38a856f0e752cfe52082b3167d458621784271d01457e334868aa2bb19a4126829ca20b164407f9104a2b7029c20f5159a2b2421c2198e9aa2b310c421b8e80a2af3f3421a8e5ea2ab3a5c8608435210522264458888a2a70134122515186e60934334829d03e20c228a7c58d0e3e1d928a6c6ad02760b3a0f1c69d0bba1b5436141e183c207e40f1513d8b7a44f4323514b824a05628a4c5ff00be0eda8a3c1190111451638b8764a28722743ee514190be23443dc513f8f16207289ec89b1182223a89dc229007208fa89cc6230c8544de021811901ad44d63128642a267034c0e581d1041944c61cc8647225f208444ec8b3113944ae2e385c105151fb689587eca25b1b8c0be831e906b20d4895c8c1103944a600c80110119449e22383a8a24b1aac38f82d0a2471b8c0be84c4a24308540fb85990f9e2344440511f82b21ece3ef88a30f65447641a88c10f3d446e02783a4a23305c43668197222f1bc488ac7c1111622f2889c37302de1b3c184910d8de2201446888b482d71c54298416582d6004c0b24093814a034a048c093001e0242324c58b0b5519161c5910c8b5f19242d78644a223441c0b0510f8c4610ac323510d8c7602c420e510b814a0a7c145510982c20084883811b01a5441e096812b0419441633e8466a207164433e846a87470e1c1d150e1846e0bd487051018b22119a417c87f105d43fe14f82baa1fb1d3c34588cf21f7234445250f9918220d2413c38707511e2e3c58826a1e70e1c879485191821fb20b4c02102d11e4e3c98850913311141d4478d8f1a2262400c793100120a63c6882885ef08c417b8240a1ef0e1c1d347978f2e1fc287ac647106a230444d50f38be20ea241dc23104811e5e3cb883a848b08c412247e591821f923ffc7ff0fdf22cc3f750f184620922877c11321db221c3d5c8ad0f55198e0bb817b0055197e33185c10cbd43ae0bc8175005543a638a81ab0a61439e0728110a1cb01c4130479d8b1a103c233479b8cd21dcc2c280e50436166c44088870f3a1e6c43787ab11561464087842f0d111b1e05482a1051d1b0636385c30d81438e27284e3099a2b32870c12f0d460b3a86fc1fb0402077a86ec1a70356107a86dc7570eaa0e241c5846aa1b307f410181de9c1f0f5c1f283e11c1d435e23789d8a1ab1d440d4835aa19b013c86650d3809605a2868c49109363c3a867d0cf21a200bc0198e32a1a3433c6c780391ae9433e0188037007a35da866c43d0751) (ReplayFast.packedGroup 6 0x4a5603f84ef02264a4e876859ca52345cc3d3528f8e1e101428c528da1d60c82945c0ed08b94a2638f8534a50f052c0c952858da205cc25852838e1215543b692819106228c39452598cce496293fc04b01a91f1643787c4919b06d429947d18f8e1f423e6c7cd119949f60d18518a4f707b4084527980ca45aa93bc5ef048549d60d58532a4e718241e752718406047a937c2751c3d49b62f3926ba45e450c3235269881e4412933c2210ae616a2932c1b50e3e14ca931c3bb08c949860a581c8a4bf1d7c263468d83221f0c43c46878d1a1d04343525d8ce61a4a926c5752499496e02390f0a4b3039c22d52578f56044292ac0a701b5494e11285a8a4a31f1c3dd524fa4821672926c2210b51492e8f0808ea4934784046524788de145a922c6670d15490e2059241911222ba8d6d1ad022148fe41f87a6a47b19ac14e523b8fd622c291cc111235a1a2a903c7070a2d48162148f64a40348c48fbd0ed02211fce11086488faf1fcc3eb51ef8f3222028f0c06100c60832877d0ef246146ee0fb8894a367043c34491ad8f5e22c28d0c67108d1467602180d323230064044518f8ce21a4a8c2c3bb098d45660738110a2ab011c41d51518eda15542cc513382761ab4168510980964422898c04b226544862c19120a2330dfc898479b8a761e6a889c6cd2409442e27191f6a12b08cc8f04e918716464246dc32d22a1236626f911891af16148f748d58ee24682468c32f2225231e8ac9154918b163490348c38b0a4802460c42f212922e621a91b2916700d474843a987160ea2456c3752375222e2c5919c90ff0dfc8d6487786fe461240dc629231d166e11a910a85370dd414d4281845a0a02142c22d05090a0e11682828817160c2cd43b187020ec21dbc381076d0c261b9830884a308ac128429d86ea0a72161c38308150a661ba8298847f08a411f422f845e0b0a1ccc37f07310e5e1bf8396873b0dfc1ce447b870a11ea1d9c38107650ed61c083b487730e041dc4477870a11da23fc38508fd11e61c284788a2b161428a45198b0a146222dc58908b5144e2c285128fa7206c3e9480d903620323f5c81b0fd51f0e40d87c28f5f206c3d741f7911607da3e5c88b0f95211e44588469033222c43b47ad91161eb23e0c88b0f81003640c800c902f206440b47e390321f8a3d2c8190f491e5643f87948f4721fc3d1485390fe214a455c8ad1155211645688448ff322b43fc47e9915a1fa242dc8b910b5218e45c8862906722e441948a3918e2312438c8c710e12166463885891232344448479991a21e62437c8d110dd217e468885e907f234441f480f91a2203a402c8d1100921f6451887c90db228c43648159146205243dc8b310f520e64598838902722cc40947a191661e82435c8c310d5223e460888e8f1323043c4484b9182212a3a7c8d70e9d234e46d874e919f234c3a7489591b21d3a449c8d50e9d2246467874e8b7b22442de488f911e16f23ebc8950b791f5644985bc83ef1f540fb47d38fae07da3e7c7d303ed1e663e781f6801b1e6400647958f2a00323c8c79100191e3e3c7800c8f131e240065237842a160c2cd8883118e231491ac7090e5148ce029882686970dc41a5434d86e20d3228bc5850a2d12ae2c384aa895f161c25744ad8b0e12b2258c587096111762c4845c88130e0c204440d87061032203c383080d11f61c2847c8b33160c2cc45958b0616522cbc5830b2d434624f90d0a42f08d490b4899870e22620b5c58d02d50e9e1c383a68b57162c2d551d98eb647628ebc23323ad449e1c39126a3cf0e1c8f351ed846a47b28f2c38d23c946063049180848308c41205231843646628d7c629235d095e07d8256a2f30e2c8bc517b871645ea8c3c6ad230d456e1c5915aa45f179c89d5125846e44928b4c38b22d145261c09148a2370e1c88d50e98ade43a217bc05105ed090e118824288d716442354287846a0a1a145c23505150a2611a8288a19b0e2c86643a5870e0e92296c58d0a590e861c383a088430e2c210441b8716106a20cc38b083111962c8846488c7164423144698b2211a2242c38d09090986119826084bb08cc12e42638466098a146c23505191b1e11a86c6859708dc16542cf846e0b3a246c38d0919121e1c6848684b708cc12d43cf87120f3a264c58f0991131e2c784c6898b163c26242d3846e0b4a166c23705990b4611b82d0851f08d414743d187120f421e6c38907990f261c483c887970e241e5441d8716107220fc38b083d122e1c6848a8983163c26044c38b1e130a2d3c58b0b4d14d62c685348a631634298452f8b1a14ba299c58d0a6543761c590dc8b4b162c2d245a38b16168a2d4c58b0b5148461c49210a3d717bc8a951d5871a475284ec2352139176e2ed91eaa31b17cc8c642478462091a891c58f2245453611b914ca45b014c879522b808a47740b05229888a1982913c193244b22143dec8b90f79488e87283fc84bf182412f47d18fa207da910c03f0735487e0ac921da3560e6a90dc5cb0d7d1f9e45c87e690cb222c43248079172201a90cc1a903b139960df8e64a42f0a84054828a913317b444c52158c9619442ee416b836605aa909c06500e20ff2908c0710c120f42907c0fb01ee00aa8b8d1711b290e6e1bf839aa41b005c2e28244a417173400f916a89130e342445209833a)) (q (ReplayFast.packedGroup 6 0x8fc1b688130fb950f601c80331b0150de09482dd045e50dc11f535f85ea4d7aa1dc02101b550e6350851b23c950de3fe87d8a86b04a434d847ca8671ce4a18c5eb0d8950be3178660a85b1bfc361542b8dfe1b02206c441081950a6218887ea84f1704a12c5d10d79508e0c483e523e15086009802101ad507e00c80d6a7db010c9f6541d8026008406a541b8b86174433051b38c7e46ca9f9c44327e550668a18642a82f06340ab5415a7961fc43d193cca8271a848e0482f905e1f52a08c5c90cc1503e00782448f9f201c3e7540d8bd61af42e88658a81716fc2e4865ca81344540c954078bd61ce435e54058a361212a01c5d10d7d5006007801b02cd4ffe04d80bca7fb18ec058828ea7f7219444a52bba576202a9fcc00f104d4fde3c9882ca7eb18240388262a7e718bc8ad53f18bda209a9f7c5e7047e450c88753ed81164fae00c80d4a7d3019c04753e78bf60ec2206c51b22b5027e04f862908194f9604e80c0a24f17c489353e390161f040c953e18892209a9efc6a10d794f763178658a7b701241d253d9809e209a9ebd3c901794f56452868aa7a717cc12253d185120a1c2e0801104894f3e35182cca79b026c06053cb868a3a3e3128e8ea7931e843ee53c783ae434a9e2c7390d814f0e1ef85fb00ba0eda9e0c5f1074d473625991cca77f1a6c094847aa77b01149ddc13102cd4ee62f893b787ea0e9a9dac01321e14ece35091e4a763019412d539189be4e429d7c3710e122242241c48309914b0e35592c2a75b1e0c92953ab8d9a136c37553a9844a16aa962c0ed25894a0629e87070eda0854958836725014d1e10d80e7268e16729d3c0cf043a077a9d2c3ab07f54e8e0da871f0a61234e3b688d2a74303bc078802aa5ff1de497f539f833a1c241a5539d844e222a9cdc6e106454e6611085a6a72f089432452f584364bd29cac21b0b394e4e368817306114e460b886cd095d4e3e2f4839aa71b43ac01582c7063d4e2e3338688a71315242a28c60955b132c27684f109ae130455650ad865e42b29c3c32f02de1b3c184538589be13ac6294c218c2e234260dcc1b15aa2abc26d8aca9837308460d8c66a6fb2f1c5c384f315194dce9b98ac709c22ac260ed37d183939060e181c51c814e0e9c18bc30a7e2bd29c1c53d0aaa2bb2922c61724894df6277937ca70305f4264529f84324a7a53bc53d14ed4dfe10c8196983b4dfc60e84f115594dfe26b84d915614df627684d515994dee36686eca6f305bc0b88b64a15b05bc42e507b9cfe230483d843521594dde09c813504194dd631f8bce87d718641f54c1989de139460c537389da138c55553718aa2154c2a58b2890bb1dc410c84f1253d215e251885710ba21bc3e1851703d606429b7c1a904194db60d4835ca5cb01fc9725315851619d498a536b8cfa03fc23452bd85e24af29b4c05302cd4d9e05293658c620a2a9b1c70f24f94d860d491caa6bf1a8c361535d833e15148d148cda67206d4466835ca6b7080c90b835ca5bb224496e53598ed6086c2a692caa6af039c10992b126ab43b408752f18ee6086c97853538436160c08887a70f561e6444381830b394d4602180d2a3df160c26c817123de16729a5d34b035e0b2a9a7c07f032d4d2e8a6934b05994d363e0880a8f971f2c0e4534b8d5614c29a4c04501154d1e22d9345908a221a9a1c12f05954d060be84c691a74a042cc480d901a234a99fc38d071614ba99ec1a903b94cee0f88110a67310540d98532a667103c9995337a662065a952d2a5108521263e98848a66b06bc106523fa47e0442999c7510eaa14cc10191008f971f2c40853318f7a1f3a997c7cd0e514cb602580d2a46f155491b532b80fa47da994c2030a654c9e3f3827aa64b00ec1cc80bd26471e9441253218f1a207a98ec1e121b2077c98e811ea3f31644234820d077e47e298fc06723794c76022808525cd4c6e8838166a63301148f0802aa62f478404443a380920e8a98ac63b2201494692881c6a5a70854272814b25a63652989c6550d254c4687283fea61f01140b3530d835615a40ef530b8b82174436153098be6090a466c28b050e18ec46653079bea3d6413a905ea60b20ec121801122554c0e70e8db304d2372a980c4fb09094bfe2b885a8a5fb052c0e352fb84e23e0297cc87111054aae11085732555144e2378512a5ef085c03e8110a5eb039c08752f3a52e0e6a978c66701ce46ca926c77924994bbe03a83faa5db217c440859c8d4f1a9c37252eb819645d2956c19d25594ba6334915d0fea1a22973c1a5034e00aa956c36525594b960b78196a5c706ac0ef52e183ba4b7e35091cc908321c442052dd914a1a2296dc619010248e296cd29902214b5e0d491b8a5ab1674969d22503314b462f886c28f37068c387879aa59f1d4c3ac873aa59b191c3d288a0a5974abc91852c98db61d92963c405258b19ac22d52c38d4e1d92960c66b05354afe10f91b6a57b014487847db8f1a1f6a95dc8890b394ae601d80c0a56f18e414752b58e2a159c39d528386ca4a0a959c75f05614ac62aa876d08154abe44388ab0f5622048b980e50cd2457c456826f02214ab6384834ca5571e0c2d452a98c620a22953c5f121ed4a9643184b0a54701fc08852a1a49e1a2294fc59d253b48940cb529b8ef215c492952998f7a1ea294bc7e31049) (q (ReplayFast.packedGroup 6 0x189401c85e3016a07fc102922f05aa227c32387232922354244fc89f0f464f340dc8160914333fc31280391ad2178c2118d5303724f343cf87a50f46214445087e11d1e191c91783631a61354e1d78cff1a62108ca4e875d040a0d7401c8d691a8a50546968d0e9a8b18942f1858b0b1a07146a28647292a35926a2c89b114221443f18e8f06c248ba67fc3af293a33fa661c2d502c932de1d7947d084600e46b485e3198620946a98cb6998716341d785910c5e10840108095002251f421194c3007235a43d287e30182532416a81b902c2330a65bc58d075e1644317842100420254008947d0876530c6b48cb71a8a4f243d187e129920b540b353c9884600e406081c51a51223e66e8d41191217d49db47dd873a1a5699180c0875f532c65e83af29a235b46b485df2792356404e8623085e1f7434a8cd88fbb162c2c687e10fba1e8ca1946959ad235b46ac8623085e223c05a869508a1342e02291dd02cd223e2ef858b0b1a15ec2bc81b90e46342c45086468d2b35b491782d51ad2177c9e482291ab210bc311809d0706522c2f88165037215dc0608d0b0d8a1e7c45086950c86183c44754d387ca21daa68d18d197950ce44e80c10c8e06e4a4a53c9807235568c68cd899f735549088cfa9a771b3c44843afa99632f41d78d3b19b14d96318828c9a7701448df43af875e52946b4858b0b1a178c01c87390af215f421181b91a1620946a98d3b1a0e34a404e82dd01824f24a644d5387320f941eb83e11a9a3214a3b8d609a1700e43d287e30182532404e827304d2342a668c5fd0bf633149088cd0875f0ebc6a98cd8a6871a8c17a9432875f35a41d7934305da1a8ca19534384121d8419090e0875f00e42f18229025e461c11b94a5016a082c2c782050b1a16449089365016609cc13a93431a2e348468d8d1918f60dfc21483d7013a01140328399005620744ba8965075e25c29a1c2ed0eba0814185835d26854d963ab81ff053e4d9400c825b06160dea65cd323073132c62c785910bfa17ec6589211197135262c5858f0a0933b62c785910bfa17ec67692111a914feea448d5c90934fec9c844759092116a1d7c475075e1e22998d331032151de2c7859128ed4a4e073821b2526044269cc58f0b2217f42fd8ce9242234e26a8c1df02c133d62c7859119ea48446a854cf808a4af6032808e9aa717bc95e4cf78b1e16442fe85fb19ee48446a954cd8c62196aa65cd591aca4754a6585111ab9532e05a81ff040a1634a6581df15d9532e2c68bad0b161634a654cc39986071465a54cb8a9e2ef2a64c5e32275531e28894349a5b1a8c09782f505a1342e69682dd19da346c68594c58616438287ac5e921e9530e21f947ca977530c2c5858f2976315aa61c58b0b1e4e12a45d1270b1607fc102858d245a522aa60c2f9048552fe02f85ff076952f634d847aa7c3013c2f693e0a977136462f54b984321dc42cc94b79bf21bc29c2c4f1270952d60b8821909b21db4a59d2270b3152c619b88d8a95f019c8c954ad8c4610ac2888406a94f163c2c894a6a82316fca0854ab8b16163439c844b0af152a6224922ca94f019c1f883caa94b1114919c5ed2465528e214839ca94301548785297873a4a5c87a549f8ba2123262ec58b0b1a2ca462e853f18c152762c68591293702c431d8420a9331a8c1685497887203aaa4ac7230af9524e00c80d2a923162c2c6857881d716342c8841b083200442e0882681d303a4075878894db162c2c68a6ca30f163c2c6918695af00642104ad188660e72567c12f02cd2b06008842094e329c45608acf0aaa2b42560c53f0a922b5a536cac1158614fc536548f8d461b12960c0ed258151de1f99476a90f0854655840aa35746ac0a954818ee648c4655d2410d1532563d0878e99230e3ca438c911956163c2c8918d192609a413a8c9518de0194908804528f30fdc0474c91992200fc65594790bc2521c653849f073620943db948f0b1607fc102858d2902524416a86b702b2326c0ec857d038632a2a48c03f28f217841cd85eb104a1f8c64d82431926523617490f4a903324401f94790bc2329c24f839b104a1f8c3db94811932523416a82f921ea324aa46cc9b291a3242a43d4871955523e2c7858d0242049c0928ca5192e1ab4246548d8bd61b0436187390d421a8c6548ca5192e070c09382df02b152262c7858d2911475635091d4a91707642bd54898262121a8c3c38d230d521ea408c99290b162c2c786ff0a0d520e18082c0a90309cc13b8c9318de51fe02391be993f327c9088c94a8fb16342c8947b8c5e1062a3cc58f0b220f4c1f283d718de327ca3bc067079551d629e8b20a8e71c7c0da835ca4e701c493954718b06153446a8a779bf21bb2538ca7114ee29caa37c77d0e0545163bb9144a8db4ddc8e0527183f249c2a35c77f24a551a62e8828c90a7214c40154678ebe1a4aa32c7150a59518e2888c2ca8c318c432e545f853e4d92a2ec2e9037e447e88f823ea8b718bc20e54598516515e2e4916aa8ab18ec20f5453813a10bc05e545180220a2aa27c579035615faa26c5790afe512e0d585348587027431182c2a89306fc7ac544786160982161c42f0585511618582cea88710d41cc5441815e02c41ae53818dc64e02a1fc3c907a2019c20050f5808208fa409c09d0c4610bc87a82c286db) (ReplayFast.packedGroup 6 0xb9490f47fd84ee16041eb85e129a216e401f81270736207441287fd0f6e33946739155292e0b546828c8d192d339e63e8c6f05ca3232672c1270d360b6c8f8832b05813296a428ca499c331f4a2e8c6e994b320463b858107ae178464c83af006e16e4093839b104a1edc6528ccb0be634540df815905aa090a652cc7719320ebc01b85e10b723204093945d1a2932360df8158990331dc2c083d70bc2475465283af006e16e41cd88250fc632046468d2099a74e44658d37b193f217c45a4c8d875e17848ea886719ba52346994c81875e00dc2c083d70bc216e41cd88250f6e09cc13b8cdd19124554a4b82d51a6634440df914a98ef16041c78cf1075635249e483fa8b6b17cc2da4c6d98da331c1748d0498db0b8416f8ccc97cf33c467f8ccb04ea4f2463d4acd80020e6a44fc2e105ce0b5444f93b919d2345c683830b14e31bfc1a0489f900647542c082e90b72223c2548d32911f163c5d5480385d234d22dcd1d5100616e424f84991ae252141398d208b7316e469f48039006475466e85f310ce11f469082771911219e2f994c0900716e42c084990926333c6a186e90756162c2c783fb0a091ec62f982f928591ba62f9847c8b7317c42dc93b71ac2124c2fed1d51ab916e62dc85f9990a09d466c45b98b020eac02a90f707fe475411c838f027e162c2c781ff040a03a428382470d6e16e40ee85f91a4a09dc64645f98b16163424b8a71111e062469045b98b1607fc102858d224e07642be45b585f243c22c0c5910b1e33c49088d4c88fb011c1224251824e124ca0b418585f245520c0c0430232023202cc5f70bfa17ec02c8581190252bc0c294d104a211f42fc818088fb17dc2fe85fb0b023204a57818508fa16d4669447da95e11f20c2c5fd0bf61604640805905aa17dc675818522aa09420c2c2e105ce06040c28cd28b03016416a85f700ea16e4265858107ce09d412894d1048e062c374919307fa2aaa374c00f107517e616e8d2a8303163c2c881808b7317ec2fe8cf5290a17ec2fe827719a516d602c85fb29a209441718d2a81d30be412340598bf617f402c8cf5290a03a223ecceb030b0194a2340598bf617f402c91d5030901662c0858b0b1e11f402c8bed09b22fa202cc47d00b217c42c085b50b72528412845b98bfa17ec13a8c808b6b03a42fd85fd0b6a17dca538ceb23ae0194a238301048e342412881290582200c3da85b9075e32f464f922d23ea033c0b245b9807a055a23ec0590b0203a42fd85fd0b5a16d42fb82f905f60bbc1288cb1007a049c23e81570f621ff413a8c81294e33ac684948323ad11f601e818b1902529c0248ceb1a560194a2e80890232327a23dc7630eae1a4a02ccd3907c2160407485fb0bfa16b42da85b30b1616342dc8cf708f60ebca688cbd00b2327c12882fb113e01045f68beb19c210c4307853d10422274320447b8b5a16d42c58127007e47c41cd94bb103a209442587b708f611f40ac84d917da1adc9c445b98b1616342dc8127007e47c41cd94bb103a209442587b708f6056426c81b917da1adc2be45b9875e32f464f82fb0b6f075c0b245818bf617f48ea8581030a124469c45818bf617f48ea81850926123c1d78cf7224e327a074c5fd0bf6334c0748d18830334249088ce481d303a42fd85fd19ea334c0c687610eae1c0c374858b15aa163c56684cd158d03a62fe85fb19a616b42c5858f18ee461c0748c81030206142828ce7024e1264a1141858b1e164467992111a9d06069b38cbc81d331dc2fd9367196217f466993b91a72461c2fd94771a9e5254a48812718da132c2fc85ad0b6a16dc2dc85811a920f4c1cd91f1103a20940c2818110961edc23e847b02b212c40cf88670fa603a45f382f319d92f9e2c88be6a92f17cc179925aa92b12649dc8d38a923524401e8250a923534401f91a91a7131de2fe85fb19a64d9c6588c770bf6353263bc5fd0b5a17dc2c7858d0b2248441e4919328ee339463b83d307de006c09281891a7247c424c848719e532062c785911902484463b53678bfa17ec669813f1a335344676c27304a1339e69c83ef1a9933862d6858d0b220e64211842722f633b2669c58f0b2234649088ce6993f163c2c88c9e99a30bb45674cc584d209d463b4c9185da04bc3f2c04b02cd09462c7859119a1016665e94d1075e35a42c694891922337464993f3295252ac6698ccf19c217842128495072e20743f2884b298e331c69690e1292a0c2c66285fd00b21d74102936706b9016e052828a80b343841858cc5060208dc148805b04a231cc02c811923c65242a4accbd21c234b41d794d119261d7410482050ec20c841ae86310b355246025875d040a04bc696802b014a0d729e9d3d305b20b8c68253d39a2a0b746804c91997a0ebca488cbd075e35a4648826904ea4f4c6785463892a1094a315491994652a469f54338232505617d8d0aa7a7321408c91f4a79301948a3c043228d4c8618582cca1df013c87b4d558b1a164421e917a9aa70f6c1eb8d429aa30ebc6514d45843643ba67fc04d27a533ee010801102c50ebe65e83af1aa932de2a4855518b122869908398875f32dc1d78d6c913f163c2c885fd0bf633ea1d7ccbd19fe0ebc450858d0b22106c01080111ad2227c21b84351aca525c69f489f8072227c3f087a3279a06e46a28d30913f)))) (q (q (ReplayFast.packedGroup 6 0x13942788bb2a94704dc10645ff81ea17fa9b9d115032d17fe05180a719ce4dcc23243b98bfe0ee2a50c1b5035a122aa4ec4f10ee252560cb91150dd9524e0be8320a92313f4381548d8036022a876c4ef2729042e876810aa21b44349c9548b83f6131a864c1fb0c91234627988d0a15f42bc7538429212d3a868648ea1086a42420f2d3770915066637988bd0f8206560cc81e50329520e0f581c899db1db4676546d80da098299ad13306453dee7b78e5908523dea635c0630991318e3b893348bf311bc2fc4ad9958a2b6463184e518d5508e038916aa22f01b4a114ad38d9e445c8f34ac5a8da2b4c2718ac49c1f38a47078e04a6e701bc25d83ce983330649b95479843213c4367877114ee1672a3bc8b70dd951c63b486eca8db13c45e2545d80220064047543d80ca018c19154378ee20864278859ca85b003ca49487fa25e21faa11c31104c1505e4039392a7b300c46d7539fa44e16729c4c3ad09614d9e0a68192a6ab00840695341a6ee123299ac4ed296e1672999c14d15d1030e37f850c817f1b3c37840038186000c05f531d9bf21672342c6850de24c3645b88a89ec70ab433f4e519ca23d8c2178e4c9ca310d42138e50a5db3d9421a8e52a5cb029406b52d582660b3a963c21d03b14ac603383cca52f04dc1675295916a1bb2947c01905154956056828aa46f1a6ca1b5221a3aa51b28fec21925a947be10c91eea3e3085c94a51198bca4462690c4ef1a41158e24a8562913f14e444f4d2b8ed234aa8f3c21725c9233638f88cca227135c8894ced86c648da675cced19d5246e10a891a95ab47f456a4ca78436329a644c5e91911468608c93508bf3135c2fc51938076528a2dcc5e10b712b4601d8ad0983313c460c518781da4b1a8aec1a3251d235e2a288d691ab160c46a514b86ea45726aac5e91aa943a6020943c89071b6c24150e386ca4e7a787c2212619383610a92b091730dfc45c48b386fe22ca445c2231115206e116881a9bef03d48d04d718b1a43a26aac0410731354e2f094d29a9f013c21e92549a87026c31282829a83146c20f4d39843a4c7269bc0450be20fc487b4d358dc64d02699c6a305de1b0a695c4e328e134a636783069a4b06ac29845a584421692690c08306564dfa1e5c06f0795346631984209a2715b42454d118c020f32684c06b0419341e6838ed705ba3ada683c2e905be3cfa0edc16703b533de10e80f1041933d667a8cf719da0f7c8424cf799d6380267accf519d637f267acced20dd33ce1eb8f7099e3375c6c28e1f232e36ca676c3e507b2426a675ce1d07ae3832674c2ed03b9339e2c880f50419339611983890c1245b248dc53f0b31246648c891b0bb9200e26b88028ac7109428894c70ac621ec4274ce189ca153c7884cdd9b6e378416e8df698cf11bc2a28f0e95ab438c56a90e309a6319a667c6750bb932a62b2840f266616a40fc81fd0a661d6c8804ca781ca4d549184ca581ce199c22e4c99844e1692646c0af0a46107a644c041252d3206052828c98ef163499a4c55843a033c8c44c1780fa28fa609c21f06f52f9e3339480955b124c24f8c76913f133446192f90b2d200e3b8937a8ffb17d48f345f98ee2086497693908b730f5c910447b8ffa35848ea8d5d155a2f9c2c087fd0bf20f6c40184a9182e0e3c1d587570b1e1d8465e85b919021114609847b07fe315430b8c570e0603a466c889f067e2fa2640ccbd0b722ab4401858f03fe081465481db163e06fc69b4c17a9163592401c581155a17f424784a90a6e163c0ff820510062c7c0ed8be7827e3542401c48f0952162c2c788030a7e314a556c5f923aa32042c0912715592abe2f893d8955b35546b28aad1aba14446ac4aad9aba200e2c7858d0952123c62845f990061ff42c083ab07ee32f467894cf29a217e2401cbe70ffa16046a983ab182e200c1fb8aad155d31fe17782ce955b461c2dc85e1007e0e6c411886d0b020eac55684f91ab92ab68c3858b0ec22ab2557c5810ffa305c63f8be70b72354c2f08c8923e20b546469155155d32361708d0e991304846448c8c955f16043fe880317ce16e46a985e1007e0e6c40e884b198e04948ea8c989007305c63f85b917ce17843fe85811aa6200c689812523e20b54170915519bd200e60b8c7f17ce16e43fe85811aa617848c394971ae2337c093880323e12ab65568aae99330b8466e84a92979323609381251a2132262c7858d090d305e6788c7f0ffa16041d5858f0b1a305c350848d00260194a3c4c178ffa305c6b8812718fe2f9c3fe858107560fdc6788065007e16e42f087fd2792023c653804719be517469a4c178b721ff42c08d5307560fdc2c5858f182d31fe2dc87fd0b02354c1d5858b0b1e0ff463f8c81182f304c26c8c1699031ff46b04c7f8ffa16041d583fd0b72354c5554be797ce31de8ea8d4097cf2f9c2c087fd1a8612a42dc8d530b1e304c2c083ab07ed2f9e1d794d1193a333c67893c904ea31fa3fec7fd17ce17cc63b86e918fe09dca608d1698ef1d5c0ff80e906f52f9e3fe8c7719020ebca428be7193132063fe85b919023364678827527923212640ccd90bc609d401e91d519024ee46a08d29193a049ca2e4c819912049c6704c7784e609dc66793b918e51ff62c085e107ae31dc6408ca504e61ff46668c93075e00dc0df85b9024e) (ReplayFast.packedGroup 6 0x3ea47a482671bd556b681d8fa904de37aaad5c25b1e6d56a61328dca9f573eac821826f1bdd3086126876f1841569e31586bb0cb94c0e153825d0672470a7cec61b0c32311a79bd5a526053c6679b826f04ea3c6279bcf3704ce3e72ad2d5a504de09d479255a59f06099c7e555a39bea417c1f2904aab43179c2ef8f8eab3f117c06e537d9a224df400d848aaaff1ab4abf559d807a365a966c62501364b3405e559b807a4fbaaccc75b0eaa1ceaacbc773195556569a292c4985b14fc6165593973613c454152a18ee6086495055918ec6121e9bb8486ab1f005401180daab1b534c30a8caaaa8b1854345551d8eb61d54aa2537d8ebe1804a8e956a83cb1d8c0f24c1998324df2ac2c4c7183553e628394f90af50a6618487f9053155de3b992a099c3052c6704c5784224bf2563c2fb03c12b0e62b84d9158d2afe2078464819b2afc56140c7818e03348755519a3fe54648e5531d83f6081c08f529787f655dc200472b87120e1c1fc41c983921caa83ec4cb2b0941ee1ae929706b139fe41f92c490071dc426b931d1005284e3b18635051e284c054820c918339fc83d88c1086e10cc83e51e789e6479aac4c4f32b11562e8999380ab1301fc0ca537382e24dcc9bd52618ab64982ac3c33509e2520a404c3bb09911fe63fc8808ab0b541c60d55318a8254c2ac1c8a30e4d56060a684a28217042c205557f8276122aaaec2c52aba0d6aa45d48b0c910ee602f83b8aafb010c045557b878e01caab7d081217a109c85153eb801e4faaaa8c62522312bdeaa88af6a9f31d6c3af94f8942702b4ab749cb89e213cc4e549d193a2284c2778924aaf3173c2ea867eaa830e24aa055778776141a77cc4291df155d635182ceaa830e2caa0957381ea1192ab8c0f100e5426670c909907be42eaab7c635051d55b670c908107ca42eaab5c601079130762df956a9837307460d5507aa36541aa31d0a3210242c4a3190b8aad7170433f55418b9a5502ab4c6330839427e30a8e2d213e0f648495567814602841065565809e034aab1c00f00220402035c06b0799558631a828aaabf02b41064abf89ae2afaaaec201063d553e197954eaab71da427885510b31551eaa387b890b311bc42c55598a7e067c890555389d6554aaabd30d0ddd555631a8288aaa7052caa9552182e21b3427583352a41554e1089409865e5022aa7c7692a9d55460a4814d1605553e10884eb02965022a3bc3f50899480e91381eb0296480a94ac6cf28ed34a6694880525290fa610b807f07d150fea1f83f689c313942708a80a69b4d349c9554d849a4e4a9a6d34d26fd52ce3b694b287d30eb40b884e92516210c3de883310c606441f484990959552e00e83ccaa9304bc9e35547833e1e62aa2c5750e75550e2e585d10cfd54c62c4915d0e1e54c25aacb4f080a2d52a04c16f0d9e50220bcc31f063a05e48b5525586b249541ad551983620a2aa41c76d02921554a4155058d9e5272394c55b0e5152aea828a9129562f1aa82d5052a322ebaaa0c5d30cfd468e0ce8361234554fe2809396a9670864272814d0a9a52caa9ec2191a5554ee315865aaa7306a4162835aaa6f08cc11b831caa6b18d402d55339bf21bbaa41c2110b32221444187bd0f8e520c0c9485989d64e44251885910c154c643888ceaa5f156c3e5d0e306ca06743e5552d8c561972667c679199d54ae2a7814b0b2e54a69128190aa4f005c01280daaa4b15cc92955238ec6441c0b144db89b62e0c5c584d11701139e2738b8b152213a45d944e789ce13cc2758b8089cf2a042738a86aa430534a04551f8096058aa8ec4c5098205ec1e6551b871a0e242605519aa0a52ac5435517920224142ee551592fe26042ee497992ee25e42ee5513839e036a913c4e50432052c9138d94aa230f44037832289b7544426d84cf176554465d584e71775543e2778baeaa1b062c7544199829a185c3b784eb0331542e9998a7b2a132a1c0a78a64aa0f198c263550589d6138c54646f38d421b0a377c6f30e7e1bbaa7fc76d29fd540e2b58532aa03053c25154ff8aa21652a70c4c729c21302a7ec0a9051553ee85d908107ae4262420d15d1082461aa7cc53504021322690c16f1a414a968a0937e8f9b03b40b992a48e531ca40e4c7cd03914a961d686d1254912962ab8391029a12940c94475842211d2a7bc17d118953d63b6929ea06b40ec81a83d7205953ce0a58198a9e32d2c19c8b5e894b129442c87baa9df15dc39d54ed8ade49d264acc9501815026a0486eca9d702e457154e98042006c08045ab89f616aaa73d2270b2d4bfe0be832297df089c97f4b2582e612ba580cbef164a2c025f7c14902962fba592c14d16494ccea73933315b9539e0a4814b16a12bde57b814b17ad53963b6854d0b314a96952845ca9c711bc2574cf399e63e0a673c21d19cd02fe0b7832f26e602fa342c76f0d0953860bb848a83b700840d381da99e733cc7b254df82de4a7aa6bc4f302e2535aa6ec2010645536e0b78d28a9b314cc29681af23813a263b88e88a9af0eb4a6ac6cd09613a2610c8e88a9a71dcc2ce54cb82de064aa63c7730b29530e10c889ea577201c1844e89a70e13c495d4e0f9d12383aa60cdb31eca0f947c154bd80820e72a5dd10702fd52de3b1875f06460d3c10654af8d9e0cbc3784b658dda4dec3678b64a957)) (q (ReplayFast.packedGroup 6 0x57ee36a86d30bb957e63188c80abef1e0419f8c12abeb1b3426f86f0abe71b5caf8c3bb230a081c234511da8a6447416154d582e2137ca6a55efa49e457a9a7c217269d57b638a87110eb213fc35a94e1078245b29cac773272957ae1dd936aabd31dbc9ca8885110e22dc45586eb2bcf1d2434555e5864a467aaf1c023083d57863bb8692abbb1b5c26355c58efe14042d155a78cd2039496d559782be03440f0558d8c5e1082ab5c3c92ad655e63028764a757114c22785ed21ed4c362fa90f6a5674acc19147f58c2a19a498693aa853b19a434487f5053955163b79544a92719ac962949305391ece3d98150a84b17aca12865aaa971a8424255418b9e552a4adc95b12ba00aaa9fc5bf0b92196aa94c08d00c2019c234530da61a1a2aa8ec067011947e6234815f23f200ac1e38508aa1f18dc20c48d18c362342a79c62d0cb553b63ad87510d25536e3b7958ca66b05f469a912320d64cd2a49c8470ff511ee23d8d6882b71dfc324415582b600140aa54878ee6521aa11d44f258e15fa796c3891e590ab61569504a70b186434351138a72444a7b1c6351ec54bce2f495c4a5db0cbca6d528b8cd64a2a974c77f2a7d42ae38a94eca1371b8ca49506b8c12508a241c17709053eb61ba92e898d7019c6354f95ab2e534a794cf9504e609b47944f959f1e09947ea43a7874e573a796c6010bb92ade55b8c469e5740ec7d482691e913b8e81e8e71086a40b273fc7710b31317e8478e9f085242aa56ac2192a512ade62084f1156d2b0e13682731e5523167d6904704d23d3a23ac0130036023a1d3c2b9074d033656a80cd1586317a066d38501990e9e1d3867d08ea3cb4ad386bb0d6655046674531950e543c5c043a788ea3cb435b82f90eaa0e9c1599505272e57821d3c6bb08ea3cb41d386b70a6256641928075099656cc94d951d0ace120408c916716fa2e645cd8b9115062b947ce876f29e511d629895991e5a021c23a88c507e255cc35d83a89ba72a1c5d784d91755308626684e5151129d62ee951712f213644b748c588ea19f479695410cf219d419280750eaa1aec35986b70bba23149cb83f7077625fca8b897b12de25dc3b8861704322362462c4750cf219f4aa086750d66177401186b70a623cb407a82fb2b320c9403a83f32ae6088c08c88c52536159c20f48c58ebe141c77184c904024b1c4bf951712d224a46e9897688eb4bcc3aa8475272e0be435b95dc88eb3cb41fa84cb0a62566423a929b0a02159c1598339023212048b38b9b17322ce45b08c2115051206319841888eb3cb4043808505f611d410e86b70a0e0accaa095790232045c96381a722e911d635b85311e5a0be41fa83f30996021c04295990a6e0c9403a86650ebe0accaa095052a863e5411183390232045c1778507090215ac22881e5080613240b688c5177a2d045468aef174a16140cf837501da11d2462c8c517622a3c5788a752a5523163b994c7253e220453c8e7f1509120628395790af61204462816d096e41ac84d8b9716822d9caec824d22ad426eaec909b25da10d48ab95df84d23a6284dcb9b10ba2a0a835d061216e3a6c8618ff5202e421c7c2803b068a178491b4f619f723d84134906a890315ec283956900561204a7c506fa13641bc1ed9084a1370f841ea909aab4f005400e808e8a633cb4aef95a7253614c435b82b32a0a51fcaf0cc191f8d577e2988f2d0eaa4e5c04382b3067e577a53ac215043229d2aefd1bf2a0a5776a558fc79efe3f1c13490baabb7427422745318eaa14c439c92532b65575e7d995d71eb122660248898aa470114a9155d784d2417aa82c0652b81418e43d88209d1710947454ac78a8e154c62c4531abae3cb4265832500ea0b543aa875f07ea021404383f30566088c19f83392b8246fc08b86bb0d661ce417d952d158e16a4211844f0a0e3b8c264853102da2ebc5b18bb3150e0864a824ee38ec612dc0f28527041914c61e9875b0ebe13247da82010a623b8cae38f6b1f5e2bbc29c8aec9dc70f4cae38ee320a2125c83150538fc21e8c05d4faf9cba06fc7614f559f5e3d5413490529d873abc76182691ded57667b28fbd9f7609a48424e5d9cba39341348e869ed73ef47b582692125575e08c8f2cab933aec1338eca9b9f373cae4827504ce3f623ebc60304b918a631487d71035490e3b992430d1157569c085069ec7180c7b14f2d9e5a573a7edc43522313e5631a955505de54626ecd1971bb13cb697995d09ba71dc49694dbd9b7a3f6c7ca82671c6136f67968dbd04d2374a796c2751e59539e10c94e6aba70d1491b416b82d6516a6e7cdcf1b7209a471655d185f23cda731ce5704ce398aae7c223238557362f6952c9af335e41348d8aab97395c1378e46ab933e441378f2aa6070e241c383faa5e7180c11193029ef343d42f4804125e53c8e7bc826f1e453cb6796826f1f29571e6aa88250fc643d2ae2c5e50bc23e52ae1c5e30bce17a484b4fc589323f12ae0c60322d556fe30182a722d550ee009943a9b5f3db478f826f1b5d56f66ed82691b7d56eeadd8dfb1b5a09a46e155bbab763d7c1378f1cab77099c13a8fb6ab731aec35991faab6f386413a8f7eab6b38647bf82671f8d56bead495aeab671adc28655b1ab6209dc1358fcaab6340ec1378fa8ab5356c4ad48db2ab6309ac1388f24ab5f) (q (ReplayFast.packedGroup 6 0x5bde14582870c720d6ab7ac0b108a15bceac68e98ade31b5c26256ef813a02f2b76cebb05be3d0ab75c03f07315ba607a80ef08394a9626b833702e24a94a6a56e78aee115a1f5d4d3110a20cc1f556e58efe13f49cb55ef8c321dcc27795eea43b48740aa56e3adc602040418a1cadc728e403e8a80a5ff1b8c97f53c38a3655fa3eac3bb2cad16f617c82f3225911c602e85fb070a00bc2ef822d013618942de87d510521e5423893c2adb310d4b6c9008a9d753ac51c56e18c6e148420f463b816218ec14556df8d4a122ab12d62510595b76290950eadb717c436256d9a02a5b6421187fd04ea3ceab6ccddd2daf108c02490f2adab1a84b69c51b09155b4626886f08f9f05bc3e792ecab17562c89654ef8ef653ba9fec28701f24ff2b67c5c10ba21b12b66c1dd224e07629e5d3cb05ba21443ec922ea593163c96451b3a5860b4a43ac76b23652116202870f0346457428c887503ce211422d56cb854a45aaa2bd36106b61c6c36245ff844a029c23387550cf217fc9cb459b87e24f02089c29f28ae166a086c10d03ce044aaf3d5e70de15b261b9816f0fa55b1e100835aa5f314ec2028518a47f039c91f8ca48a33102c97c8518ad8b14048c556c384d609bc3784e6384ea398ab60c4cb23155afe29b939cad7b1c5c8cd56bb8f025ae6111837aad530a1c14480212d515ade1dd9572ad6b1e04b2d56b38b7e172c362528f84ba096c2e4928ead6303b47d656af8f02304ab39c7812ce558ee0d590ab0ade458c0ee81df088658eaaafc2870152557a948c24d01ca19a4456929102215ab619c909aad570cf436c8702a58f13bc2ce50db8cd2244e3b98cab2729234628e84848e3b5aac86d918b0f0e54941598913249a08842c582b902321c740438085265e5504b4a471d82324b1c32f83a30a121c748b38b7d17322ce45ce8b9b15061dac5b0824d11a11c768bc90dd0cea18dc38e9656ad57462c37f87871825436e3c390db18255aa62e485d105a205e2b53c331066e2d6ab52d57f27010e8e1fa83a2a1b70cf492683390d81244e110858b21b6467c08b83392d152446489891100555a8e30b827aad4311bc9c8465988460e1c32c9166aaab04a4aaa5205a40a3dd2ac6d085086a430a925c75f2a0a0c8286dd18b2496021427d822121b616a40e6858b022e52ea925c58b0442011486d85a9039a492aa5dd4bb0419436e86d918b0b3e1dfc92682210b1614240428117220e05fc10681cb2a824cbc69c55418b8a175c35e51f9889e563422b50db8efe1d548c5924d04425a841008203034a069c987954121b64cbc8fc5541ad42462c0d38203040213ec3a98045044255049d984c8aa830e24033954122e95a86110858b23c2462c27d91bcad3f10d47c250538072414c11f569d8b7e172c35e569ba17a428c2178e94a6eb4dd45e546598ba6171432c56999a6a41ac84d54a382ea528cb4bc6d9063d0b1e163831aad2b4b9c0ec569380aa5a462fa83a4ad1f09345a3568d806e06fc060568ba20e4c3a3e6c66b0f99191e3128646986b2c3c61a8555185d5a26a3f811ead0f08b404d8788a61b0154986563d803258f29eec5ed27b95a163c2869291a7155410a88d2a6bb06ac110856903b9230e2a2935d0f8a230ab41c6d709815a0639f873d08de12bc28b887110c1551eaa38192acff19ec3b245a38ad216920d9c7790ace168a0d7c1b3035d58b6021962ca0c7418c2af567d85e60d6ab3dc78b076159e62f886bcacef0fbc1d056758bd61962b39c33d182559c619c919e95972cb40a58acaacdf06d438f835aacdb501c349566b8dae13fc8c2564fac9e0fdab34c5f12199599e1fd850caccb07ec0ec532f8b8e176435e52618ab64cbc93043a18be20e82b24c38b0bd65922af8c7550ea657c2b27d64f104d06be0d7802aacc7130c26082070ebe11a2b30c21d23112b4e1978ad2abc7578c2ee565f88c611943af82070991597638a8534aa5f052ca97532988c611943ad9328a51306d4944565b867e0dea38ec4b90ec91c6638c871d0bb959663389100acaf03d4234565580a643dab29c015004e058ab28c29f20d5593e02483feac9b0134069564b90fa157a0e4c14b0391592631785dcac8f00ec204883507315916347876485e30bc456756438b1216142c3858318ca0eec62753e9808e4fa2b20c77d0d2558fe00d8162983f16142c1856d0ae6307ab1ec011011158ee053804b01ad58e605380d6ac6f13ec8c544098b121614204563580ce0fdab19c291057558c608c93ecac5f019c0c0562d814e00aab15c78b076558a62c385830316124c27b961f109621a2b13c86d1059028605080a72201101e2c485850c46101a9f3c5890b0e4f9ab12c86d09ed102604e8408ac47011c04756218382157ab0fc5850b0e049c23c561d80ba0ecab0dc69b08fd555634d82c0a92703b4a494629845a18a29fed55527fa4402b0cc5672739585e35786b5199d585636c876495a713cc56954b1842e01f4a58545581625152b07c0712c1d584e00a802301ad584654b807d1499583e30483ccac1b020c0408a1eac171b7c2635609a5860b32352c6a90d4a1d92b03c6db0eca1aa42644a218422084c51056058d3e1a743b256038be61b12b00c7070a861c9aaffc15d02be483a91ec0ed2479348e691820cabfb1d2437851418296134c0c99141095d) (ReplayFast.packedGroup 6 0x59a62fc38707160e347798eff1e1a3c44288849518bd46be36c831c8fff0c044c8422f82520d1411787ff235d3fb60d483569da30b8c87a4e838b0e161423f4dab9b560f4c395801f002e023a62fc38b071a27d4a32933f2e5e14b44ff81f90ea2169cba34949802e108c4a44a1798be285c83c842d1d053a368c5857c9b570094014801f002e256c50cc38707120fda50bc42508663a324f7c623084e190a395c3870712383c39549ed858a0c7418d87592d8d1cae395895c937b19a433389b3931a431c4ea49b1a27e0e6a4d6c53b1081251e4998025070e15dc06791f8926715aca32492b87120e2cab9487587160e34b2e47679fda1264768465987120e2cb9645db8ace5192180c2b30bb621d43b38301056a24ac0128017126615cc2ba80d7071619644b0493391ca14dc86389330bae17142e985cd12ca25f44bc80e70cce086c9189481110e09d492b4933928e5d142bb89329293009406b49478b8a005c87885d3070e0e2c4a3865d1ca225824a3c5770b8a174c1c3838b2ebd24ce2eb892f8b8a1b12180c2b5125e239429b90c712aa085c18089371296251c3b591e300fa24cc91c833f12910c064728301218e007c2e695f723c609844be920d0b8a174c32d82170a6e01f46de95cb0ae626b44f78981143126b631f8960925f0ad449788fd11ca085c3bd8537218e24bc49b89471362596c03e894913031dbc91c492f8b8a00942e98387002e0e241c5857701ae19748f1916707f633d44e1476790ea176c47285370b8a00942e98387002e0e2c49789810ece1dec6d590c706720ad44d8837a8ecf0e241c689ad27020ce48f182b51366251c50295f7182601f40b88a17233e1d9c26f8337253e28424d9d0c7136626f449b89e52bee52c44f649bd936624ce073821700fa044449987ab110e102a4d9c7670ed6304c4a5493381ce199c96d9239126657dc8cf8a1492670e1c1c489451266252428083fc9363085c10f8227126e25144de8946935b085c8638931134626ccafb89b10ed201f491c82b5135948e607386670c2e48e24c0c5db10ea24bc483887512560ce42ed88e50a6e431c2eb85c50ba61734afb82b5233e25944c092fd12f924be4978904ae770c4c13052fdae7625e24aac5d70b8a174c2e69516925f23942e280250ba60e1c00b838b042e2554bb191e325fa24bc19e8dab92620ad42bb80d71342364e32e9166925f171400b90f100525d4c497816100fa0cc46c98dab05d237a297ec8e50a6e431c4a48575056a4bf450a57638dce4cae2eb85c50d8525562eb85c512aa1b9c35f495592562554b39898090eb4cac47281b9004a005c06985c50ba60e1c1c588750172258415a975f8cb611424c2c17109b24a7a43ad0c712ca039c4c282130b8a174c1c3838b056a196c4be866710ea11444b0491d923a4a24485532ba656176aae5c5d70b8a174c2e692fd12f1398e73195caa6570ad4baf88e50a6e431c2eb85c50ba617344bc821325fb175c2e285d30b9a25944be9517137b039c99592308fa3084c4f489bd124227e42c480e706e20674bb187d125f95d8e1c4838d02de05c44d5c9ab2702280abb0c9d92d924e044d0575f8372009400b82b50ae203542b885c50ba60e1c1c5865d22ce2582baec8e9270223d2a43c617290d5d6e0fc837aaeb350dc46f45db8bb62392babd1e30e55230665585948bb7176c4605755aeaa28543b98a16aeab1dbc3b88a108bb7176cba98c130f025502ba9c21f2385176ebaa833d0bb65d4abaac5d7003e17142e6975304c20ce43615753a41a478c79b5751884e4292460c025002e034c460574f92624e0449e48c187160e1c22788c0ae9b0cfc8cf574b8ede52c630b94b0a8cb0e2c1c69464ae93199cabb48c1918217142e982b50cb923061c3838b08aa230449a8029003e009400b91e3122201f40b18d7eae8f5d1c2ad855513f15d1e49d854d12895cc649d973112655d16012801701ad5d0e27f97418dae546ab9fd2ab004a0e1c00b838b01a6113a394c14f0e51536e27694daae7b1b5c27e951aae77185c5f3573981723512863c67d07120e2c07f846a9e2b431c24c8f14ae6f0e241c5867108d55cd61c3838d218a423c24c8f10ae6323f41e9801f070e005c470808b00fe5cc4b998e070932367ab99c497092a365ab98c387071a366c71184a11c055cbe0d5933e941f155c2a08a0eae5b19c4231572387120e2c07280e72e4533a63bd821f19d15cae27884d92e5627f436b89f0ae4b0e241c6816f02e25c92b95c4cb09b2546c4f8510381fe440ab94c35d06ae1d44674cce918255c9e1629696ae4b26949c089f0ae47278c8818990ae4306940ae81dcae3f1aa42424f7b8c7e490a728ce511ef55c762ad8b12ae3717ac32e57198e2a122ab8bca7b09de2d2ab8ac7650a4a5b7a39bc7370e621d925f0cbe109e613b454f4be197c213c454b4b218a76154c2a58b20ae271dd4b88c5050e055c3e05784208e431474390570d8c5618b43b2570b89e205bc197937eab0f0d9cac357098d421b12b83c7750e0516960eb85a4ab27564c5cb54038b82500ab82d2ff0276448a3f9c77f0fe55c0e7b48f8709323adab80c1772de15bfe350848aab871d7c3aa87029edf570c9798f6f0bbe3db2b7ec6af0d6a1772b55c7812d5503de07b80af04195bee36b86e306815be62f982fd0d89))))) (q (q (q (ReplayFast.packedGroup 6 0x165494a888481b7036c21185c50ba60e1c1c58d9281b7108c012801701b6133c3e89541129204643958389070e15d4b3347d18bae171446786bc86fb108c1be85570fa2252a467c4230b8a174c32e96bd1183066c4ac489f87120e344dc9381133922362a585411415066e2eb85c503361af243ac5071b552116197953c8fa314dcb978a0e8f37278c49588f286fb0df42ae855913fd0df64f0855b13ad066eb95837d0bb624cca32853703361e6c15c892b071a35c4a9385c50ba60e1c1c5865d0566459c4ee89d5131a277c33594868f370df4a328537071a35c42ed972b128a1dc42678595110a22dc3b892fd099e23f419b86ec83370df4a32853710ea066c1c68d710bb60dc4b9584cf0f362514470877104361664446893711fa160c1c4838d23de5b24ba7479b804a0df4499801710ea066c2ed83712e56133c014801f0f361f444ee88ef0ee208546ca84d1111a24442c18389071a47bcbb047d186fa519429b88750406176c1a1972b108a1dc4baa97370fa121161c6837d1ae21e6ca32853710ea080c0fc87151266176c2c683432e56133c1c4838b0ef60dec19291e30e5653e423587650fa21b2453b8d948fa323e405c87d08f370df4a32853710ea080c0cd85db06e25cac26789f911e65c8c3b891212e4a245a3a7d72b11e627ec4d2870d8ede185456946cb870e0e241c68615213e382424a8e2486fb0df49ce837d08e225841808025068600a41be924d036e11c492685c50ba60e1c1c5918b2a4e459c32e919f044e162c2eb801f004a173432c82b90d1e040439b820d062a12f43724471870e0e2c2b8965d089d0df64ba837d057225e4b95837d08e2068c387877112c2239410d92f90c2319644b2447186fa0e2c1c38655089a15dc2288025002e0ae4069437d92fa11c44ba837d12f111ce2378b2486fb5d541be847312561844333972c8c2325b4baa972b0a72185c26788c088e71c3c2c283712e5623cc88993a90d9e11cc44888812eb111ce333866911e2431c473437d83461c3c2c283712e56133c10d939511020df4366889f08e50df6267939511021614b958389071a0df44f89381134a1b3c239c8910cce19a4a8d89e286fb133c9ca888110de086c2c284230e4614e428c851708e61c3446e837d0d9e2244333866913ca431c4c9437d899e4e5444388ab11020df43cd88910d12520436586230c2244f2386c4cf272a2234440821b07120e34386879b11221b24264816d0fa60394073874e8f37199c334874f9346431c99f470d899e4e5444086cf1122199c334830107120e2c1c6965f131d11c6baa83712e560e241c689eb08e2275c4ee89df137a276c47791130b0614e438792311a762762238d72b07120e2c1c6884513ce11c44fd8a11141a444cb2f8a0488e321144f390c72eaa0dc4b9584710b0a1c3c38689ab13f2265c49388f90e9e233c2a080e50f5622ac438868924fa10bc087821712411c363878585218e5d541b8972b099e0e241c5853b0b2a222438689d311291c3636686cf267e1e6c9d4447186e25cac267838707120e2c1c689f51416265450088f70a96160c2ca80e521b619a410d8ca71102221c921917311221eac217843505361c34088906d08e241da422d755099e0e1c18089990cce21144fa8a0b132a23dc2a5821b268e329c92180b522c126665088a0d135a26624f5c92b13ce54c418089eb0cce19ac4cc49ebaeaa27aa500c389071a1b343678a00aa631624baa83712e56133c1c4838d13ae27744ef89bd13b6444c29c870f13b2531c69dd381110234ec4d049eb92ea21164f5853b108927ae1b8972b135654c44fc49e7aeaa0dc4b9584cf13c627a44f589e70b06444c29c870f134616543678889112a5cb63348301131d5cae2eb85c50ba61734a8a5729843e06a4b9453ada75a5cfab63c38d1e0559760128017249a4a6c069539f84324e7a48dc7711235596e9128e7e93130dc41ba8988926f039c0728937218e24b23fac76f0fe9572e108821711c124660478cf4920f175c2e285d30b9a0e241c686cd0d9e24649c08906ab07163c10684bd0ec9556e10c955aaa9b086c8fb54b18f0a304a4d5c389071a1b3436789aa923b0e2c1c6891ca4130d9490449a387120e344d1938113c94ea61c4838d2eb94cfe1c4838d130e4e044c952fd87120e3436686cf2e9d43f61ab835903f21d441bd508b899e36aa500ca01270226a2778d5831105286615c88f8942b0c9caa64a078926422a4fec48f1de108be34d822e93a7199423149c98c2e43f24d9c3ad2515249e333866913d2431c4cb44cf924e52c4267892689a3039c07289b2899f13444e4890f099e245a4e4c4d309ba271a268c4d113fa132cae543f9870e0e249d483f8924f2724265974125fa249c5038a19139a13c44e94a07870e0e241fb890e924f132cba0892709de13cc50a492789965d0449084ed124d272699f8a0313e2132c2eb85c50ba6173448c84eb09d2281c4e495cba5d25d5a99fc9f10bae17142e985cd267d25e62eb85c50ba617344bc529180fa4a42268c4df09a2245aa8dd0c7132127f64fe84d3124d52c6a5889f92e56245aa58c4cd09a6248299fc4e512314136249849f20990fe68f183f8a5fb132ca8d875307120e34864d0c909854a7e192837aa47308143b24c5f870e0e3462f9735092e12848444eff85f6) (ReplayFast.packedGroup 6 0x49c8d5839a811b0124046410b8a8a156c2a78c6881b739e482e81c11dc9022e11b82350e3e0d7a014c2150aa602e408540258a6a14bc38a857e803f49c40ec4017804a036c3c08017067e5ae42e9401792a219642678dab05aa00a400b817302ce255400f808b13e1007e4aa8017099e36ac06d8173056e0e4c01482d502ce14040b8801f13f2022e0a6808b01b61bfc76f401f92aa133c1c58537003e0e1c91294c6870f133c6d58173056e0e4c045838707124bbc9bf43938a0a0b542eb85c50bb61b1215bc173056d0e362378f02871705cc1c582b682e7133c6d5801f0116036c1c4838d270213fcb9e899f138e2734487816f0ee605ca1c5d4650bae0b5449742b792ba005c01482d5099e36ac06d81670a020adc5018a0b12421d3c4fc43018106368215bc01f0ee6022c267897112da24140b88173829a4e7a00fc4af056e0e2c04584cf12fa007c1c9830107f20ae447488f511ce237c0b9824d26990fe650c80db0a020fe200fc97d095e0adc1c5801f057223b200fc301003e17341308387002e0e2415c88e9011a239c1268dc71ba20f5c6e244af8206478c9818017003e040c046838b0b9a098425784cf002e007c081808d0e561bfc06d42b780ea4c0c365801f07161734130838909a2273c487899f056e01e44c5824d0dda3f0c13a920d1e411bb61c5899f139e0adc4c5824d071237dc4e2879b1f961784376479b870e3eea376c24d0116036c37385fb0c3a225c91e878b0fee505c1db44d180ea1342365c6cb0dda243a3a7c14d08de5b1a012c017003e023c014801f004a005c268895a8717036c19e838a8ddb020446f46cb810601f447644738da211ca32cc3d3003e0e1c00b8389123118462a791a28bf3037c23545d3870e0e248f183fa88e31ce4330408b92aa0c94238808a89a30e1c1c48cf4895f4834ad74471ad76036a045d1e301150e4eba180da8117133c395832501160e2e06d878106020e2a0cdc1fb06f5022e19280db06025abc0cd89890116036c27f84cf2b960cac4ce89a711d226944c389310b0e05c403e80e5033a052c998408b86024834905801f002e022cad4438b86f607ec905837283370c9418080db0f02304c0cd837b03f60cac90589a506e71b6419042638eda16620cdc3250336036c3c08301071a0e2c9448029003e0e1c2e6801702c60dcc8cf837b0bf215f40fd839302963bd478a972704c609b47644393899e00a400b816303360e341c59289233e15f462f80db0f020dec111820f0602252c4968941128a1ffc47094e509fe2214440893d10c645cc2378171095e1d2436888ad1262092c4f643738bae0c94497819b81b61e0418080250ba61c5c1bd81f905160d7206dc611071a0e2c4609289033611c426882192e561dc41b984cf01b624ec97e85f914ee235206dc8c12a824d8415e847109a25cac2678393265623040d4954126c21c5c06d9539134215dc67443938ee21b3c0b78d2883375cac268877108e2550406d819b099e0e4c4db89b51b2a24cc44289bb10c61964913832f2d42227a32cc471033605bc0b8889e87270e341c592892e5613443b88471099e0c043088659072627d4b9289912ab20394076879a8cb35cac268877108e20dcc267838707124b4c03a96670e55184623883372e5515d62c286ca89a30dcc4bc447186e6248426884710aea5504b95838707120e2c30883fb0c2e248c32a811908a1184648b972b0aea11c4aa0892b128e23f410a8373126617e4483910a8aeb066c48595410aea00942e992d706020a2a2bad54108e224cc1b985750bf227d449d853f13f117e62fc85390a9e25022fcc9450a8a282a2bad54108e224cc1b9972b0aea17e449084cf0ee223546ca821b11c117e61b9972b099e27d449d891b13f115d60cd890b110a22dc1b995412e56133c01285d312421dc448386ed06021dec94f81f9051646e2268c3730a1a422a238c0db0052007c012801712210dceaa080db0052007c012801706e611c4488437387120e3430895410ef213441b984fb21911346aa080db253625821b9c389071a18449c0954101b65cac26786590ae215d44eb85f9134223bcae589350b0a0dcc0b7832f09a21b2e0a595468cb3550406d865908e2270a32cc01f002e022c32c954101b6066c01485c5070e1b2c9d689b513ae23bc3e8807f02c61ffcb99814b1b3d1b2e308801f002e022c32c8389071a4e04aa085db2e5600a42e2874f0d961f440b187ff0296211450688fb0a8a01fc6cf4845870e0e2430a909f092a3bda365c19b2e5626fc36588ea8cb3550423886588d9701fc36547ff8052005c0b197308fa315d49b0822103524d7c0ee4659aa82493432c4611aa8211c492686110cb3036c49a89d70052007c01280171222058c0a596c68c23036c4eb90d70bf3036c0cd838b071a26d494489da8b2b11bc1cac4af03d6481a1c9c3750ffd0df6367884481b7036c4b6819b0bae17141c3838b071a41d48508393072a126477e86c326be0bf48078f75246e415a06dc5d70b8a0df406d85db0d79036e06d840512e9036e30880da86fb25b42ca8537111a51941be45958b2a066c1c6838b251225622cac0db033619642ca8915080a24722cad72b01b619643e8896d0b2a21d420285f9134521d62678389071a26a49c088748fa3282c20289e88b2b5cac19784cf0ee2)) (q (ReplayFast.packedGroup 6 0xb1a14ac43b27b90a4e00b82910e9e483a13fc4e909490896108952a83ef1dc490141bd86ce520a0ccc3370331034e2ac8ac681170cbc8f34027866a51e2011c4570ada108200ec305002e0074013808b0bb208c42e380230baa08cc2e781bd019e4a6c2bb93a703c206ac93880d30c7a114c22b8421277234dc9d9966314ea3f1a069c027003a022c0de8577274e033c11b823523fe255c06981ab12e61c3c94d89770ee6160c86f874f0cd20dd42ec85c70baa08cc2e7868925ba22bc36488190646254c36886cf12de54540fb966b2d62258a0fbc237046a022c8ff89570e1e009c2bb8015275625a4201853924f906f64af85d50b8e034c340865d046e08d404591ff12ae08c40118233037a0d147d190171e765b64735913704ce37720dec95f0baa171c06986810cba08d400a8ff5037a399c21a88271fcd06f611a82311e6608cc7cd8023226e099c6eb40d392f60ae400e402981ea440200ec8e3004e022c14c8777043e58ecba981bd03ee00a44bf89730b0a068c3a780e506ea007400a808901a62402014c74f01ca0c941ba8237046625fc4b989530b0a068c97f896f005224020fbc027037a007400a88892ce602244a9874f046e08cc126894f12020afc03e8dc081a7085c3e7834501a500a626f8171042e01f499b40279252009c04580292536563c00b808b2536257c2ec85c70baa173c15c865d03ee04244b195e301ea089423341f792be08dc11a808b23fe255c3a785c70baa197408489730a8e2102014c8e3020600a43cd41bd846e08d404591ff12ad04263bc92b48053022c11b823523fe0d24013919f064a084c3a780e5020608dc11a808b23fe0dd400e8233002a59c444480890052266c4e089090d9e093403e816f061231d440587ad03ee06f408440298206007400a802701122224b3882130e9e08dc119819d005226bc492824d00fa034c1a28dc08053009cb3889530206007400a808900520d1443a80d38e9e08cc11a824d00fa36fa014c5d90b8e17542e795170e9e03941ba82371a1a1f3a013c02912ee009c2c18929042a08dc11a808b23fe255c0ce874f06ea0d241a28347111224044bf877109e2034c192833912a61b3c94a87cf052e224a069c08b046e08c42ed82fe804f25dc2c18929042a08dc11a808b23fe255c0ce80290e9e0dd41188233004e3c7479c82950526034c4bd87730606254c46a85cd12fd034e118801d002a0ae447185d31201009e4bb8929042a009c069827e853708548cc427f84663eca069c74f053608dc11992ff12de0ae44bd877311aa24044bf826504ce09a446c402792ee24a410a8237046a022c8ff895700521d3c13f8299004e1d3c069829b849a254a069c23704664bfc4b788d5120225fc132826704d21dc446c4027802a008c06988e3125208dc0458723004e08cc7cf8e5b0172257c32a8fb90bce49ac16a82e111b90a66b19874e8053022c3a78299057224a44bb88e301ca233c36587fb05361d0433280291022257a365c2b911c6233c3a780e5125208543d68110853308dc11a808b23fe1d3c14882bb12f6088c33491c305320d243654299864a1d3c4448339120225fc4a9824d02de1b3c14c4305846208ccaeb408b8e9e08dc0138233046a0054045889f130609343b583051fda0d644948705101a21d44a78367029223760b08ec0860b022c4c1876b0e9e227c12682370466255c384880d060a253c15f8f9e901b1d3c126866906ea08cc444897f1202185c367938719f2203244fc8dd113e254a46ec9530e9e022c3348375046e08cc97f89831202255c4b7876b0e12161c46a897f0d9a224c45b8617066e57d246ac2370466237a365c231046608d47cb86cb1e5d022e04582b912f5227e11b8233046a0d641ab875929b9223610f92e28117227c4bb874f06ea08dc00e8231046608d400a88d51306238c43a876d01ca086c044888d11ba254c126816f1b4a37046df82dd068a253c4ab888901163fb44bf8973125213c4aac48dd8bb208dc2e385d50466173c97f896f11ba545446fc33d235d23760b883370d9a527246ac8e3119f01f443a489f913e260a460c5652739227e44f879b8f36223244fc89f12520d9c4a78889265d227e3a7829105760dd411b801d046608d400a92ab1fda584c1828f0f2ce22224044895711c625cc4a9890112fe03942c281a3049a01f410b87cf068a36fa444d5f71111225e30b868a911b08c411995ba911308dc118833f2ca60bfa1a4c94f12ae0d844944305929e260c1b1895686070d241818305237521d62ec85c70baa173ca8b48459cbe577c72948118eee4c4a3ffcf3b1e920b6c75947d18ffe28243e889428fff1ffc49f853912711ffe29f854f13e51f462a289f68e9f2534159874e8f971594210479b803a0054044474f803a08c4119801501123cda395ce631af235da376c207056108963aa85d50b8e19741129397023e0e8c8b346cb84d23f9232cc07d0329176eba996528baf085c03e818e8ba7022403e8dac8b9b185c7af408b836a022a2e2c677056114be19c8c1289a30844871855510221f2c444818d04c5133e3ac87532eb60d6a257c3ad107e217c22e874927110fe633e9568872712cc939405b86b60d5c31c805a871757d464f94d487131bd437d8764870f075c053927e86bf128424c903e856f1b543054173807e) (q (ReplayFast.packedGroup 6 0x47823b1c05922611d8602c91d28eaf016484a46cb80b21b2a2fec059222116d602c91068b1f0164884458b80b21d92106c0590419160602c86a5268111ee02c82330e5a1ccc32791d30bb1016602c8d611ad2521423d826d1a3d01662c08059095217f22c0cd690b0216d413682690fa2347a104c24d292501662c5858f019a223c10484cb00b20e3c3ab876109222ab48ea8cc105f61c0a104c2090b16163c3b1878d125f13945f94831a7ae532240fc1bf20a50ebe02181190753464406b4397a45e00e49eb422ba53a39fa02fc0e7105d016669f91d50b6a4ee46ae8d610b6a529c6a685b500b2359489380490be20ea46b490f719460ebc2498127070a00dc23d822b07a608242c7810b00be12a41cb8831001a2fa468787b7013a0bbc1288d1a8f1b08242c5858f17da2fa426c87628b6b16d46b447638412162c2c78a9b0b6f2a7c2668a9c8b6b1d8c6424591809a16d2233c2f924ed0e762e586c2804f2a3c0138b68841308242c882d500b235941ce85b71a620ba465e83af08ce04bc0b281d7192d16de16d8cd8873b0b6c2c882d500b235943c68c7d18e631e41748c71025e4f1c1d78c6e85b70b54984420985b6164468082090ec211ec125832121c20e7416d85911a021a8c16a8761041211ec1258321059e004c41d459185aa164416f82dd00b23594a688cbd075e16dc6494591857a0b6c2c88d1518da061463e878d9ad21d8e137847a8ebb124c1cbc3db072d164616a8cb500b235941d785b7193514fe007916a85b711ec29f94d105b60b9416a824b064a34142f9876104120c84351858da76a0b3a29fc47b0a7e0c941ce453f864a1d84104824b064214fa27cd62709f114fe19290e127a6331c16b8ccc873b0e7429f8cb305c632d229fc2e705d234521cecccb195e0b9466643978952042c9fb93be82c301140b0420ba93e1082102c2ed06160d020ffc03f2439042e254914881d7178401f839c80b307fca42847b1ad209b423d824b0ec2082419081ff099635a402c858d125e042c2c880eb0846162c2c78d170bc2141c49885050dce1adc1e9853f02ca0e5c65e881f15ee05243c68b230c3a1dcc13794de83ff162c2c7875d019a1d8c23d82091ad2082c0ff820504da348a3b1c7630eba11ec6b4858b0b1e09bc0668c8a8ec71d7423d8d690b16163c0c28269019a337a3aec7570ec21c0c3ae818508f635a41348cd88ebb1d5c08586b708f635a429b875d0ec649dc39d458d8b1a35a423d826d04de1d8c0748c7a926324bc2c88a6c8b1b35a423d82690b1a1f460c28cd88b1b16343ab858b0b1e1d8438180cd1ac11d8e1258cc504de31ca2c6d1db1a920fbc23d824b0ec61d8430580eb0216162c2c685910fa214dc3ae8757002e193c39d492f8eba042c3ab85370e7647546ae849701d624bc2248d50925f125469f410b8b22042c4978c5c8217162c2c6810b126214e42a18b32926316342c5810b16621534597492f8b22162c2c6892f28ea2c8a497c58b0b1a32da29fc5910b1616345f68beb0a7e2bea495c0110042059a2c8c58d0b2224ac496853d976a14f45d6492d8a9a14e45e1492b9256162c2c7858d176e2ef42378bae925714dc0ff820527f607722c8c53703fe08140ee948901d6077c05a93a70eba1d5c39d863d08861954224892b0b1a16446ac8d3f1aba144424a8c4d18b64bc4531492b81d6081429b81ff03be1d743ab873b0892110c0ee94890b1616346ac8d3f1aba144424a8c58924f1b343b789c881d7162c0758b970b1a03ac5c88539172924960b8939e924714fc2aa8c3e924324842a78c2c92432c4429c8b0e923717442e1865c81d703ac6ac84251a7e246c0758d59085a4f8465140eba8fa03aa48ec00f283d246e0758d6d08563562075c58d0b2245ec075891b1a8e10dc64e491b886210cc65648cb89c636522cac56724a5133e46588191192218c2ca431fa2ba21bc44094fe83370ce4267955d063e1d440cd49198f02066cb4b49178d22591248ac64d0ca61762488c33f2b9d243e021931692171ae435885d8921304bc17a8166920f51cc169415782ae05dc2614905879e33d2480cf1121a23bd247ec0e5105d23ee3c3926691f3374c6108a8d09a62eda037c06f1a1123de0da871f274612241ad48f5a7e6107c31b873a91e7493428348f1843e06ac6b8856f25c123be07e802a91db1a84a5091ca91d741ac882960e905f086c9004157898234d436d82ce800300040048156876b20bc1da48e9ab16583c84d48e78aa23dea472c21700fe46b4aa248e380a64eea470c6012af1005e00b96fc91bf005cb164719802e1c620d7c017035d237600b969491b3005c97548d5802e4b9a468c0172bd9233e00b95fa913f005caff488b802e4a32444c0172c2d21d600b95b8818f005c0634841802e333a406c0171a71202e00b93a08ff7005c9c647cf802e3a923cdc01726311d0600b92148e1f005c8fd46cb802e4652331c01722e9078e00b81e28c23005c8b645dd802e43aa2edc0170cc500ae00b802a8bb3005c2ee45d589ca4d9a15fc81d104a21443f18e8f057e48ba2e9c5651115173e11b8233067646ba2e6c2692185171e78c95bd1b4d008e0118450844b139411244a5842a1842233c0451dfd0d2610c92c6868f0864af743058852591a181c4ff2be50b1e35488d085331c54a81429782ea) (ReplayFast.packedGroup 6 0x3b9c7ad82e120010e5e21783969acb35946c184271b19359621a84291c29358636696d0962f164c9b88b169abb1e6c4a84b17986a15342a78b1688171db4778840a9ab3386c84183e5217d1d0632887770e8218449644a05940a162a6a8cf3b1efa3dd4799822f1eb10bc602882f0964b0974592825a9a9b19cc3eb4d4984661d644f987569a8f233c396858a9a7f02bc20d4d3b80da45aa69cc4cb1a6a1352674cce917652ede0bd88d88a632d9c1268b4089ab337c26a8bb71519138629884e1151a13a45c34d318ee254cc4654d29a0d60fea691c7150b152ede26a84dd176d347e54985511505346e337801692df08444b74d1782ba057c0154d15843a033c08f4d0f8b26141226accdf09aa13bc5444d09a3523cda682d0611cf210d48254d019a0234147af82711bf5341613982771b5934068158f4504ea37a267bccf71bf609ac7db4cf784ee09b46e14ce99522052c57949c7809e111c4e34cdf95022e1c26c8b8299b31b345c94ccf9e9a410c13a8dee906300e44184ccd849a0c243fc923c999719b4337890a998f1d8412e4cc59e0a3dfc85e90b92b36428a660d2ff20d64e0265ed1cf176528ae4708a2a996f1a4c8c78d18996b10eca174cb38a862ef2657ce9904ea3612656c3df1b65329e00e81df03c2011446a49f187820f0c4f84ca3840202cc2ee4c9f804202bc4de494f91aa253a63ec6f718f932761a9813705a5326e467872d122d325e2f586bc856f0fcc15b4c938bd631ea645c02128b532166f8904704ea3d3a450c5e11142187263ec955121530e6938918914d930be2da8162937b1d944de4b21924230e46178545162524865908920818f031c98e4c7b92761af24e7c9cf0a0d24fe49f960b0bb131e601f8e3298eb1b7c30546db8bb6541cb0586db1229280e36f8a0298e73e9c7a38269206531c613682731e3d31be9028e5298db17b49ed4c699f3209a47f54c5f8ce6541262ec2310be6242c1214c5b8ea6519a62cc00f003244ac1224c3f8b7e1724a288244985b17241e84c218b6a547a5f9cf231b6120ee95e90fa8a7f090c41d85bf0a7d2fb6210852308ad06be05781af08412fae25e850697870bec9e34bad89e252e2598c6390b150cee2de86d906765c4254dc34f15352c962df940e96233e3c13b8db6961f192c3288611143128c610b8a3095ef18bc8804ad582de4f8c9c34ad388ae1594a4d4ac793e60c8a556c0ad05191bc63b786f0953f24ec3614a9d92aa196a46cc0c511b12a6e1068133133529de2f594030cb529d632b864f13e5278600c89e094db01641e84a638d4a4702527c413220128be25c8506945701641e74a1f80da096a50cc9f30b1528463ba8934941f1d841304a0d8b161d844f9826094170c4c2c54157a29a055a502d2c90dbe1762501c3c10c150c7e2a8831e940323848c149ff8d4a48824fdcef91e0127e671d8e45084e38f24fbd36b293527d647083cc93e71b8436e85d893e31c640d7853293db12e490849eb8c6e162a4f4c4eb28e1279e56a834893cb1bdc37e858a93c718c42ec49e1804205fa0cac4eb029a06524efcf691d6e12847c649dda73a141a380c4bd02fd1be637c87010b15276e1d3953a93b3434483284a11dcd275e33087110bb12756880960f19e9274e4aa87370cc1273e1fd84bb080127362f794cc9393181cb9d49c78146544a012c4b7004a15ea4e2c26111aa177410649c3840627060fe81dc937f07540e7820c937b05fc10644718bd611c24ddd0e507f526e6399893a936f24ec2ec49b586164fd24d7c93d01ad26b6a3785eb119d26ae08d8115041912ae442888110c621bc25584ad0e8a07ac28b49a98be25c224d3c9a71352287c0a78a1a9353052c0a68a2a934f28945278149145d269683893fe827b080c103813c8f9b29f453c8a81150a1f3454449a38bb613224d0c0af0419267e2ed84c2933b00e4b77498f8d9e263a3cfd3ff2d0e1e7a4cdc88f059d266629589978c6e1082294c529247110567c28f810e4a3d62147c355051d0e5e04e839685cf06bc20a80b285b3265c17382d91da9265e76f82e11ff126567c081c11ca506c60d881ad0055264e83794fa93235654706498f849a0cb4886498d9016047a4c5c21901060faa4c4c4af27a9261eb2b952883370b140cd4983a3da18c4228439387de0e4a2d3c7790ace169a4bfc5e9297925f614982b080db01b4034820c92f7080c8bc90dd0cea11a24bcc13b0d5a51124bbc063010a1d8e030876292eb047410649738bfa072c1064971898a05dc0b3496f89d64a1a4b6c4f10ee252bc88a970a92d302b410649658c2e0cdc37748d38e120d94469496381ce199c96d4961843e48624afcb8916fa18fc5c6495d8bd650c4b67869d0d3e245c32d495b8dae13fc381406f8dc605f499a97050056202c0d8820c80b30164037495980b24c5a487c059121d238602c88e0922f016448b438980b20e224abc0592c1103de02c80f692ab0164b86495380b25c524a8c0592dbd1cde02c8736929f0164a5d494d80b24c6a4a5c0592abd252602c91b2928f0164b3f494580b25a2a4a0c0592945121e02c8486927f0164b03493d80b2559a352c0590d4924ee02c960492730164ab5493780b2492249ac0592c2924ce02c8cf6926301648a2488f80b24b0a3e8c05926dd1e6e02c93768f1b01643cd476580b2)))) (q (q (ReplayFast.packedGroup 6 0x410c81783e513f545b68a0916ca39f2a3c19b8bcaa28352ac3c091410e0546ee8e7946f0daa1df4ae191b5126a46ec15a825d04d545b68b68b10a39f46ec15c82b5239e5b8c6f78b1104d646a48e9d06b1c1e2a0419b8b8aa39f45b458891bba9564504a374a01a42228042e251b3971e50dc9208daa9f572e6c19b8a829b9b14a410649f3a0de2a441968a7c879727cc19043c9a1360f241e586050641333ea30952d056109ae7d5826b199e37328d6c67d235909ae136826b1c51333e13b826b1fa92c465888ccea35b03fc158491fa7a253b4b3e42898656300a143c29f2356066c144891f050d265e0538996a3570a7c94751a58b1623843725199801e58fa8cad36b057533ee2f085e5209104aea8f8cfb025a04ac4d5932c9843012c610809285a704cc169498180fa085c4c04c218236045461045d7a532175a845d08b220e40dc84594aaa3230ad4835517da07637ac8bac2751e91163e08a858ea2db46a4200515d9d4a50c28a8c2b1057544ae05290eb85465582845d08b2b8646d498490eb199d443653d807d1465422e88693092b5e44ac87283fd211623e2895d5c3236a443450888f92256448a8a2c7cf05750c0e18188f8a2831b5c47c5131908200a2895c9a908014436270910d206d2ac6b538ab106662a5a890d12321ca1304261860728d9444636b946ea21b4c24588cb1104e209cc71451098cd255da883d6a715220ccc53d50eb8f0224d487590fb86620c9c53e50eb94f60cac5a3504f82660b427d7c2cf229a5c02552d6a706662a92788cfaf1ea93c3642084629c8f39640df8ebc9567571c7c14a079c8e06fc75449fd93a21d92480d0d1120212744fe4901a1a2281c4804a6b956602e45354ef39de63c3424a8f1093b327648275089892e4222805c45708a214844cb4ea58ba23a92483c9072afd2b4e56984509fff3ffc1708ee49f933df424c8eb29aa3402c6a845cd8b9a3f32745c76d2525272e349918f2ad11f6e4e5842d9d1610b230ec61d0fb6436a591c04503a607344ac48bba17e3f241348f8081a7034c59147e9ad46185c3f488bb0de1438e577819d16ed29ce59684d314e542ce27f95dca0f317248eb85c49d8b3b1478482691d653fc68598ff1214a08bc8094a69829e0534534500bab8e57627f4c087022e25327e0c2691f813bd6805908920f208bc7f44e858f2e3d7a630c7730ed6318271dcef51d0a070c71d4ef5838a06fc77a50db9e0608fa86bc7330e5a2862864c6bb0d661762863d45522093a2e2198e8a8a2b067c28a50a18402599284fd1052421425649d9406a11f1194b2b867519190ea602183a8a1171b5cb419707135141f617490f4a0ef16fc90d4a95952a2d6a838d6a50a0d41be19b832b16d541b601f921ea0af176c26283f30991414e89183f327013c8e15c8f230cbd280e50186109ddb2454337860a9cc310d47304a95866e2a524fdcb8b0c2e2e224fcc9f913f610bc21a8eec97ef17ac4aa872d0cb52a865fb8aa109b22fd2823c9eb083140fe27294dea06735042e896d28a5314a46ae502baaea04ce09b813304193e765ad861b0c2e2f8a606cf9d1819403e4f5841e954b0c9c55250059eca5a7c72950018aca51aa691c77b1a453fe6aa1893a93d718cc4f54fe58c2e2d627e1d5052cad3ede31986370df110b6740842d20e93cbe8428f2f214d3e9e49a8a0e9f332df45cb8b9915060d1c59c406f80de08dc97f492f89a624ba7cbc6390c6a27927c6c331150d2a561968a949ef71ce453b4f4f8db2255279cce450cbd24fe92f893e9e0701047814e97a0ba3a5c0df8f069e5f10a474c4e9f9d3e06fc7884f23874e1cda790d06b07ed3c7eab48f19adc2162a4c1c5c90b8217444c14f158a0e44b49e1938098f300ec63c4f03807200f471d4f01951e2ee42698bb09dff3c1474a81bf20b525b66fd8b9b15062e5c4b68b609df3185c5d94eeb9752017c5e347cb8f96115a76cd04f2b8e3d6a6a3c7751a8d3b2633492a098fb1bf463e4ea58b86196a735d08f2b8e3e32733d0812b8e3dfa731c84108d1303660786171819396e292851d089d39162f5873312aa197271ed1a50ec1385600991dc9c1b185c52f4dfb9732185c5cd47978f2e0ba416e8ed88f2f40141708eea813f206c3cb809e92ef00644bb447b8cae11ea40fc2e9103d249626c89248cd7156ca8044cf8a86133a1f4c66b07d105ce24c81728bab08642ea4df78e225c6246ec01d11b936b61088dac8abb154c2ae4d498ea635220cac3350329262e277898a93b70ae44ed4df18bce191a491c553124537a635189069ba308548a84c7f8d4631fa2cac7790b29232e3b888ca92330cf448c4dc780824e3a48ac01d12290e1e2208386993b1aac64e4dc38a3610e42e0841f0042170c24546518ca2192c00e85d88aeb08442ba4dbf84224982276c4ed20f91ca61b387289b6306a4a2b4dad82e245026d5c76f248918a61c1862891870d844614da78dc64cd2406c01d10191feea9b87fa90eb007443a4da58e1e182a6c9d2831cfd2cce2ab8b329b1b2c5c2ae8b229b0704041064beda2fa42f23e5c7cb08a127465f6845090a750d442995549397429474b84292105247e2e4801922d5243635694a12265222ea9b888a89db27444e5891f09da24326bcc4cb2b0935b600e880a8abb15642ae8c6085930b241ab4d699a0e) (ReplayFast.packedGroup 6 0x19144c8490189962402155c06905551aa631686a8a05f1dfc81742af8c6a0aba4ccc0af1331278e11a89e286771d4419d49898cce26224e2c233138927561e989d4804b080401249278b0e249a1dac38107692c3e3bb8b0e93cf13bc4f34973809625ca93fc4df26e523d605388f49a63138c698527da57e077c0d393648a932f245de854915dd49ae52783bf241944262aa8bae96774424ba48b3a8cb30cdc32c5261ad5a141a8f3c201040e479a71cce6f038a070c71c525f949e0f42869c2751d3140a61b38bb482d300440b44e97a35e434a06dc0db1d2d3b760ee81a503561232737cedd2052070473752498ae60782863c0b9147d32c631895192551286e65883fa859f431c8d642cd8432286a09bc2cf059a04dc8dc42af855e53f2922c04b2842059a921c3bb22054906af58506a3bb1d4c8ee469580761a5291bc3f70802019c8f9521f854e56ba2a9c5532e713d5e30b86849d833b047ab521da3064844158521b877a19e423140b3834e02ca658d0e51e6d03f6882906b01f912c626f86cd02e232c42585215a42a00dc01e8e52a42b3acc01c8e3e81b73ffc06d42ab8556096a85ace171efa09d485a521380265232907c20308d206ba906c0f908d1482e367816f2929293e01580f9149d1a9e30286a68c9307f432448df803a507446f52058ef2494a76cced903c147ee7778f0907ca36628e0d1fb06813ffe0e181c51c7d2706234897b13813b567ff82e905ba3b5284fc21f11b9253e0af894e9e87280c5024d53a646354a78cc59f1e313bd684f83fa9db3059c09681de806b00d401f8d8e924348048cc45419ff21b0a069c9210a82034a07ec46508c603f4ae04d8380da0c446c14ebb840607f40ec4d918156516a1f3d56d1b220f841f38e009b2342141f18e1c99170c3418791e3247208325f1c2691b212f5616f8eb291df0b7480f47218e42162a07cc0f911dd2526099894893b324044ec422f9db208bcae38ef497a306fc75d416b82d651ea54bc4852382322ca6c4a4d97a22a5c5f18a4d17aa085c9484f1ba3ba13126d4cf431e3609bc6d45203854a0c44900c1d3039a08328fdc5071e6b4bfc79a93808e431d8433f46a98e621aa439051ed8ede263a8f3c0b30bb52866872825f143141fe1bf838520fd478e1068353209d457e2ee8322a0a31c54b8f4e3d837e3a8a501c75b14052c8671e916a95573d74ae3905081a724840698b2094af2aac03e8a56a267448c066493fa1ca131c3a9893ea0ab51ccabf835906ae1aa4a504fb18c2e1a1a6c6c61722bd150659085410ab22cba07bc0f70fb530d66c68c349f3f466412d4529a0d6097450f87d70c0e0804101852909913dde909825a9e6b55fca399132993b097450f8c9d0ec108be7c38f351eee08bc79f4ec1a0aa09a47d84ead9f3e1e5c7608eac9f3f1e5c17491e29e634f34060809d1e613b0617082691f3d3ab676082691d59478e16e8ebf84d23afa8f0c03b1ca547763ac875f1409476e9b590e52359475672a8f6908523dda748d1ad21ca440a07bc62f1d2203dc1fc51d391c21762725cf5d1d5a070472551cfab8e12647be51bf8a7239fa6e6d0e507ed35de6bb82771cad26be0be86e31b9a4e02328c1d1135d190e3288642a34f469c70584371b0146ee52280b915dd25a658b971d188914d6a09853490ff21fc2d740a9815225a28d7c01326a944be49e932ca1fb53ac5be502f8dae5242531c01314c53a4e25c91a4841f467c1074d1ba16e12647854c5d9d26126471f426b9a3624c2107d5af04d649dc107877d2b5e1a4c336866f18b9346e00e866d1a353bc63be801d0d5e1ad4387869284d709ac10791af05e656ba1e2c3bd078a1412665d1011e1a03f41e74c3f8eda3bc41314b5dacde15e2135d02f041e57dc13582b5003a1adc66583890c5a242cad695af05e630fc87e8b5ca05f083c67bc01d199659025aeccf7205e44bc1958adf06ca2d72897ca6520df0d9453f4ca395c60d945b7417b82f6328a703c4351c0d328e07e957a96632cc464049238156107a107c20f0a1a46ea328d12f0731083e491820f2b5e17bc21183fb0d221a3c60991eb237e004449d8ca30c96194423883bd083a1f6a651c4230cc2108c317857f0fb52bde1038ca2924756b410795af0bde1a3c348893b07f6473c1bd81fb03fa41bc15c801d122a176457b8922a0df181419089f29b2718bc2384b9d93721cb44708650954b5a9c54c8333157126469b694732a1d248e5418b9717362e3c51d891f80fa21d63b892928a671144a2089d106b9083e62d8aa5056a1e141bd8c13041e07e40fd83212b5e247c98494ed231e1a4c8e788750a66100cad6906f132114ce1ae916708a215fc2998ae5172e2e6c5ce8b711246364a48fc78506f607e415a891f26092a9667f95ae944f084c5134a1b8436085450d46eb916a1baa4c8ca8d152629e4542899114c92a565528a94a39f132c6fe40d5927a03528b6c5e7283208fa8a0c6a50909422e30c8bcaa05f2a4c1958b6c9cef28ec5418b9b173226045c74dfda31609aa551c32d154537be3b08d3a8793583c1e44d7d82660b3a588c3e71bf901ce1e180728d7335f473b82751c9109ae6f7908b0d7246d4ae19141162209ac122800f0f023e9a6f7d14123762c4413591a922da37bc8e7902f1c525b8c15991d2a05f18644fd4def9bde)) (q (ReplayFast.packedGroup 6 0x1440b3466380a2007478782230cc603144c6466380a20074787880b05ee0de415982230cc6176c90088ef02ce0ce4294922109ce56d4929850c91df01444778f0f85660574098812f19820d0437f8f0ea0cf43640b24f8f89e20864b2d81929e1f01449dd912306825c040b34c3983ae04aa4a5c051044625321aac94b06aa0a3c31a925491df0cfc0b34205844612e461c40dda016114406e858a80a30114159820520d6014479b4205808a012c98e80450096088c8c49323008a0acc0288053001e3c3c8f2932b067234d415c89fb09b656d48338f8f1c1e08144778b4aa657096c27395b4a3cb3c3c991804505660144007833d2bba096cada918b09a93c3e02282b300a2003c787833d2b553c3e78793230a113c3e991837900960acc00982b901864cac19c938102ca3c3c8f2532b808a0acc028800f2b554c8e022805307f54b1615c92c4a6375a3c59a51b385722e6c5cc8a8323662e5a142c625050932e601d8cb9257131e67818c78a58b29ec5a58b3516b20d1c5ab4fd786624dfa4d1c6d7134539867308fd6a10745bc9625075a10e41d42159082983b10c4ba84541983a15028bfd17f21794c660488dfca62f1e6cb6a53138ad24e62982d53329c94c0e2bb81e0a5fb01840804e1187c60f5470852fb8626097297cc2130172071a978c26f2a194bbe03689c8a0cb439450f82012bb93d8e28695b48e430c44189820d13321c82773c3131ec538a62868e2893c7278c13a8e509d3f1dc49774c3f843230fa31cc639051535b697383fa82bf08740ef815d02be35b273dcddd202a0f948044e419cf6390474f4e7b9dce39ec0e09064a5df1dcc5e54c638e92318a975d3332a1148861e19220803f087400f4397872e3a62973c3cd09f60f421cbcf83072e430a300c6012b3d4b8e1858d7ca14342844a590a10fa147b618691eca5c34bfc0be91eda3da083296ecaf10ab22ec2288c5110856027a910c5db2ae130b607880f5185a5ba2827d04f064512de25b92209af735ecb6c8de6a3cb4794aa1895096bb4d845ae4d6d9ada4802889cb9316e22e6c5ca8b9722262e42963c57d05ce15fa809d7070d891bf62f886fd1f2e26da6b2c8e1079d278e6b289e29f67417c7d9826f1be93fc6809903905ae3fc291ccdf90de114ae057852b24710a3e05692390c720a3a7e8c3a7258d0e5e1cb90a69f7f18543774ecb9d963f4424c8fbea5935a948965285a50a153c2a68af4a58f1acc397873523494b0e396873323494ad639a872f24714aae397858aa53b08cc038802aa50b2f242ad8aeea063387c13b90c29b7317c4b2a472193d61c821afd03106be3b82642c0af083916fe6dc8c848a5714ac20f439d8b7e0e72505c2a7141547b6056834f28d2413a8e0d1dd0991453e35181368fff04cc3ff4f639ec6162a865c2e91ef1422e30b898e996332c4a664fd99e12026c40f4ca399462e3278bcb6b250a2eea3ffcd7d2a86266a16cc2d90ffd3a9e2e485d10dca27aa104cb5f166e08245bf4ea397362e4c5cc8b3923da2d82742c2651f7d27ee4fd861b211534fe3cb96ed1d092fde2918d3e886f10dc7438ea708623a8a21bc437212e10cc8654437886e10d4849420b8272082a293c7590ea22fda105c0af0a4e082a74dce9b11893c364e48cce9d9b17b4a304e9b9f2209947ec4549a70615225eaced51e762f547ac4a278422289a749d14f061e59ba6ffc60507a11bb63b6859c84ab172412a939b051a1bb26a8ca21059a2c4a603caef17920d945bb4b8f9d363c2c0df9060958b109c5f94a979e2e10d47214a019d9a10d471a49e39c1637fc2178d808dbb2f145e58a8f16d22b143b894de82af34d40ab4159824205620b5ca9702d519461dd8f0c897b0364025865081ef03dc00e85eb0dfe1bf437b84bd0e5a1abc1fb895523a512f607b8315867e257207bd2a9057617ac955872d0e66007425e8341128e03dc1fb83150ba224ec36e86a30d42286433e8c06862b251c2f587cf2c9217644f1858b220a1b8c50040f79d2658f4954837725561ce49ce82bb0bd601d400e84cb07e647049b58e4528c244dc18a831301ee2e3a25ed2ab0e724aa49ce82bb0bd61cb43998e9328fe0f4c00e82d506721acc17787cf0b1612f41fb806711c24694044964913c612fc02187db295608ba25ed2ab0e5a1ccc00e85eb25520aec35987cf0b163a4c19c875705de0b54b1e83770e724e74a3f83d307e64a74283936b28c244dc25e84b528b603dc6a84e93a5561ccc3968739255210042f5801d07f60aec9ce8e93068234cc36185070ba2286497f4e938e5a1ccc47085eb0d660ce42ec87cf1d254aaea1292a98d1e1a442f5801d2552192c32a87390e5a2e7450289dd2c9d4aa63488c92a54306940ee4b8f972e2e3c51d887517354a7e1268e889d2718b47498954928f1b844a351c186f24a742f5834114ee193c86b82a3054e470294ec5eb284a1cb432786b30bb2141c36f8946a53325543905295a3ce5772947c017119e251a946c4911d69301e89195109553301c2698aa8a50f3e8c6ee826f202945f61368f829c5b45f47168e1d04e636ca716c27704e23e0a6dcd2fb1c5a09cc6dc413d856204f44be50038156398a7aec3fb20d6083a774cee91eba0b848015283a81a59d437d86f512a9264670d8f8104ea42fa2e7c5cf1215237e9f588de8c8b) (q (ReplayFast.packedGroup 6 0x2bac0b88ae909a612c457380ed0f524ba4571861913111ea60458aeb15d2134c3688a2905722bc457a876b0c922b6c334858715e61b0436689650c2e22d44c793af15c112c63688a2905722bc43b5878701162bac1d693972cae0eac3d48af3066e12c23d4c6ff233d1b46af283ad0da220443d48af090231e1c49d966d27391ea63d486d18da2192456d80e5042e022c575817109ba01fc96c934e8e1b0cac56f46498c920ad4578870d0f532bcc045974b15d51c3615a8af1056628a403e918b0a022b8c33ac0910cdf186470e4649856628a22cac33d2d31022e0458af309fa462a257c4fb077657c432484688117022cb1b8ae288bb2044572408b87a611742578a2900fe085c113859515e20ad456d80e502221ea43de808b15d22b7c0ca8add01220ce42e7c3371bd51656514807f0e9213cc1e986150e1a19a43338adf15b62b9c07f8091066e1fa46f9824b06724b848d644af85722bc4334848185662b6a22ec48114520ae45789545115222dc15c845d15e1120603f821709022b7c386808b15e21efc15a87ab095b439c56d44818f0e089c10b807f075a1204125909b25fe5ab44478add1916037c08887a90f7a0654574448180fe0f4c373848101ca2b6c15a8af113f6551419b923b04f5120610b807f11ca044457887a7056a45cc43943ad8cca120457183ad15e612b457882b90ce219cc5148ae715b6299403f821722b21ea43d387bd10c645cc04594d7115a2b7c575824b21360c94ac496ad266512b61d68af30cca12045719545115222dc532845d89e625921f4c0e722b212bc3d343ad8eaa12b453283e90cee2b6c33a8ae7075a17442e0845d0b2a2bbc49486c5272e19ba256ca6507d219dc56d867515ce0eb42ca8aef09022b8c3ad875509fa2bac49c8848875b03b422e8af10b2a2bbc2408ae30cca0eb21f4ca6508ba2bc42ca8aef09022b8c33288470cf619e456d8ae701da173c1d6c33f205e570c35b8aeb09962bd40b889b3075a12bc574876b108622941f4868910c628a431f84ad15ca11bc8008aec8b9f211c33c8ae70eaa1d6c4708a650b2a2bbc2408ae30b9e13f45758849a66605941d68efa8b9f299424085cf15c5211e7ab845d0b2a2bbc42384fd15d22bac5328af11252005c4858af5266605948ae8f0b0c7e2b942b28aed2a960e32423ca6509022b8c494890b0b9f4ccc0b28ae909d23c1222ec59515de12045718665057219c43398a2915ce2b6c0738a6500fe085c8ac87a7107e26cc22e8aeb075613f4aee81fb02b5169e9428ae88b2b164c2e78a648a270aa4ac844818eaa199453285cf0a262b9c2c4891f09022bc43b78ae909d6165457a85a714524e5c27d8f5715d614dc0f78aed0aca2b9431f86890b5722a445b896483df1b34383846f272221844318871112607bc90345a794ca173c2898ae7123e12044c08af08b2b29942e785951452169c57285711ead1656574891f14ca173c3aa9397074e13ec2ca8f5726662bac576853710b1169e53285cf0a262b9c2408af1123e169c4578daa8b4f29942e786650a262b9c48f822701ce1d6c432884708b6100c2028aed0ace169c29684fb08da4e44575448195d20ae453285cf0cda247c3af84eb1eae212457280d90902159c57a914515d613ec2d581fb08e2131428d969aa28b1da415c8a29042e0cdc03e927e890329942e7851315ce2124572891f09d619cc56d8aed090210148c390a3108613ec43196a115d5212653285cf1eae1594576857114ca173c48f867315b60dd42898ae70b12199457a87690e0e089c2d58aeb0d9a11bc4244f5794ca4e742e7491f94ca173cb628af28cdf1abc35a91448a27206428945cf95de19bc2e78af28cdf2bbc7ab8a290cde247a7abc2190cca0ae42e78af115e613c430b8f949d171dcc655d24f1b55144e57586710a262bbc5788cab0d9a135c5329437110a22dc30b83370de132ae5798a650b9f173c57445138eaa29943388af115d61994b628af30ede1b3426f974b1452494c07a8ae90c2e0cdcafa8f57071622f41d5886508ca4e44289846f15ca2bb431f856715e920661dd8818923f299410b8ae70cfa2b6c3388af10ede4abca1b466f843619bc8ac807d14c921ce4568ada8cdf1eac443943714c9173e2c984e50b9e2b8c48f8a2910e601fc57886710cde2b9c7458af48b9f13942c98cab15e20ae4338866f14522b9c57a876d0b9d32ae3b984e510e628a465584ff15d65aec1928925067e4cca655c77310e628a4ae1832505660cf419f8adf0fae4c24ad294de923f0ae457887730cca2b8c1a48619195522562728ae890e708643b99395110e1eac03e92af22b22b6c33e8ae68cdf2bbc27289290ce219b43378ae710e6005c57948738572247c51445cf80fa4a4a289c5cf15e6103c576845f14ca2ba440c8aeb08de4e44430939d10e214dc2b8851315e920663aa875f09f6522a2e7c5cf0da35b1457145cfa73a19c4578857115ea1dac2078aed0e0e10e429b8ae914ca13a42c2845f0cfa2b6c1ba86750cf21994995899310e6206427e885b112a2bac368846f15be56042e78adca6572ba421c857113262bd427e8aeb0a27100c2078aed0e0e144a570cadf03362b82991ca290aa2086c910c63f11ce1d1c20551e58ee21db45e750678c5e5c6a7ccc0510446419c4a64f0f85723e62477c2fb1e1e) (ReplayFast.packedGroup 6 0x5aec08c8085023a56fc0ba8117010e040c2ad919f0ad21344211813307ea46a4a5590271fc239cc82190451e9a026c01c95a10c4a20c44d28363259904ce22b8451026644b406687d524223c541fb4133846604cc18b89a100551fa65ad8b570fea2d4a3eac46907e640da268c11902ea15a48cf96bb010a56fc12580750572134477191b317322e6cac987d519b21fa2268c175233e156cb5d83f50b3634d42684569857204741598ac28ab70214159825a89a3033481b4175864a5aec0ba4413a00a09ccb794175864a04748e18175152205d4549817505660c9408e8085010e0ae41bd8753220e27cc53c8a8f03361fec1ba866914fe104c38489271511104e1598325023a5a641f9855a82eb0cdc0ba42978e3a07262b4939c82eb05d4883417989ca45c42524175864a573c5e782b9010e021408b811d064a0acc0bc84132b9e00745e5834306ca1dac4f98175052e3eac9ba81c917650a5e1598119168a27cc2098709068605e41928085010e01d414b8ba901da13445e3918b0ba62ecc26584fb17821a345dd44d18ed606741b8832509a20af48f7912d1775104e4f09106852f4ff4209417580420a5c0ba8c770ff61d4c59044138056293c2098af7249527864f9819b16f505e6b538af3010e021408c8179213d156ea7b92c883931c24108819d0ab60722173c9e105ce13fca704add9f12124c75c4adba58e5bd42bf42b78eb60adc8da417985ea0c9408e96bb05660dec8e1875313e65a740bc4ac3a4f2470ca9f4a778eb21d4c3b092fa93371d4c187899a94cb101492c916f1b551a360b882110a8a12c40a5868c8897112c238c73908e2506ca08862b280e298e2f589d70711117622e899294b3298c41349d78c5a275a514c2e920b527062f890ee936f06fc0f949b38672475a4c7c5eb29e654ec4f28a768ff31fe49c349898bda10ec32e418180ca06022c7c58f1d2d25d608b89748f4310f488d40c181361fbc3d0889d1d1e03041b2864692a3403c010895092cb162c1c4930b03c503e607c926292730874043808511b924c6a1b84f12a6524a67f8905c923f19a47ca48e5a97e3dc2462c9c122d122566c18a1e91271c5c39d4873873a17cc4db4871897228aa430ca871862308c619898114b121264be82ba908f12dc1064843851a172431a86ca903300745db90de90231d7c722959890071bfc69947f594f6086440186e7220d1ea61bb820c8f3b431c5c8470d918a2b0c74d46d9ab761cac6e781c503e517f602885fc8da347cc00c806100ca4d9415886958eaa304a343cc8b1af919260f08e4103e5169e2d3849f2519169e7b384931d5d1676023951c8b2b45349d1934a895f2064257454b8fa2413a258c19f248d12b6339953a89031ba46fe445da5620f9a1f5c2b901210eb6202925883e7299422e8af101162bbc0f98af50eda08641d683eb090228a4991807d15ca12b457380ff22021e742018aed27061c1c28c81ed105d12b60458aef03e62bd43b688952525120615983eb89022bcc3c083eb15c61174578808b15de07cc57a876d04322b6c2568a2909622b7c386816f049a152c9cf94d3110a201c9999393067e256c575454b8116225457744b1867a5aea256c45d15e207cc57a808b15de4d64574448183e62bd422e8af10c2e022c577821909e20cdc9828ae887d71174578808b15de0fac1a3848087d728a403f808b15de07cc57a876d08ba2bc41a4888711561eac442883309de0f4c30c83eb25ee1a1c8f883ed1172038431f869488bb117457984ad15d61b5c3be83ad0b161c1422e8af3011607cc57a8aef04320eb4b20863d0b4e102a256c08b057228a457781f315ea1db410c84d90b3a221c3d5807d056a12b222ec2b91452022c57781f315ea1db427882190b3a221c3d5807d066e4ceca7a4391910e07c492b430982de0ca42ea41f3872228a40458aef15d213941d6807d03e62bcc22e8ae307d612c456f816f1a420cac3dc94df100a1cfc184824d056a2b6a258c77b067a1b6449a93191262141435b86b521363394ac543eb95c628a403e808b15de139410c8af10ee64e541f592af12c60eac56d936b15cd11761c881f315e628a403e808b15de2ba4272821908ba2bc49ca8885110e1ef43d592f703e2165222ec39103e62bcc514807d01162bbc57484e504320eb425884ff15d619243de88850b2e152c22e464982e2022c5778ae909ca08642cac1910d6e4cca258c1f315e6022c5778ae909ca1adc99981651e0907ce19b8391145201f40458aef0ee22ba4272885d23fa07c40f581f326a50e460458aef15d2139415c8af10ee612c45718349110a22dc2ca8af30a1a18541c894af15d62b7c69a83ab1315165657484b115c6022c577822305722bc43b984e52d6a2b749998083066247f2258c08b15d22bbc15c8af10ee6139411184b115e65ad456e933306620acc9cf892502de2bac56f84ff0b2912c61d6839115d61f54573808b15de0ae4578877309ca0864655439181162bbc15c8af10ee6139410c952115ba0accae7833915b6422c56f408b81162bac3688a2905722bc457484b109a60e44974939d15e6159c3b7919f15da0c942378cd287231b4451484b125362b9457482b915e2089c3248adb01162bac57183a107221fd457996b52666059477744b18da228a415c8af115ea1dac3248adb0116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2c860378d1494530ae45144af79082332a57ac21f24f928661198a18927f08cc49f46438bca190a579c4351a352bc621a8c5c953f17c454f48d9843a236236dc01d0db5009627d802495ab0cbc56a4aef8d56478a576c77717392bae4808ef295d3080c8474ae78bd6435a131c21909ca098a145c0a905152b9603e933b10b92b8e20f900308312b868af834095bf3e0c6568f7095b757e4aed4ac39c7239bc73a81bf1dc12ab68ee88cf0a15293e037808e94530acc52785eb299a28a46998cb0949f17aca6687332d7128a635b82350bd61dd4318872d251e32c414580212aea0cf4ae74a038e5a4a3a4fed16b1e6d19fe2f68133226118ae315867e93c3088c037847d28fe588ca2e91a90b8227f24d2c1f3250a44245da47a98bda32d2056d21728be46ac05683110f512686019803d1b3126267828a291efd25b67428f6c92d325a461a46798cf200a490d8090929f04640484939856a0a2a496c0432c71249e07b975291cb10bc853488faafa4fb40308063137d212606d81f290633ffc3fdc1e103e51f7617d80c302ca4934a15471d8bb64702368c6531b4a2452300c75b1a4a3462232d3e101ed0c6e8ef81d3808a0c6c048808912ee074a18dc1190635074e022831b2c7a38548fa81d309124afc232828c8913304ca588755109111962e885c12ea65abc35e431b83a6437c2328045057201bc10e8489257a077c8db8457118e06ac696831b00ea1c74b5788308913074c10e81df035601bca2e8465008a12248fc95cf0cbd1226037808f00ce261c3aa96b883a700740e681d3164601bc23a945d0f1911960228db900de02240318061240252c40228db900de022403080631c2a48b42f88d3708ca114c00e8c132ea65abc10f888d0eaa1af4106920d0ba25c3a232c06f05764afc3684459925a32cc5e4441780761f72173c15709110abe6408aad03b10a662d39702835f11841fb41758aee508206ec463055e119204acc7118e5021e2f68400810b0acc53b406f812a007408e8117010a021c03780dd067230bc47787fa81bb04747f4406f812a01bc1bc85eb02ea0cfc4ed8c9300de046449c80dd03e505d615c8095023201bc49c81f3131e037639c80da80df0254433806f012a1bfc14c81190566047408b808702ea03744a68939035e4a6c36041af857207cc08c80750c025bcc0d78fe516b506be80296f304d24bac1ce927914023c4206ec09502ea4e7403784fb07e6132c14c801d06f20464159811d022e021404382b907a60ce43fd893901ba11448b381ae81bb0ae40f98117023a00743fd825b05aa046464f802b01ba1e6c78881af200a5bcc7bc82691f8a28020d7cdfb1d45037615c81f305aa3dbc211929b0aca3c4463c95c707321a1c40e878b2d3a037468c845911c90376234893b0dca03720bac06f012a047408b80870a0e0b9c0378087010a045c04a817506820a6408c81af08a2115c28382b30c76096c00e83791272223c9638417074e1aec7a1488f812a045c08e8299023206bc2288457010e021403783f3056605d412d83410a0e24e498b81f308460b5400e83d30056176c82b820d18ee1d7c907857d0c3e1c8c7888c792b8e44647238f60835f02540ba83410566021412d806f00ea20c40d7850690630ae44b641af80de0fcc14c8095003a0de408c811d022e231c8b381af074e1aec2348a0317ee560a0d7c57f11de508a0bac06f07e60a6404a837902320acc08e8117010a0ce40d7883102ea459a418c0750c030ae45a68b9917362a0c0cc8b90835f025419c806f07e60a641bc81190566047408b808508a205d631d85071e6a56fc4d7406f853202541bc81190566047408b8085010e01d415c83f723160eac835817506720cf403791550ab603345f681af08a218042688d690fd106be5c98b9b172e4a945414175812a462c0d7833f295605d23fdc94f185d05d60d787fb012a0acc08c833f05320fdc83583ab231605d417d8649127214dc7e881f31d8e14c410a91e50b32221443188b716ca3c5a3fdc095023a045c04382e7023224e43faceff03e506be08c855b127207cc8aa82b305320fdc835811d022e40ac0d7845122ce1f543438ead16991a1e5038f1c835f02541a086f7023a045c08c918b0ab624e40f982b305320fdc83591550d0e0de4042808713d606bc1e088f8835f007400b88f9077606bc10685db15b6036a3eac45122ce2d841268b388d0f07cc763931b0ad340ac6b4455b823a045c4a244d1911e1a1a173c8ef185d0a6604a83f52316166c1bc82b30572134414c8ff90d42598c47c429989a217c41fa918b0232166c00e82b3022e021404382990c7623e4a558d352bba1b5c2ed82e7104d0a662f88087104e02542cd84d107ea462c1fa88f92956577436b84c129c20cfc1008299135113468d483f51f8e0254159927927620ce419e839c86c70b74ae3431980724ffa18bd5c31a8d04ce3178988812b0254a3f8316812b0254099817523523caa04ac175023239c40ba8319010a021c1e9855b023a045c08c84d1046a0d8c04a802b0b6a3b8c3748f4905b2571a2adc17520590d8e771810306c51346771810309a20d8e1b1902c89a3026c7ef436399f64c9218cc13302ea525c7954317826605d47954133823a0214099829f050e516405491ab06f649e418b83190ea2172492a96a88267) (ReplayFast.packedGroup 6 0x23362f589ad0e1e0e2240fc4b328251ffe8358fc28f9b0194a67806f23e51e3619e825a8e371c6c38b96da8e6f1a8cb6d473186ee2562394ce651f711c861a28a3700fa29fa36cc4d71cfd1a1634281c3038239f2342ce3d20d1198e10f81d88c733e543a48bac8aeb0464b1e45419c1a2972284c04700ce4fa41bac06f01110bb67758a48853b112422281e11afe07ca104c3772312007a0e6c3772312022a08bd09d0c7659bc4fb40eda8aa59bc84e408b90ce022c00f82b30572040c07682d5067e0ce44fd829d20be3e0c86180830bce387408c93b1072e3a6431d8ff301364f2c40f901505da3b12076c08b06f20acc11182b901da0cf434492c50dfe073408b855b0ffe2f520e6cf3720d6419426a909881db022c00f801d06f20acc11182b913f60d0482f8f832186179c0768ff3039a3cdc70e830b0106405416e8a7a839b417c08181170232252c7ec8e9881db0734875863901da162c37184db0a123f1a076c2b9039a46ac31c8ee68117082419282b305722a045c48b7f166e03b40458b87123e0cfc19e8b4b16be452c0b787f70f7a17545c0408b85662cdc1ba82b917122a04192918b273a4a6c2e985730116132c5c68b81170a08443b5819f0e0e15d4394816f29e1082643382b9003e0acc1048f85218609a44fd82751f9a0cf49d88e1e84130ae45c48b7d056608244fd8c22841315045be82b3067a08241d091608a830ae44af8b7f16fa0acc59b83790446045408c8f3704961c84a498249080a27ec5c2833d0e2a331a17bc7652c450bae1888a1e83cf11448c587cb09f63a9a0e6c01100425174052898c81df3aec850403193423acc0188db2803f198c17b81cd06f20acc11182b9003e045ca3f81e701de4a6c36c833d0ffe2f5496240ef8cc6007ca3f81e700d70ae44c7401f8a82088c15c811f01de54fc0348d09039a088c2a0811f057203bca9f806b00d20bdc00f866319ea0bac0f395bb16962e341b381f285d707341118541023e0ae4077953f00d633d403482f7003e49c4514927705d60d5c6518fb281df1cc40778685260d1cc607786850a8249c4159822324ee0ce450f8fb281df198c1118541023e03bc07881cd06f20acc83589f51e6e1cc438a91a923f11a1634286630c9e088c2a0811f01e249c400e82b319ea46a479b8a1f2b7e2b9a342ca290a8249c48dc866325360bdc00f81cd0c7a0acc15c8b8703e62e245b78b7f042a5d2448f836112225c5a331c1cd0a82088c15c940b0cc646a4b44927728fe3644035833f19ea2df44fd8f2e8cc70ae4a05854104461cdc0e6945d28b631b4159854106f2198c92987db1e1d198e15c88a885ef07342a0801d04460bdc02886630f9a045c23a945d0f1a023c4a5820112421a123e6c2b92816088c39bc11f00d23cda331c2f70a820de415982b903ce30c44a5811701e23cdc0348a772b7e1cda0e6c54106f2088c15c806f023e03c40e682f70f9a079c61894a507f6059433185772a7e0f423e6c1cd05ee088c2a0806f24e20acc15c940b1a763cda0e6c86700de150400f863d057207340f984cb01b61f34454c7390cbd1f362228b2283cf1a1419f84450f9a1b648c584cb0c7a079a39bc7372a7d1f3619c806f14351a1619c833f0a820de4159822324a61a1436cc63d18320732342c06f101a49c450f86d88b5715244668ca28a8347ac08c8f3706f20acc15c8a770a4e4a6213dc08304f514c6b0c8bcc839b07340f3c2b905660c9419f8339053a079c5d38b4317962da40b786cf1999079e0f3829d91b62a420f3c3250a622ea45a28c7116d507360e681e705722f145ac86890a81079e0e681e7064a0acc14e85ab0a822d6c59a86170cd21f343424541a73a0d041bc82b305723dec36085411f0a493418781651da91f369ce837905660ae436485418d82150495545ab839a079c14e8bc70a6316ac7d8429d864a0acc19e868916822e942988b6701da48f414e816f18b91a2637f918a83cf0c9415982b9151a2a3c0f38a912d8a0cf4b7287cc83cf3ec430b9556839b0c9415981cd0ee62cec0f38219150a29e43338fad0d1229f4454833d116e2a4430b86ee839b164c15982b9151e073419f833918662f2a0e6c2b9151e0c945ac81cd1016262437f834117960c2c49889fb190b01bc79b480b803a04bc028880b129507365ea81cd022a252a0e6c13f06f20c94618894b0a6e045c0b294e7039a198cb3993788e4329dc39089eb190a287a63cd437110a31de45b84f10ee23a2436796c3215931c60b7824d01da48f47d68c5d8fee1cfc95d4c3396862f1494f8b6891b70ae45478a8514f229f46d588a522e6201446d4c319f325ae2611c24908062e2c5bf8b37210636aa48fcc1905722e1c5408b89166e27ec10c891e97db0ae45c38a8117123b2459b4bb798321b5c26a49fd8cd2186410a8f949267459c78745dd819a35a20e6c2d50682007415982f700a22e747cc81cd12561774499839d13f92e7606281cb120f17744d548978ede225a472c5d90c22255439d46ad861631fa215cdc3104e00440099032849323948538427210a449c853842b217d01360268248827704ec18586ad120d2d969ae930091cb239474c49ef8bca27ba258c54509612c8e037840084c71534131499b8ebe266a240c867090101a603496ca85930e3c63c41ad835a0b22513c215144d)) (q (ReplayFast.packedGroup 6 0x81607883252ea60acc15c947f2a7e49e40a2411fad260512078c685064a03c4ad7931d24e2047c98440f181e21a1410e82b324e2287a0afc5c90045047e0af866281e31a1419282b31c5a087408f80f1263a0c946fe91a90dba426c1b983210ea61b84102852f120a0fec55846dda35241ac29f83fb2bee59c42864685864a33fc71646659e8e10d47a946338bd6257439989648c1700f43d9823e8c03010c0e789368b87383c2e183e11c21170e2e183dd07b638222e1cb1120e5165692686c088eb348c964441380fe085c44288870f7a1eac0cb81f118c50ea665683fc80e7094c03943a3867e5aea1bfc6d70cfa46141dd910302ee254cb41435ba956192218ccadd091e127475a42eda59e182c47242cba8fe082a127c025049e51fc0f34095812a31ca127c423004a082c1d782cb1dc6108c10582cb075e093cb79826d22ad093e211820b05960ebc12742cb808e0fd4b48424f9f7609b4b794095812a25b2105c02503cf3cac0a2c14504ca09cc7e54145a2fa3c9206dc4131dc5035680682691f41009606d809107ea03dc1f983d32c7a009419c833f05f20b54665837906ee0c940a281e704160aec9b58e77118e5bcc8b390051e3e2fdc20d826925de076428d8fbb01aa07cc7bc8af10e51082e92e8693139619948b387d515062e6c5b08a3b16721fe445641e79ede02441e9963d1c2a108c0f3918f24ba1a4c33692fd276227440118959137a07cc01684a71e220e64ae3881d0d0e1e2c8a48ec11c9e06fc75841e788ae14dc211809107a658f403a82bb26d6402c0f387572bb21b74ae382ed0c2e3e0a0a2c09107ea03dcb1e837906ee010c9e4890f01ae467410181ab0352073ca3b8cb7213a0aec8ed8d190561036e06d811900de0ae4012833f05f2332c4fd820b03e60ab4665802501b6082c0f982b306724ec417c81451d89082e15c806f067e27ec04582b30232198c0f0829715d20e8c787850b09723c8cb794145857201bc012833f13f6036c15983392762046417c82d51996007434283a31e22051423896f2828b2a0c0a58c8881b70094159806f011651741bc80f5262a0ce49d8847502320ae4081833f05f20b54665801d0846082c28689fb0ba654940f98f1105920ab464485e921b61f843d180db2dfe051476540db81b60c64769414586fe052c24c814514fa3a747fb824f0f3d0ab672b8bd11ebd082e037945d08ea03d49db859b0092170cb2b9573157e00ac245875f087231ac9ce8504804b009403780c319960094037808b22aa0acc3ff82970fd1036e71a8e3304d2390a06acec32de640141348a00804b0de404883f307ea03dc012936b231e0aea012c377004a010c48780890402080c06d802501aa4e741bb890f040602441f9837904160cf44d7850684170ddc487809107ea03dc1a086f9133251dc1d440d586ee009448782030402010c044809107ea03dcb1e8e15003a1d7c156939d059650f41a084ff06b6564410581ab01a90d6e0218089012258f41d494770c0250b2165c75f0402010c1fa80f7121a415c283833d059616540d48d1901ab51dc06a42ad86ee0094154c90f04060804021808901b726fca16402581220fd407b963d19960de41bb80db055a0764012875f0eb60d6c151867705520d74106863303e60cf40be87ca86b700943ad875f06ee0ab43b28ccb03b20de4b1e809107ea03dc06d8101041a18cc19e817d061a0d6c15d81f30cda1f2e43087cb0a0d218678f916715062d345b8814918e118ce70a809106ee18cc1a0402599960ddc15681d906f258f404883f501ee036c70a886125de22542c582a52016083478f8311004a26f2430c377055a25640238ccb03b21fa6a858ec48c6713fc4de42ad86ee0de4665963d01220fd407b80db07a6385410187e92d8a13ec3198bf722ce0ab4268869313fe218450981852bb23b145ea91ce942747a456942ad945a0ddc10082030122332c3f496c506820ab43af83f501ee0de4b1e80db1c2a18cc5fb916709f60c8ca4c853712c251cc5cd8a8317262e44a85885917290ab615682a314252b4e5a68dfb1a7d18ce101856524ce2744805845115a606dc31984d106b11fa6101809107ea03dcb1e837906ee2c344e884510b8218cc7db89eb167613441a086e317aa1fa2586c37706f202441fa80f701b61bfc1a08b0d0a0e15ec28f9052961b080c0d583f30a0e41c44d792ff145b0a9ca8240db899601d49ce81e108ae231c06d8c6d145a2c5458688751625332e17d8cb58ab6342a659c161245601bc23a4cb199ca286202cc1cb1a2e074402c4cad87fe43ba655cbb5152613945e44c9f87de1132649d42705191a96aa186a499175b8c4fd91071be531c61b08ee498db1bfc1bd4c63842e4a8a62ec50d1c3130ce1518cb08de31b3c61891150de130c610894ca942752dc5094c23a9b618546314be582923b9255ac1651dc92a669e782d894d306e45f28ab514d22a625f2c14902962f92235c40f08d5307646a96cc975b1a843d8436d85d200f41b6490587a624125d2c2dd22752d0660e90a9084a430259dc2f924b503769b5863b01b92c8e21e96388beb17d423e43f180de0fc407b44538be243dc560845293ef014c0258456866b0cd49bd49a18f3a07ca4c6d2d107f524c61249096923f1ce4941442b887210aa488c12502a1236e39787350ec1) (q (ReplayFast.packedGroup 6 0x17c41e98d6727ce4f8487990cd105635ac21184071aad00160758d5f000e001402793b9254e04e464183d3106e20a43ea4005800a34f2075c0eb091e124c65d815f0b72058a075c0051a7a03ac42788390273001c8938d630be216249f090cd027235aa0afc84f1072001400385891a7a52a489385f11ad6358c8668139a95a355a075c5850b0e587c2dc84790242001c65d804b02ce0bd468640058b1216142c3813909220f540af847908ee0014075415f8b12161c42687931052208c1d883b30b5a2b3209cc15f092a12640e281390b71071665d8163800e34346b182f52a91057e0af881d0f1604a20afc5850b0e04e4b0f847908ee001409085b107360f4c1eb83d91abe323c65d800700861f740e981628273213441481298512359a075c0090b6226c41d940558bd61ccc32791d2801b46ec5cb4007801a03ac65d800700aa343409782f50252359a003c00d027235ac2f2800701d632ec650803b02be0c1440e8d571096071468685b903e907166b381391ad608a46a58ca1001a00ec0af881d10a203ac65d82f11a5a335c1a182691d1e09cc6778cfd1a3a0a7c4da412987ca4c3c6414055994204e46b5800701d632ec00685e50b12071409081291ab61a84b6a8d57060a204c02a87232df1071665081391ad6001c0758cbb1a5e003421a85e5038a335c5d283630fb2015442581e903eb50e46ad41e98b0a161cb0d41c581d60a5a09cc0eb1976001c00685850b0e4d0c6868d2f03d2356c09481f508f221543f181c50b0e07a46ad858503ea03ac65d8007268634340948479109a21ac00685830dce04e46af84f507c60f541e98c83263e352a0f4c00703d2359a0fac0eb000e34bc65d93431a1a00342c2858702521a6c248847f1abe21543f18139038b4f1417d82fd1a3a3b4466b41398dfe359c68e82730e51001e69780071ac600341c7843301d632ec65085850b0607142af887d104625fc39440079a5e358c65081c5001a12546ad849b1abe03ac65d86a1239a352c1c784330dc21ca40068ca10b12161c2f48d5519722074003962a81d73284006803b0b0a160c0fa8d6b086a03ac6b184a10d2a50a2075c00d03ea35ac2f280eb1ab61a8465085890b0a359c1148d4b0272357c24f83e10d0a355cb6a94050a3645dc1dd8c14827307d46b58d670452352c0758d5b1942003421a85e50d420e3c2c38583103e12cc09c9405058e355c2288305186e0f4c2cf85a1145508a6650800d00760f5c3d941f59ace03ac6ad800d071e32842c285830bc207a42198d63094207048318ad083d300342f085eb19421ce49ef81e91aae0c141e983e107ae0f946af8d4b19061bec03384b3058e35920f4c43f0c5e350401096d481d7328400684992c3e213c3c9883910f6208c45c8d6b03ea07a407584291b26355a075c0eb1acd07a600684992c3e213c43d838f194216142c1843303d107d62c28583084610246ab843f03d358846b1400d801a0f4c69e81b39ace4f049868835190501566ab8cd7085e01520a1d53b0712509207cc7390712325a02ac589058643e444d883d0f4a1d2c0f481f50e86179c4ce92db2271005617494c8801b15846508d3d197603e40068ca11ac6070400a85f1104e012402a882d190500562f885890b0a161c2c18015073e050c58e8943165e2cb420789f12651050e6b185f10b12161cae28bef27be356c24b8b19095e2c7a00ac5890b0a160c5828b0b19522c22006ccbb006e162400a8423087211146ab8d6b07060274204883d0f4a1f8c0d9930d2782335c6418229245e4f9488e814300ee00320d9ccbb0b12160c0d98463163a06fc6974463887217c424183bb08c6597c00e86a11081120e65d85870b062b2c62941b38b0a161c2b281b3095e3144595814b159106ce2c48585163631340a58aba802b17c465d858921e6211c1d08013002a01246af8c83031658a46ad86a108565bfca098d570ca2120c0d993df2dca29ac51144838b12160c2bf8c250e7210bc6b540f98be232ec2c4858303c203e487988470742004c00a80491abe320c0c596291ab61a8421596ff2826168c3288abc81f317c42c485850b0e160c60f84390ada15cc1cf8a09189e3194b2180f909061942423d3b919061ff4416ccd704ea359a2b0cca10ac234f469b8c83105a359a41ac27519ad20b613a8729a31a335a2b0cd4b1a7a48b42118d6727ce20b4415887d10721ca42048d6b1aae10e46b18d2f0b0a160c0e287250ac11fe69f387d5191d1fa62d6967b10d116e634d81291d05101e41c840686e70f5c1b985b887bb161c2c1818b07ba58943eac5890b0e587236ec5890b0e160c1ea84f710d221b43c588230db91f2e21184271aae046446f43b98b12161c1dc47b386e6057a3cfc51f108d1ca6211843b0812355a370c3d71acd1b7656683b28d2b208c0e0964a8d0b10a42048835232510ce6508d63086634f21b9d13f27cd0c8666b8297a31a32ea144c3d727cd081601d815f8bca510a08fc427080d03c60788337154503c61448ab881b70c94078806f05660a5c102815f0642047c159829700de046410e80db011e019c3b2897b1265036e14b806f008e036a190c06f0232019495e96230092036e06d8f0e82bf081415980f100de0c8495e804902bd0c8619280f1028a04644f085090d2a595a0afc06f28ba046493c87ff02bd) (ReplayFast.packedGroup 6 0x249c1e3845d16f909ae0d38739027a43640f0811f0d3a1d7c00e8a7508f643849b0826b213a4542135c0ef0e7204f40f0875f0e6609ac54f828985f65d4a135c739027a113a0d3c739027a43640f0824f0d3a1d7c00e872d043a077c0d3864f00aa595c590970f1b72113a0d3c13d0e7208740ef81a703c246dc86c85b51452093c9d990df02d6047c3af801d0bd61cb4077924d20ce197491680b304b609ac319880d2b6509ae007940b0c7a130c94e83c3078e333c22e8bec84b748b483387390a0e285c889413d823e1a7400e873901de04f40e881cb0096096c08a89ab019e2e7440c940b0dc9096e09e94a9049e4ecc9f9816b003a17ac39c80ef249a1c8c0dc825b0c9e29d48ee90e10a0e095212dc13d2952093c9d993f302d6047c2f5873901de493439181b928c212f496b8d2d17d6095685890b9214642042b19010827b093c9f9875f0e6604f410e8029003e0dea09ec11f027a17ac39c89c30e66247410f837b1e1a0aea09ec7391386093c08f869d0ebe00742f587330c9e29d423d80cf01a2477412a821f267a0b4c640813d0575095610f8580849f1a743af801d0e7242ac6b896490c5e181436f92df03c2110c462416b81de00740b585eb0c9e477492680cc82d7047c34e801d0bd61ce4077924d28c205ac30296490bb2093c05980cd07862eda059d0d90166078400e8d172615093e265873901de493412782551831096608a88d884ab0ebc200416b8e72093c26580ef249a0fdc60c411f8d3a1d7c00e85eb0c962bb48ee801d0c96195415c85eb0e5a1ccc39c80ef049e23ccb27816b09b6047a0b5c01d215658ec0b581fd1cc5047e571954b28c503be35a80ef0e5a007408f864b119e245a08fc0ef0e5a047c4f29752849f4f8491981e0823f03bc00e87390d5e1ad435b81db11120aec10e952d019e4c0c9d38ed9023e06ac02991f88453007438741ef925e16da0edc2910e9e1f3a08fc01103b503be35786b50d6e1dd400e811f0e2e4b5c0f786f512ca09ac3e790eb2a6a0aec495821d01dd07be3ba811f112615dc96b871703de029489b90eb13ca37f20f7c11f26c21adc96b871703de438449590eb142107be4b0811faea61bfc37b8775003a1abc35a86b703de090c114811f0f9e162c3658b310e5e095c10f82b3049e0324068808911aa00ac0ee85b5054a56d2127c77522c623d435b86b504861c8cb3982b3279e49145ea8cc4823f08a408f86b70d6a090c0f786ff249a0aecb3980cb019e046408a93cf104e252c2008d69258908a635b86b5048607bc37f877522c608a4b39824f0fae3f1a127c21f0d6e1ad412186ff0dee1dd42c5872f03c24364a0089450f1a56d2114c6ff0dee007435786b50d6e1dd492687cf0b161b2c397871303c2437c86c8d2d12564ecc262884304aa0ac410f8cb10f9a3b6402992230b862a045c18b8116de2e1ca618b8483df07bc92688f883df1bfc37b877522c6007435786b50d6e53840f790e5045222243e7870f26fa090c64282ba84531dd437b801d249a162c46884e083df53840be8da722461f3cabf858b19ca0c8a002c00503dd07fe002879883eb00143e941e9800a22420e9cf9309423af20d9c6b30d7621020b1cb551699057e0319348827301b413041318ee22874278821902de0cbc63b88851cfe04c4525813903e6489c51f41398ef6087cb1d8a430a7228fa098c6cf1a5628fa08fcef10203007408f81010d5e192c39688cc8203047c2f582b9003a0404a3791b5135a570c36986d50dae18bc32680d9284204c4246813927c2057c0508af7226e10020afc7f3287e117466f94628273047c080946f0dae1b4c15c801d135a1934a1091b50c5e0364098848d0fe65132098c1ab0a69040608f801d0efa1bd44aa8131119a17ac330810100864f2448a82b9003a1b4415b951c82030ae400e811f02620ad48f5877d0dea25542f58661122a110c9f0844b041e3d74080825b296250b2080c60919ea03f49ce8259020216fc2d58d008203007406880c9043e00ac080894082631bd4094c69f122d047e18a877d0dee25542f5801d1935001e7028e2709423672002c005000e20b2002c005190503ae1f285e103120b9425081c303fd001e67f8006800b00140339147000d00166a58005023e04e40758d6f190e35cc0af8cbf04ea463466d40eb8272047c07583ab0b861fe43c5881d0252001c6af8d671906057c45982771976126c68e81311786358a0afc1390252127c1ee8373191d04e66b38139000a356c65d815f1a3a09b43e68cee82bf0bec9de4139823e357c09485890b0e160c1ea849f06e604e467181851a4e063427b87e90db904e6094849f06e60f540038dc7103a1e2c1dc93c919f104a60758d3c823f03ac00280071a7a356c09485c10bd617cc6b58d6719ae0f5c144882b0f1620e440e811f1aaa355c218840d1ac504a60758d3d0dc2057c64181290f162074003813901d634f40b18181049d057e6b380051ab609d413b8cd7175a3472094c0eb025234f209cc0051ab603ac69e83d30272359c2f0828910561e2c41c881d02be108c6aa96eb0641057e1e9800702c606cc6b181c51ad6047c3e5815f1aad071600e8470836701bc0038425125a355a0b1c0071aaa454c66b415f8d42001ca1c851b280a10345b28579096a1cd44f54139a74a03ae0d98007009e)))) (q (q (ReplayFast.packedGroup 6 0x19cc33894e8804f1db419884ef037a07cc01381cd01ea086413d833d1492186c08d8a3e84f70f4cb71876d01ea13bc81b827b2136092ca588a4706921864993888484f70f4c68741cd87a6022cb578349110a1f9c27783d3011640dc15c85930a16426c12589fb04f5009e27783310eda164c16a81cd05720d2444287bd116e0b0c0138fbf1a422daa161c3d30443022cb5d41cd86621db407a8a3502de52cc51f40f589de104c8764027978a2f2c0138b58818b08842b981dc8117014417c915504820732028c22306f20acc045847700a24e742ff82c318720ae423c89fb129e007407a8341018a11fa161ca7701fa0b0c220900e88ff542c231d5c91b4103d6045847701ea253c159833908c63cda028c47908ee253c04580f50566306423f8051090511fe23c8c1908ee253c04580f5056611fc19c848388c63d8a23fc2b913f6253c1a092c51a7e0c2c79b447988ee253c04580f505660cf423186890dfe1384ada4477839a11dc0e68479067e022c07a82b304464b1424184e108fd120e37f847888ff0cfc19e855b0ad111e60e6847718320ae44fd8025217511de012918a88c741ac3eb846880a30ce400e822300a22e742fe445d87fe0fec4c690f30d821a845f795d486ab02a41aa96f688b304fc29b81c10ff5112e1f883f6886701bc045442fac7a541c066442d8bea10a403295d688530124047442580ca023a204d05f1eb209cc812428b8516023a1e5c6fb0e6a4f7a1d2c05312110dd646d969c811f0dd40474373808e47a40328a4e862f470c0fe919f0ef6007400b82bb0cfa0c5c2f5872d13720dcc5738a0525864daa1b9c6310c5e03f42e243178576467c00b877b062e18c43178f4f1d210c5e15d877b003a17ac50140178bd6007c18b801726310c5e0ad91c303f6007c00e81fd0576333c32783cb062e1dec396928f06e61d7c0ed86a10d6649dc54a90370a0e13241f9921e86e71dec8e181fd0576333c327872d003a4a3c502837328fe141c7949036802f056c8e1801f003a07f415d8ccf0c9e2ab41d880170a190c5e00f815b0ef6470c0fd81fd057617ac265801d199e193c18b872d074a281406643a58996076c06686a11e35056e00f82330ef60aec153815b00ca10243278657141a0e94308440982b60aeca0591d708125d4c06c87cd11522122204c77b0e5a282a0adc77b074a10242e0864f12aa10944e493f902b51096204877b12aa37f44f6919f081a38b41fd95b324ed10368d48e2c88131024b8d415b81ee056a204c2bb054e1dec49d847a803f007cae743a58c06181c1d8415b8576583c1bb877b054e119c20485c10c5a18bc3278955141627248eb800f123a0e9467a8b7d18de3cbc216815a88130a9c00e971b0cae26e42ec415b84ea28e45c489fb16fe039c37c815b105e2e1a1d8c72d0761101e0fd820721be30ba202c2fb12b902e605c81f287d30b3c14f91da87c7542c0b28ede82c3484c0b04035808200d21efc03f007a4f621eecb0115690f6608c890e8603186c18043d597b22f7c5ed8af9080a151c85241f583ea21e21e3c3df1e110f0e22c853d175d082603782088773013c59143b38ea23492044c04718b202221d4c3a90a4e196c1d8c7330b150ea632a895c84b3087c99e411b89c64c1206bc43d009e029c03886090466353c06b8259023630b44e243738a0e37f2065c17129c502ce05992ce818b073c06580c5120d0d8e39787350b150c861929752862b19cc3bb95e1128e2c3a182c171042e01fc1f442f1a822298a169c52512a10b4670a809109fe504a00bc6770cf60a443a780170bd612b2163c2c723a2380c24f8e20858f365c6ce84911b350b0e07e85210a4637ba14bc761222d0a2e030806312410a261fe85f1075109ae0e8897284b72b146d7415fa252057c3b193488263292451a8131148909562188f80806700ccace424f968241d210eca8117162d7c7448b8683cb1c5c1ac82a30b15069e35a86af0f9e28420d2d57f11d905ae10d877100fa13c419b8f9510ba47f43a681f103d64d4a09bc377056604dc185816a826f0bbc35192d5026e0d047cb828a82d70bbc40586a3061e0c3419e837702d6152c08a8eba82d70ae4a85816b00de139c4fd80251e2505ae9848f36827b1d848b5411f823e1aec09e816a82eb132c899416b8d460b440d28d2d043e198c0ba81dc827b5d4c09e90e125ae047c2e08377061a485c3e8413d8e2e4b5c08f86bb0b8203bcba98341233625841869217137d047e0778d332ea5033e39c80cf03c2047c95f8d2c823f047c39687330166162c39c80cf03c217ac10e89db1f320dea08fc72d0166245c15d872d0e6602cc2c585eb122e30cc39c80cf21b2437c07781db054e1acc959821f06820dea067c72d0e6602cc2c589170bd654b40678449027a05ac493811e82d71a8c0ed82ba827b1cb439980b30b16245c2f5952d088642ac39c86a12766270c10f81e4823f1cb439980b30b16245c2f5952d01a203242248443003a1ce4077924d0e4606e409e86b30366076c08f413d8e5a1ccc059858b122e17aca9680d10192033c00e80ef0576087c1bd82a715c1047e2c589550c56238438e84ed0a160952059c5eb023e09aca3092d70e7204f40f0922d034e093c9d9816b0ebe007439680ef249a419c32e825b01660a5c1448632852f502c86f84c3142e) (ReplayFast.packedGroup 6 0x3bc5e684bd244a1bb20d2d637004e1e1c926918b09fa0694523808b182506965d88bcd17961da45c484e9042e01fc0b68b690a5e1b020b6c32f2415009e0f9816d179a009c5ac836707b9009e013919f02da2f340f98339067e2da45e5954f1761009e5e28bb103e605b45e685550422098c272814b110a220c3de885b0f8e48245bc81a516b2561c01383090cd62f2c5c48b6908da13fc89141a583e6052c0cd8b69065630c20b6c16d16b21adc5d881f7178a2f2c0d281f30422052c275830716d22b540e387b90f7620143e392ed057a2fbc5cc92dd049a2d0c15981e5148e0c045bc430783ee2f140b6967116b10c060f9819d18ae2fbc24641f7979605b45ac81f309e22ec40a588cb110a1ef40e38b690672573c32c8a46838f0cbc61841a58dc62da436b8bcb065e05bc0f9821102f22f145f78b9917624b740a584eb12de2b543dd87bf049a1f1c3d58b430566291c03e848d24f64be20bccbcb065e05bc74f9227176105b60f981a506020cc40f981a5178a2ec427282d502ca05241f1816d067a2da40b78c31244e1ee41ee873f100a0c1c16e86ff10ce3ada0b6c2d507c607cc0d28bc517621dec2a784e502ca05241088bcb1d3e34c44658f8f03ee05e49698885038e05b45bc885b016a1c5c251858b10ce11b413a826f0992097c5034301978a052410886e30dae2da45e58e9f15b250220d2c2d5034a2da419483e302ca07cc0a48bef2c6e022c5c48a4701b2024403f848d1ae9069616a81650ef207cc0a486e30a6a0d845bc919f17de1c5c19e858b179620442b381a52246009427d8301171114d616a83dc897b57dc5ac83092ce62da2246c0b9173107ae0f58b4c88cb3e14ae3908688c3108c32f88c685870fdc01683fa85132c5c246896884f74dd45cd4247976a18fc5c8423384f60b0a112d1a91eb9077612391550a7e083a0e8c21f0356223402c81dc839b3854b1e804900ca00aa0b3c22503e220ba08ac4b10e8a032a059d1a70a69016602c85a5039607440258cd1016657dc48c8781277625340b3940107b24634b8080ef2d661bdc130811508020f9c66f95b4822b36e42f8828908c20f42059c2fb03a2012c4a6811506820744025894d12560734668801d03ae1b04059823322bd073615c82fb248a07440e5804b19a20bec495894d040e11940b381cd2d09119615c801d02021934329844306822b1c07e82b51b05016637f805903ae27720bbcaaf07f5016602c817705f61f9202cc04b00b20bec9dd40598096072c4d581d1127a083429e801d00b2268c264850d08ca12f444f8c5b057512f602c96fb099101660e589ab097a074449e853d003a075c25c805906f21bfc28683ef01ee327c1dd89eb084258eca15453d83ae4e7229acd891c0e38ba295d69d04c114966ce82751d6d135e26b937b1bf21b6226ed15517a9120e3ba84828413082404541e58ef60792065c4d3019505ae30b816a860b137418245218ede3632175c20105d502b631880ac85e31d6417844f593d614aa164c119233900de164803689df033c08f4033808200ca25bc5f10de507ee10381fa839b0ae40e6432385f609ae0b2942b019e1bfc92685072df623bc08f834102fa0c8c3bd916327664e041ce806904d61f74404906b056a480ca00892b06ee27144fb83ef261610843ed8e7688e34db40d486ab06ad116629b8830800b150c0024231846221ca1d4c27525e10c5654d894885e31d4c43842cb89a61a3211ac2350df907ee0fd84b684670a9415d412981160242016c02d059503e634e8128805b00b407c82f109e903e601693c9145a17ac9dc80f90c5e196c15c82f1012103e622784ee805b4f2451687cd06e608cc9dc873908e2257421182d501f21a0415c86910c9a024484a890b07a61b9c2fb83151f064ee41b987cd27920194047802d0e7208cc238842312ba0b5451680f90d020ae40488691212a19341e986e7121617dc18a88a11ec90c5618a83a881f31ce4752852701f10ea6ae39084862b178c30e42f1a79228b403787cd277203dc03281e10a420ea40f98ac315060cdc195823316c22e6c18a82f087534f2451693b90bd6113c22c862f1a920ea2290d3c9145a01bcb1e93b90bd6108c3ed862f083e19846a48d2288b34f243e693b900de03dc37482ff0d460194047802d046617ac211847b089e18bcb24865b0bee1a0422c44f79c7607ca22cc2d50dd20f4c9dc84f71dca116473c44f783c20b541e984f703e638ecae382ac89ef07841e981f3158638ec45086e7066e27cc549819b20dd116622c8aaa862b08cc399872d027a0c5418b44f58e5a0194399813d05660242277c01d0bd650443308a63284d13b649d964889b702e452441eb817228ca0e3c88511061ef43e3819303d6071a262d60d2c2112ce3b2808e895b182483590e513ae282a1e3c3c71df503ee0f08848811b023432f801d123619fc00f4085810a3ce2046c2bb0cbe04cc882815b23523cdc2f6865f057604cc882815b199e07f48e180fb004a02342cd964e892b17c4401449182320362247d037093e3b7a246c55d166630d2241c6b5251d11fe23f804100723a0223fd1e11ec91186230801d12761b2c3624479803a398a01bcf031c9a00dc75744778022006449588dc802f467c00b43cd879a13fc1e8441381d21002161c6a5091509eea74879a839b)) (q (ReplayFast.packedGroup 6 0x58f41048a831a264d44228420984164f2472841f78f6e055424c87e321ea525c7be41c78d6e299a0dec4a102a906962f982f3291d05e61bb84d0826f087c12c8059236d0456007801904a6222a081d19f2b6503de1e980f7012233d207bccf502320f4c045813702f2045407b8103034a264c0f3945d145a402c1c441a599ea046408183d3011604dc4f0410382f233d41e9808b026e045408c811d02060bdc0c982b31e1d064e4638bf722cd040e0c9817919ea0f4c0458137022a046407b89930206231c8b396dd2ad20e22081c19307a6022c09b811501ee264c081841d2ad218dc1c4419d8f9a079a081ca8319e633d41e9808b02f240d408c810304e60cc41cb419399ea0f4ca2e411587a633d4045811d022a1dfc1bd411587a6022c08a417999ea00b44c9413799ea595c3aa811d06f504568cf80f787a614344c940c7803e03da046d6eb104a1e940df968d001641b2042c0cd213627ca035c977011d00a6022808f12ee253a00fc01f057200a4a12401f803e00a601496ba803f00a439c806b00de088c00f8dfd2312277422196b680d70ae4035806f0802247c1fd85eb0a4e197c79c952d07124814517406b85720232014c06b0e7201bc15c8085080204cc06388110052007a063c44904110216035801d0e72481409b872d0e6617ac37f80c7010a193c23d81150d420d0428382b31981021615c8084818f01ac00e8739240a17ac03782b9018e246c8339131003d031e37f801d026e1cb439985eb0c9e04541a080c7158d04561d38a050a0d01ae2f582b9003a01aca9f8ea518fa1af2079cd7704e609c46c54027804e05e4ba68115151e2ec40a581b901e605940c98a4701b2123471f419396b2009c0bc811503722a3c974808b06620f8a013c179022a2ec40dc802717722a3c0b88bc5032606745ac83310baa0f8c3dc833d100a0acc5b48a15168506760c983a302f1064e5e280f3173204545d88559151e052c0138bb909a608440dc8a47091a165c44188870f8e1eac8b292f882f303cc5cc811517621564547814b0422009c5dc8171179605e45e28e9f0db2489ca908883064a0cbc5ac87c716d2066c5bc819d24124be45e695cf148d05e65e58a8f1762009c5dc86cd022a052c269821102e205e46d6819308de1f045df88bd13d214c20bcc337151d04560f98115179607dc0f98115179657dc5ac8a8f06622a3c0f98115179657dc5ac8bb101e62e640138bb902e205e45c4827f042e0884523417982f22a3c0f98115179657dc5ac8bb1029a009c5dc94b5178a3c043c0850125d24c4c5238bbf042e1c1c237807d10ad05e607981a5173104560f9811502f106962ab8bb0822b04545e2878703470c94609417983e604545e281c9177e07cc08a8bc502f21e1c2978b69249a2f343b4802717722a3c26f937b117a21942398bb082f304545e2924d179a1da40138bb9151e137c3668b59066a22f443280cb1761045608a8bcd06421dc4547821901e62e640138bb911e22efc29d84d6822b1dc45478219004e2ee40798b990aa204545b4832f09ad045654780f31732556c0138bb909be1dc444288b7066a2d6443194d5075622044378551043205c40cd852f16f21d541b88115177e0c7c9b181a3174e100c2fc81fe822b009c5dc8a8f09be1dc40798b992ab6221445b833516b214bc3a8833910c653541d5939108da164c3738d2528963c5419b903681e72a3c0138bb901e62f1410c84d9022a1b343b88179179a2ec4131837d2a4234ac4428b6916b20c94431819b2722032c5bc846d177e234c0f98c130ada0eca0bccbb1034a03cc5e281150ee21b9c5478219004e2ee40b8801d2a42141c5ac877b037a23c438a81f302f21cec9138ce116d21acc23d8a75064a0bd418e41bd951e04540138bb90dce03cc28381a5178a13645df846f0a72552c86241a5804e2ee408a86cd151e03cc5e284d9043214dc2b58e7f17622efc4428863019504560138bb9151e03cc5e284d902e22f2c0d281f3037a2f340e38b79049a14dc2b58bb1177e067cb408d95110a2204431886f022909360f98a8f004e2ee435b86af17624ccc0b288f7090a319c5df41c7837a2f345e581c70d6e2d620e3cbcb034a07cc0138bb9151e03cc5e284d9043205c40a481c70f7a0cc40c941c7979606940f980f3178a1f242528bb0837b2f2c0d281f3004e2ee454780f3178a1364469802717722a3c26c8dd1110a1ef43c0817116f206f45ac833f03365ae45b48a47065601f49bf41bd804e2ee454784d9066206f20d2d5f716b25abc0fb832501e62f140138bb9151e05c4a598bb081e703cc5c481a52d8a2f2a0d2ca8f004e2ee43c3939d24ce14dc2b28bb103e62efc0a5885881e723ec5f78bcd03e606945df80f31761069654780271772174c6548a47060a2e9a079ca8f004e2ee438380830595009e0138a8e80e747647964027804e291c0e38bcb034a2f1410c9437110e1eac19b8ae4804f071c5e581a5178a0864013807301165d4c5e689fb066e046c5d84073838e06940398b69179631e45e2407380de071c5e581a5178a009c00e817d286e22048b9883f060209345d3827d168603cc03988d8860301bc1598b4304fa59845d3427da51648f496083ab049609f4b568f34849b01bc62a96b7077625ec67341f781de2f320e3cbb1034a2f142728219004e) (q (ReplayFast.packedGroup 6 0x7dc39196af0a6e07441e141f780fa1dcc10b9231105e221495781f101ce1ef459e8b51173e3f5c33e8302834701fc5d74149804e01fc5c08a8701de31843c08baf034603d203fc1490f02499c03f40818102044203fca3f004e07dc32f82472d8a2a1c5c0807f1702024430c8e3082935d340a4820b2d8a2c1a105ca870416269c03f83d30cea009a0a4ca87041605245a8420b82ca07dc5438ee504162ca48148bf084172d440d281f283ef089c543924d2d6a2fbc8cf8325067a268451f813326662d8c086816f0bad074eb5e804d2385071610d83490722279a0adc7152335055639e87470d1504ce60b8a86820301346fe40fda85a55f2063caff15f614e457e40ad83620d72026c04d018e2fbc05640c7818e007407e953f18fa263a07ed425018f02b402687830caa194c8c5868f01871bfc63d40ad809a462c0e2939c809b013405680c3018e04cc07e815b0416197a061c1f7012202b402681f705760a9cb718e1d03a627ea056c04d03ee030c01682bb0202031c0568ecd2b9a012470a897c820307dc04880c388ce3cda056c0c7073e03a42228449015a166c79b40ad83ee013406383770bda0ffc15d8e15052602b44be8af523be2122056d53b03b6033ca9186af06b501360fb8467009a02b479b802d01220fc4225963d00923f1c36d88f8815b040402686530caa030c056846703ee007412180c70f5207344d283c307fe055493a42438122138410e4101809a194c32a81f70996009408082b523225b8c1218cf52caa0a72121cb37170e2a0451c8b8d01ca08648fb86ec8203009402686550186119c06384050892040211bcf7504ea429a080c459260d0136056804d018e2abc91980fa809b013408086ff0a150886348801d0c1213b44754101856a119c02680251e6e1a44286808786ee0cf4294404d8d22119c0268f37010e040410e82b514ee0ddc17584c709a90876adb90ba82031a4402684671e6e021c347906b24e64394475912306260b4c5054087803a021c25683fe809b07dc048844b00920132061c0ad08ce07dc00e8f81217e22ec13a8e1b005a02440e6844a815b07dc34780ad294a031c04896e30186138470c40ad88ce07dc11080911e6e07dc1108091043a040439c869108ce007405682370dae245c4aa824300ae09744e9843f11d6479c8e08e5b0d5255fc7f6857c84bb040439c8653049b15fca278662846f088493987390d2218f411b891712aa1c1412180f70a6e2e1c5408b8d09aa30fa11bc2b514ed088610e87390d22031c3d485ed088a090c4e9862d0dae08da10ec7390d22087411080c70f5217b4222824313a618b4371823794b25132110c1f70122119c79b821d0616119c0fb8bd501220ce45ad84c517c2317210ec73908ce088411b862d0486031c12683e71e6e092c10e424d8e7208dc3168243018e1432121c5ed245108de110869108ce0ad46638f36844307dc01680911132112a105c4050413111422480fa83f701640b241f7803e022a0e9c52713c9071e39186c0837b48c444387ab0436456413b8be6834b0d9c5f24083944e0b34518408194ae020c0408a2482ab182438c412184ea09a46e04073a1d61a4a026d3f1018d00263db8155007e24440048499009a377c80d827504ee3cf44338ffa809b1f8c01f87b7122206f40aa849f093205440908009009a01cc0d290f51b5106963db8155007e054409089110012504c3f1849f037a126402696ff0a3a01cc0d2813f038e1bfc37d8389225a0a9c66341c78d425b54b7f851d034a504c25a81fb280e071cb4e81f31a262a0c0e98069137d074e1c790f51ca1071e2b781c70d76299a0e3c7350b161b0c0ed82ff06721f5a0d2cde11e7e09d480f4073890217ccb7f851d28261a841e584b50f62162c89681db0fae4a1a026d01d1bc64064350804d1e821ec47fe82772041013613a9020801300fc3db81510242055424c81bd027e002403981f704420694356820903a61a8c2f982f3009a1b0c0f081c68413082410541d383a616fa0d2c1a50b7e0bbca15422183ee00243db81bd0412373a105c38f1c46471c138835e83ef07dc104c5f305e6090a0fbc7b7007e0544090800900e607dc104820b061638b2105c7b7007e0544090800900e607dc1049413102e426c177942b2b765264391834306d50826b7f851d18fe37a4ad7829f0fae09741c4837483ef002401f87b702a204840aa84990fc6082463f81f68413082487a8db51e4e09bc7c54209861607de0fb8db51e9609dc7c541f783ee37b41398e2483ef09d4138904080e7002401f87b702a204840aa8499093e04fc1c78073058e12047c3827104ce40dc3568fce80e700243518237007e1edc0a881210016055424f81bd0fc61e9409f96ff041608240fb85f305e6069436182e72aea44940398a1084135b5424082088417127c0268dfd05de25e4ada41f7871e389c4ef827104ce40dc7e981d385de25e2004c03f0f6e0544090800b02aa127c3f187a5027e0e3ca4b81f70012074c87a89de83a7525cb6a81d304130e3c87a8e5523aa4ae20e9c6a302320ebc689919c80131f8c87a838f292e00b47b7803f0f6e054409081f7103e0554a0984a7001206f409f82091ee63e440e985fb07ae0edc3c5881d04aa5baa104c7b7007e054409081f7071e5bfc28f96d50d4607ec016949712ea) (ReplayFast.packedGroup 6 0x166c9b582910e9e01e4219803d039a02ec762403d80f2013405e80d70b9a179c762803d1176166c9b5843300920a4411f87df102a0de4398842d06ee271c4229197037e26dc12e836f24320a8c15787230b92170411a8c7a81af166c9b5843305221d3c0e640bd8b364dac03c843305221d3c05e81cd1d8902f601e859b26d601e42198025009a0a443a780bb085a070c05e82ef039a17347e385e70e4a127411f836d0fc20d0c3da8159293102f62cd936b0866009402682910e9e073401e85cd1f8e082c2f3849d024a447a05dc2e9085901e60248242800338b40288181046e36cc01882911e6e0a7c799800100f201747be804d1f0a17c48938f8101ae14447ba40799e6608b40268f851d66394c6a1809b0fe21e8c02e8f7d070a049c3ca8077289202ea02ec2d512f22f52000cf37053e3ccc1168f831b6601347c28eb300620a441238e531a86026c3f887b5017a00047be807900ba049409d8f3a80bb1e8c3da805d0f2901e679b8db307020e0c7b88f7507264604215821d1e7626540c5891080bb394c03c807702a2514c4ca842b1ee900063da8db3070a049c3ca807900ba00047b884932cee087205ece531a86214444d87f10f46026c11685df19aa108c89a80bd279a183c0838077020a06ec0e0899508723dd41c1809f0c521e543858123024e07d428b42479e6601347c28f830bbe2abc223843d1f023dd440d88511136105488740d7887a035c0bb87a0846f01440c082b300620a7479b829f048e013413f85e7052208dc141823f19e21f641dc88511036384a11bc031053a013413f8f37053e091c1488275046e0ba482f42378bce08fc8cb87d9195e21441dc881b046d0a766cc82751e110a0e1748df484ff49bc861425d9fe609a47cd42479fe609d46eb40518302091c02891a91e6e103453b837706f2021c175835480a3091c0c080510819088e6fa827720bd030ead895ad1b9609b470e4051848e06040748f3700a2021e185837706f23272028c25d04fe03a45ea8f3714ee41ac15d802704460de4028875b2cae021c19f83390be2287c0618529256a2772043c37904960c9459a8b4f247a1fdc8b98807114a14845ad833d010e2d1c9c98b5280a30de4074805120d6331c09e833d0672003c22e427f81d22f549838f37009a0ae4a76835906f2331c19c910d1692375c1a28ddc84fb5b8c1bc8dd71bba331c1a28339169109760748f3720d6013410e83ff04ba53b41bc918b1a72331a12ec0e91e6e08745ea906b07fe29dc045837723160bac2638d79067e0cf455084c50cde2932123c1810bea166c0248243009a00940e28fc70852018c094806f0576462c62d84c711f1090e21281e6841740541348fa280e71e1403941c5809210920c0c1c51eca06047f39085041609d413995d91c0240b414f93b12ca21f34012833d06720c2c1fb8ed51f39082e0e28f65210a082c13a8e008417082c0e287850d26317caec41818302421c105c04d04b906060e28f650302091c81641818416380412194330301090e8258181048607147b28e811d1e4f2c42890090fb248bc171902d298a57620fbc2b9004d0606842818103ee38020c0ceef04ba090c0e28f65007a179c82582e9047e1f644288e8f1d02189414082910301098e033808e8303071401295d91e42060212ec25d2059090e1218343038a1a8c12e902d05de4c84aec425d838a3d94123c2732109090e80483452095082e84281f7838a09d47b241edad5e0b220e2c1c50dd238020e2c867205a09dc84241a3a4b24d149184191abba23e20a1c5270bd6050a079c0f30d71052631889ad2999051e0229199011d05066fa8d99136e3612099c5d10d3e1a8c92a401180320044047410d85aa441a07ad1c91b3d03966db8e2b1bb2361a070ce71037e4092027c01d009e307205bc3df1d5d020e21190dd22cd02068a1823e80ff068c07a833f028e009c3c08a8700fe052451f8081167a1dcc041813301ca4e549498885110e2e7c3de88330f5622ac088810d03e20384071819103e6259c4b580b72bd605045c087890c324e1440e88b907d9039636b80e481031b5c041808101cb132c381408181ca4e5444387ab12b602020a3ca3f00fe2a1c0a48083004e051c59e8773255e23e49ca4147947e009c3b980f505aa01fc543814901061e0414881f3175623e4099896b12ce05c49ca898525262214440888706562e7c3de880f0f562d8c33e8191022204340cd8935028e05040f680e101c606fc5ba87050f221e3c1a5834d10021fbc16085bb050503d603f8149150e020c51f80f5175e0594a8580270ee62a1c0e28325124a2eaa0e2ca871dbe071426c8f8d17d107165439395110a221c3de87ab034f4bdc0f8807d032103d603f8baf0dae28fc03f8a870292020c3c0801d004e1dcc0d38afb00fa3e3407a8b0709fe071459e837f1632199c0739159105e1e9c29b883f12b6329422d804d0756100c26081f713522c5c1fe82c908a907de468873a838b1e040e2834712b62c1a0e2c33d25222c0a0d3c2bb03ee1b5c0a48165150e00740d3833d26663b945a8836116ea1c5c0f2914f1f2e120a0d3ca87147e05240b281f7003a4ccc543807d004e1dcc76f81c51f1a0cac5ee8bd711a2069a0fbc14902ca2a1c5a881a51769052651f814901de2ed20a4c027150e05240d1807f2bee))))) (q (q (q (ReplayFast.packedGroup 6 0x1c8c07c40a78112029c75980eb038202240538eb3027b38b4075c0590255029e04480a701d604f40ce8db2827b0ae48ce81d5039e0f62075c0eb01123d249e4814481d7022471640a781123e040dd8181014e3d2409e8db301d63d6209ec08901ae029c7a4814529da019415a87850279029e04480a70376035ca7682b9033a36cc2ba83af233a11346928379196d067606b808904de3c94b42808901ae53b415c86732a6a021c7998f3b06b21c847ac40a7833a02247c081bb030207742e084a1007e035c030839b104222740418255082a035c041808900c21a0432086230c4a3dd479980a71271077635080d704525784b2093de833b02241e9819d138253020cec19d07a658ba0cec08901ee2b7c7b883db27723dfa041c08901ae020c7c2408999fe0222041c00101ae173401193c901ae09fa01cd05f04ea37d2011c03d002a022415a80d7071e008c79b827f053a41ac21a80f72b8e0ba49834023802a0224716838f002a022401e802307a61f741f340238bd2035c79b827f298a081441287e3260e2e9480a82751bb900560ce808901ae0ae4340803d0f0a0ddcb1e918f00e600547c190c31fe6417c01c8625004603ec78482e9136e45b40ec842317ee0922011c2b9282900560ce82b9282a035c0448061033a1e143498a2d0cda0ae4b1e807301220f4c8c78377007a485400080252bae3b141c78fc7037e127c0f9839b0046076441289cb01061e943f180151e6101862f18060833b06741e983ea833b022406b803d033a07741c7969f2b1a09cc77141dd833a5b5c0c0419d81120ad401e819d01ae316ca768681000200ec9798399104a20843f1889d03ba08247c2864313de16bc2d98f750e46228484e81e70dce4ec493c955d20ed082606b95c703ce0b5451692792bc2590483b41dd9f0640ec7688408838718ec7ba419d8112035c340803d033a00ec000419d80024bcc1cc8821113a067489a90c31f0a09cc81e419d9e663fcc1398fde81130ad406b82b90d0200f4433819d038617d40c08157086a07741028821113a44d404483731fe63f7c1368f9a83bb17d415c83d30411070e43382b503ba219c06b8cf7056a467c6fe82250a19067643380d7207a1ba4818403d807a39e47298001033a088474a8d851d3221141f087cd0385088601e90d31ca50116022808e841f4c2c118403d90ce39c474c803d04da0dcc72f42098b3a03da0fac0450515073627984eb1b8d070e71f849f2195067674c8caf04e60094738419181ae197a0c5c2eb051e083206bc0d7003a01340ce85eb031626b4326964f0321062e0ce804d2552062a0c8c2b90322067601681c3033902ee1e98ceb01760f1c6cc41c387a6082406b80f6833b06ec06b83fb009a0ae47168cff007a0674a5890fc807b00f474c419d809a035c10783fb1c5a49dc2f78245001e1a4400e868f0c9a28346fe919f056a2c9419d850c81af07d40e6819d009a070c06b83f307de506ca08820f00e20f3464b41c3809a07d4b0781c3041e08261d085ed2caa0822105c181093241620fac19d005a082c338822104161a44026820f074210ec0fa420b809a06741f79191041d070e016819d8386067406b804d039a504410583d100ce37f2105c5eb033a035c34881cd009a198431781f5acb207f41bd41cd8d1e2bb20e1c19d003a0f040e1868f0e81070e0ce80d7283601348888c9681af1a44347893b0c9a035c0e1804d041e007416183f3135a195464b41c381ae0b0c348864d0ca600743048a190d3e176206bc449088a035c07d41c1857252c48ef41bb871e00020cec2b90323013498c418b85724c620acc9830045055e2f285e12185054683581e682931494789413b861a40aa093c54f172104966a9800282470bf47b7410b832252aa083c79f091504164f18249215d03a6ba996af0d81035ea5285ed009a014c91683a52952041c06b83ef01d2257437a86fb0d622a742038eed2d2e0412083d22d003f195400f804d062d0416a5882b51f3d03e617d86c081d317b435e80f92849035e3d485ed00a648b41d294a901ae1a7c34e89171d49035e8c5804d003a325c8da80d70a5a03a41e1892881d301340a440d7803a4ecc96f966f267227c49b29294817736e40c040618bbe3e12000c0010302014602880e900a6007405d87cd0b3600947e3837706f2462c06b833f011e018c0308019025201bc8ef8921085e03340e8875f1aba267a06bc0bb00a202f6094806f1a1502ee02880e91e6e00740298db905f648b419188e307fe4484835825f00e218248c1925f06ee16d2028d1a900a101e6111902480a306747164001830246a400040499b323c2413b8ede807b39c413b8d84800306040008049084a0604028800100f200f47c1859b1ee23acc0f38f25004a3dfc05d8f3b0eba3df405e859b26d610cc02487311c2a29ec02680d6817b166c9b58433009a012404787311c2a0ad403180bd01af0cfc2f896ff27be147c0ad40bda3163dfc25b95dd01ad02ee01e80251efe166c9b58433009a01e47b880bd056a462c17781570176035e497807e817b00f403c82ef1f06166c7b880251efe0f6c0268eb302ae02ec373833d229a3df4085849309f102ee7c184b716b617c43518f7d0c2e076c35f84a92bc22fd203cc1c503ce0b540248bd50be21a8c0ed8379011e0ddc03084d0807b) (ReplayFast.packedGroup 6 0x1414080400f802e035c75280170286005c00785eb0d7a57dc2be8549009a035ca9f96ab0202475c386401784fe007c00b80550a0e0cd202ac05504fd005e06b804d002d003e13f80d7009a08dc0079269002d003e026800f06520472007c0d72a7e08dc1aa827f24d20a54053943f24ca0a5406b823724d254fc01680d7046e013422782c315b63bd41e8800f00360bd415740a781ae54fc317865b287e0b0c2f7802d2422029a14ac0d71d4a0a542f694f329b10d5613f856b01ae54fc222835506b20ca411b9269287d0d66080835584fe15ac0a1434dab8e3f221a5c24f02850d26127895c866b01346fe8329809a00b41664317a0f208da181c78115390bb6aa6939485cf0cd45cd427f81ae197c127c0d7009a0c5a0a1c0d702850566112854f0806103c0c488d70a2a05cc23684ff07764e04024405581ae1abc3968055065102a615080a9137e0562061ca8300fa051205bc0c30d6e02dc0bb8506845f566417640c3818605de92680d881871adc35986bb016e0334061833902ee1cbc39a82e72c9e019c47091a503660f420bbc043155e0bbc35982fb05f20b5405b804d2b324b3c8bf827f09220bdc1bc8061043e3b7427a822e81871adc05b80cd05f2087205bc3af023e036435b86b30d760024026823706721dec0ed916307d2458c0048aaf22f602dc200817709720f041b18302816f49340618c19217655bc60640359416283a019c035006602da0e8d017216e3e147fa95d320c1058e0ed82b0823f002402680d904820164926811f03a214dc2b7813122b6058c882823682c72f540b18b4f16ae009c0d1822c83a3093c026959901b201644e1910101b20de40e888f4849f002406c804d01de0164159837706f2074402788f5049e0c72098c0ef261501260248130815b0124056431b80920c6a011c049004501860248060868f0124886433b8092131203fc04900fd08ce0248232803b007486441618092058219ac04909b50c5e024831683d701240f5432980924652168c04905a10c7e02484ee823f012408f431d809239da176c01d05d9015600e8054801b012400641b3803a06ca184c0490c010c1e02489a0860b01246454303803a2392180c0490a810bde0248730836300740d842f580921222175c0492ac90b9e024888e85a701243ce42cd80924c62165c0491aa10b0600e926a8577012491b42b9809246ba15ac049225d0ace024891c855f0124a1642ab80923852154c01d14090a76024964c851701244d34283809243fa13fc04925c909f6024838684ef0124b71426d80925082131c01d11a109760248a2084ab0124ab14247803a1b2a0f1c01d03c5091600e8610848700742ed40d98092036211bc049057500ae00e802a846b012451f42318092292a116c049146508960248a448447012450e422180922922104c049146907de0248a3683d3012451e41dd809228e20e1c04914a907060248a50833b012452d418b8092297a0c4c049148505ce0248a4082bf012452e41518092294a0a2c049147504f60248a60810302046f84125990218d4598411d8a0a37f2048d0d51825011e02380908233053c63840fd853e29dc19c837706f20aac3eb818a81f31b8c23a40eb859237f206dc44d132e115a061d24d01de1432056c4ef26c1029e02695ae812715242be8dce80e712e46ff40498092219c000838f0092011c0398f368107188c312808281171a5c34c81e880df06ec1fd4049808e38b4037808b008e024c0c4918d0091024e8c680470116036c67f814080df022c06d80471bfa132c03781f70566467c54681f313fa29e2037d5cf0116036c03781bb008e030c11182b30a7e41ac592819b07f6328a047c6b72611022e02380c32d76092c81d8fa9008e37ac15c82b313f641ac1fd91a922e901be716804780de022cb5d95cf0126023c02380a705660542053d36b0ffe079a023c06f008e142441d875f2cad024e15993b10dd2079a047c08f03ee0acc9d880930c3227cc81d409380de046408e81bb0572079ca3f82f713c2257c0c98c0d2185023e03781f703760f2407b8b8b0c2e40ec19b8a80811303bc0b24073856634a4045406d80020e3c035c2f90672286a02ec11901f901460218262805f01b40894023803a010c04980ac802b010cb17898680130ad40448023001202247c180d721861a0482f80150e4a00040178431008221fc24d90ba802b035c3c286930012417c1bb8089057242fc00a8e1d2dc6014488683391a9a3cda028c00901123e0c15c82e91e1201441919236804700041c780091f0638b40358022802b0ae41548014805f002415c8001004a0e3c79b8e1d20d60fecb714009856a002402e802e80c3010c1e9951d01ed017602e80090112035ca7682b90376018409f80731e6e38b4043906b06b22f5401c83fb04f901ce0dd806b8086022406b87850d2628b40f3802507d658d404740618012022406b87850d26018414e8a2d1d890186044813d00960ae4035815e80bb035c02e80a500e50176004802f80460002004c0a7007a022400a8db301ae01847ac802f1d6606fc000969f07ca5bac1378125104a3c94716807d02e6002402e8f7c8107070c799402f8112035c053802f084648b4802402f8002022406b80a7007a00546d9802f0106018434083e510ee190c41085b3113a22842d78e2d0dce)) (q (ReplayFast.packedGroup 6 0x1182013c009004d07be0048e9e83b7002418e41d5801207520e2c00913f5067e004895e833b0024141418f80124dd20c2c0091801058e0048c46815f002462440ab8012515405580af041a0a5c0b1823682bf002439a85670ae2001c8c585a10e5e4c2c64684191246083414b820a82b700240f98027053600320a8c0070be6054417991fe82a346c436140dd81ba526a0a4c6ff19b9023e047823482870cf483b41359276083c0039602824f0bcc48c411d891e0002071c0e3022100d601a82b08237096c124827504d237242138dc4823324ecb3c405180a20fda07cc1bf2d1a002c305405f8012046402f833901f20ce489696ad001e05f437181c520a64f24516957f118e348c0934119808e0ce407cc5bd1c59017eb56833900be03e408c817d00022a0c03e87231722049c08d82892bee0472093c57f289e087c10682a5046d04762a684a118820404621411ba072386c13983731f01046607c8a8300fa5ab416a810980023874023837307a62aca07cc05f067244b415e819b033a0544541821901f257dc5c8952f03e503e610c818b06020cdc08d8b9080bf0ce402f815f033a04f4ba98a8303e60b2c003812703160c0419b84f10c71017e0be805f188a312407c810918562a0c073807d02d60bb462584cb2d550426b358c4b02d62a0a07ccc49188a1dcc10d8c112b4e258c5e98c2b26d60eac4c58a8280bf0ce4ba98a8303e6001c03e805f01f2011c6068e1c81f30ce41dd81b301f1017e541807d000e017c6208ab7188e21d4613405f80fa001c0848c431852049c02f410982d62604612410189d61dbc30b83370cb21efc3e088ab117a579a07acbfd17fe2fec2578bf881df002400380f101ea467c084924d172203bc6008c032e9626045fe8bfb095e031c5fc40ef83e6085c03e816f01de040401340ef83e6052c61e819f0a8a0b9c07741018296185c275814281eb001c004821700fa03d45ff8c411886185c3b79593017d03d600380f10012085c03e810102de03d40f982151722564c9bf87bd110a4e5462391bf187503d60038217024e03d40df8d45156e08ac6234101980205ac60140f5842e063c7c787bd188e221491840cb9dca32cc6fa40058ed21b340658005099e580442f86830dd503be928818e81a7244ca6987492471031e30a876f09e6031c45888bf2bfa5512063c7af0f86318c0f8934e81731554918888311461db491a408f8446023c11084eb029602e419c82090012009c30b81428173088c047822109d6052c1088325037205941168009004e1dbc0cc86172a4209dc6988f1302e613ec112408f844606e419f8165045a0694044c007046100c606c803c802b0364009c0b90079001e00380790d6e005401883492d7a5aac9e78c990112023c03f80ef0eea1cec13180131ad20c2408c82e4802741440f7814923920a2c03e8a7a800f01e435b834902b61abc00392a70026122c35a90ef00f200c464c8089002a01fc35b80ef01a60cec07a8d7f018d034e03c86b700620d24b5e96ab279e02240478bd4800f01e435b803106925af4b5593cf0112023c3ba873b17aa1c4c01896ab00f23264044808f002a01fc35a86b70676001c16384d51bee04d449f8f3680631abc35a86f50dfe076c123811d233e07f401883c508f100c60ed83890e261bd469183b1011201e407780310832040406d4031802a023c044807f0dfe076c37a807907620e2406984ff20a21c8c0188991216a4c1c24b8edf1e163acc77e82e327dd04066a780fa81a7076c1c487130dfe467c03c86f507625af46918089011e005435a86b701de1dd4b8988e90202034c06d90ef08a5034e1d0904701a635641ea416194d207ca00ac6b5030a1bd40ed824707121bfc03c86b701de005415b8165279203ea00ac18503b60e2438a86f507624ee403c86b701de058400a80db2c6203ea00ac18503b60e2438a86b50dea091c1d893b900f21dd433c945d201e005422b41858d6e0d2403c95990d6e0d2403c86af0d6a1dd40c2859b038a08ba0c2c0ef0d6e08a40b289e5030a1dd419e871712ae011c35b834900f201fc1e9826320a22764480829915d6341c8bf8e6b2b8e4222114c6b50d5e01e435b901306924b3a105c2cf046d01e6114807f0d6e03bc0b28ee500020e3c24f820b20b60b4437f807884530b5c0edc6af0d6a076c114823685cb2aa426684e5154d0b5e397807f0d6e03bc3ba858b13ca0e2436b919f02ca0b5c81b8edf03de053c18442d78e5e27948cf87750b161b5c47c86b701de05943ba872f0d6a0e2449a807f0d5e0b5c18b81f285af0b9417182d706090c5e1c48a7b02963c12184ca73099a139453743059dae163475b40898d6e022203fc00900fd0c0e06796e6826304c4b674109809a042217ac009046d0b0e8cf800e852b033c8cd427f819e53ba127c0cf22c50856067877b22c50756023830482870cbc378411d8eea31b2080c2d5153100163b4800481af075418440a7a316003a02ac8af112d007e10a82130449003e1a5824f01ae003c00f817d040e01342f594cd0cb60c5c6fe401f801e093c06b801f2de2509200fc00f003e12fc12780d71d4a17ac18186bc803f093c06b8335001e42cca12401789ee3b92007c349001e035c00b89cd0bde54eca9f865b0c5e007c11b91052439007e007801f23520b0a00fc00f28fe) (q (ReplayFast.packedGroup 6 0x11a057c85f10de0e5204bd26905e9023e1d5838a80f31a248cf403fa282144c1054031823636f2009d1ad05e90026b3880f117222a0c0068593001213ac018813d015e1dbc009403189d61da40a28013842e01f40b6927f030a260406380f480132e44541800d1896300c0c58163187a05bc03e876b00260024b0040139506062c10b88c90f7a5b040cb400d97de462c009924d02ca01e401f8081037606040068af3006100360dd803f0102023c8b3800d118d023e926943b2c325bfa03cd24d02ee0c1c01e403f844e00fa030c207027500fe009803f0a022e4454180c3169a2e6c0cc8026807f004c926816503e609743bc85a900c22a0c2b38b91007e01e427e808f23f659dc05d408f804e303c08081c280f32e440f983a123f62f646058c0900f2230c243957f180a080c8e54079972204fc605838d181100fe02380252315004e5f78007249a004c01f8b90802707cc06c919f0026023a01fd24d03e62a0c0a5918b2ce2467c1918ee5007e009c541814b0ede554c08081c0807f03bc0c5400b8002002c1e980791b8e20943f1831b1dbe41f4812400b80020094374838f00160144724400b8dd2000403c831b1dbe00940538f53071e199481b8cc901a6000e01f83d30bca0e6c41287a50f6e01d420b80030016026404b8153030e060c0ff87a70221034e76f81bf1e8901e6012831b023900b63f68204804b1ba401281e707ea00b403c93c908ae114417a802507e64dac06980db0f0e3c541ba91d681b701e400883f5005a402c22b8451004a0fcc3ab919f1e29034e016802500f20fcc1fa801105ea1e049b586e903ce01949e48a2d20163e9a055c29105e901e601283af07ea02ac03c831b01f501e6ba9802d03ea034c03c801d22cd01e603c919f0a0e03c402f8aa481a73b7c07081f281570ebc1fa83f305ea4dac05581f1273a076c03f96af1506051c14481f302963c1a055c3af233e07d4126409b804e2a4454686170436034a041c2152ea6087c067801d052a56643888083013659a4068805901b64a84160409b800e0c0c98182fb25a1020e06792cf2b3208543bd821f11ea13d40ef4081809a0b0a038d36b05e901862b881608083067c718403b8c32009a010c18121463dfc85e956f0082188c88c806107cd00763978735000e02ac00680190d76008401d8071082206cc00e82a911b6140c60d8fc680e31ce4055800d0882006421c803b1ede008416a856b0846001c391949b08fe30640388f7f217a02047f7407181560084003850c8077008400c800d0aee1104055800705f20bf40f98c1902063bfa010c3d30e721cd439780ab001a110400c85770872108c00387230076236c47083f707f601c428382d518ea19ec010818108ca571c04140718d7611f201dc3d308461c8c00e861f00430b540f9803d030200ecae38fdb1f0a0bf45c74019801a001c985839d0aee11042b580ab0e6a026c01080dd06c6083c00c83cf097201c48de8c190fe901c61e784b9022d006639a872f001a15ac003930b0136008400c80dd041e02ac033807102f6140c60d95b48033108400c89f481bb117c56b8d1080430bd439a800d0ad6026c21c80dd0aee1104055872f0e72001c985812308024904a4d8421004205a41a38140824717cc09a90f108be2b0206ec09b001a15dc22084390156001c1f994ab03e60aec77f409b8136455404d800d087215dc220856b01561cbc39c853700ea03dc003930b080603740f9801f02a20fdc0ac8baf16ae2ef4010936b02b62ddc82a8133024641ea0add3630f8a468a010c4210a6600840b4949917a90566265801f01ba100c0f785991102220c43787c702b608d41168159234614cc0fb415b910221bc01381a311fa056c9b58ba30a664d8c5b9415b910a1ef459e8b35168a065453c4151804e07745c381a311fa2dfc9b58b368137003421c80f70aee02ac00383fb004e026c0a884cb03ba2e1c5c581c52bd105461fd81179832087204dc0070be61b0c351850d022e30640a8905b16de07cc1b08b4a801b1cd40af824f01b2057c003808b0e6a093c28d80ab0e5e1ce4391809b02b60d8c3648537004e07cc01e82d3003e0b9c00686172215056e1fc82f4827f07cc5c8814f17b1048e829850681370084a208169293200f40f981eb171e026c5ea408b8e6a057c12780d90d761cd40af824f0a36143c0558739000e1c8c29b808b02461ff40c0803d05e60be416a809b1e162e3c85b9017207a1264429832d164d026e3fe8181007610d42f28b9101da1d9c312864701363f6c44d83d310a2011c1428e7b068a568a091c5370e46001c39c87350e5e02ac0af851b049e1aec04582d503e62e3c01e830705ce00342718eff024606ec07b8181086a0d32091c2d50e462384b3b801d0302187c21a926d1f91022e9af966f05fa48b409f82d501da009c01e907f030211fc18382e7001a056c3b784e3110a220442d84a30246074421a814516e257a41b886830c2a183404595c7238a3cca0afc0ab0e6a057c2bd822905f6304a114c22b0156057c2bd831f0e6a08bc17f8663045245e2117c2f9182508ae055815f0af60c7c13e80b719fe0bfa0afc0072616323420f915b015615ec49586628157467c2b885670e5e1cd48c585a102be1aec35980ab083608a617a833907d10026004827a8417002411941f18012) (ReplayFast.packedGroup 6 0x894198807d1bd500eeb578164806b00d41e9804700763872004c3d30076011c004803587a609da018c46b2591002660c8e28800b009c28084fb012600c4004850109f6009426595e5001a089c3c3939d118214dc002803f006a2a4465e807d1c2d00d6013876f0c2e00d4366974b1ac22a4c54580af116900d60138a8913022e82018d36b07de1404012800d0062467a002c02704620014111403180d61b02004c501001a089c9ce800901fe4dac1df867d220a0ef401a820d233e445c8d680310d8100d63c384f50a461d64a2a8035233d00269ce8787044e003427d85010322002401281db00de0fbc8b381932dba238453640318a0213ec05880ed213a3c6416286a6800b05cc11080050311002600e8021233e1644026878703761404012800d0d825a74a138339190202649ae926722b600241598261006102660dd8025055e0fec8ed92e681272a1c5d98bab2e9608d203dca9301e208c203bc8870f5601dc455888110de12c446b80db02aa1c2c31386130c1e186403d83b4807b000401e81571972026404e851880f711bc29c9231110e1eac03b88ab110221bc41f877322b24bd40d183ad271601ec04e80e10962145c0d08c948123465c7f54073886e09d4059405d86f205e202dc2130422088a02ac2a52055012e17792e2805f0bfc16c80e2804700545414021804207ec074858e804304ac02c96af02ba0bd40e5853d00b2087c0258293005208346fe81bb139e143200ec021003a04ac025821f00b25abc048853d03ae141c17a812f159e5ca414980a504861f4200eccff00aa087c0d4801d004601e4062826d056603bc0cd817f0fa2033c017402380b6008437f801d0a0e008200ec023003a008427f86c10042008c27d805b009a015412c821f03760bd402e95eb01a2032412187d1015206b4149405d85ea0074010826d056601742bc405b80aa096401081bb0046009400e96af233e304ca13875126b6273c4df405585ea0abc06c80210046009400e81bb00aa01e49ce8441220a5a746b64055857203640108023004a016c02a405d86ee0de407a40558042008c012801d0a9215f44c8402385ea0084011821f0352096402a805d0cfa03fc9b59105014226fc1788f190976141202ec02304b2015406b85370c8a017403c8073019e3fb2039c0d70566044c79b405d837602d40138f37054e0a944ea827703ba35145c340558042035c10f80d10192031428282430fa20a9479b402381b201749348055220a11049ce80d908460084011801d1e6e38b487291810336246407d8bd504ee042202ec02100aa583c0118f3680ab4dac05a801d004e07cc02e8b8d03ba2dfc109866726ae039c5c3810f00f21eb402a8b8a80bb06ec07b405b83760fec40f928908824e8a011c02500b900860118021036a06a400e80a32342462c14e8092804700840d48023055e044a011c01d004206a405181f904020ad414e820305ea008c3ad8353056201cc234805b21c901ce0108203035207e410082b501b2028c17591a1053a37f400e80230eb60d4c17a82b100e61d648c58423015a488c02dc19b00b503ee071802703e6152477483670c2e2f3a056d60f17aa35e42e18e6680e70cfc02dcbd501c50076003801c804700840da80a300460bd410181a9055e46846fe80350cfa346406c82eb014e3a342264023804206a405191a106f237f2010c0211bfa008c10f83d8804703ac010c0230042007401782ef0d8100be02d82a106ad008e2c88023005e30846488356805f008c8c58021003a0ddc106802f03360c340be85dd01c500be16482b918fe59bc1ab802f0125008e011821f07b201cc01795d080e73fb4177802380420074360402180f21e04010833d067e038c12081fb0046087c09b83d900e63fb49b684710e363ebc20084d5131101ce17a83d903f6090407180a522560a8418a89bf1ad25b345ae80d10486100426a402380420cfc0fd824101c60cf43c08079016a0ae401182f506ee44ac0ce82a1000e0c54b378d3f1ad207cc2a48073151a2a2c9408a9280e7009c0d2823117920ea46a24023867a31fc1ab40218f02304c075401d8e2e003400780ad055e466c00e912705ea00840119105238603ac0fc850d23720fec895807306c50086006800f0e2e466c00e82f5220a0b241578cff224e1c8c010850d0a0e0fec03983c103ca511c79b4021801e100460c802081eb51cc38f81b522560a842c58e930e020832078c027179e05ac5e440cd8336038a062c1a90a7a031200ac0270446033400a40cf8f0e304c1778594819b033454680cf00f22a42067c0cd151a0034549863f1f62229c451876b03925afc54587070e4d0336111821b084603c4067832101ea088c10d8593000e08545488a8b1846299404d8a81150a0334041924281eb088c067821b0ee629e433488e715260854545853b259503c65498d1f2441033e111801588460052015c21f0aee033c13f97530ef61aec17d80ad259e5c840f09597048a0bd409280c904ae00aa071c0e301df003403c86c081c72d445ab822d004e038c5ad816b14f5038e07181f316ae009c3b996af2ce629ec1a38325207e2d1a071c22d16ae009c2a7834702ce29ea03bc07701c5038631087070e1644f206ec0471be9036e23784aa815f11bc05740d3804a011a063c00b1bd5030e6f580bb8016)))) (q (q (ReplayFast.packedGroup 6 0x41a00ec00305aa059420980050006008416a802d1ad20d04189801107fa097c1b186c08023005c360800d02e9001643380110dfe000c16a8011007600b469f8377037600bc17a837705aa0d04188893d06f20a940028a0b041a009c0f9801d0572185c5bd81b7152208845e38ced0e2a03c2017c2d5068200ec02b800106220bd41528253004e07cc10686171c960d840d88b7a805b021c15282a700b90046209801080430cf4988401180060b540088165067a43941fe837705aa005c01086a3005900860008d69063201fa008c00305aa059464c800305aa0d0418594ab1ad1000e071801101a60cfc17c8021000500a66c7826f1d51008600880e301a601b2008c0e305f6008409481bb00a2004401081bb055604a401a80010cc606ac07182f91ede0cfc0148423249252acb7f8f691eb63adc72a8299011900a600086630356078407182f92316513c04196ff1ca20a645c8401181c60be417a802100224684192833f067200d403a812903763dbc6e68029231600042118037004e07cc02482ad1e22016c343861707322a445e3881d03de26143c58bbb229257ac048402985f20cfc00891a100ea000401381f3055a185c11082e7173639642a9818f001a2f1a010c0e3067e00d419c81bb08020152001c001038a09dc6dd40018102000c0008dfd00420b540018029047200ec16c4021805e038c0018001047256bc17a828705220084021402f800600a411c802e800700e402080e3067e00e4001804185aa00ec0254003812a038c19c837705ea0a4402381bb00060acc05b852a8007038c01a8047000208e4001810500e6022c1ba9427191a04e201cc0470052000411c8039067e001c48c80e3009648b479b800121ca170c1fe8277033e026a01cc095006a0ddc02380010072008406c82b30096038c05b804f0672488c13b81c5008100e601382f5054e0a9401a837906ee011c00082390072027416a823d05ba2a7c1a083130622083427a81051736185c032409d85ea0a9c14f803506f20a440238029000208e407183390046439404e800307fa09dc0e28b5f171603947188e091af6362c6ed82bf039902760238023000208e408c800d2956012403e80e4812b000411c8f3680e7000403940478052000411c82f50522011c6fe802f004200ec16a95af053e010a023c4230002025401081bb0096038c19f8339006a0154ae38046812b0bd414884230376025401a800385aa000487482391ede08fcae387d91f7a214407e8002812b038c11e81bb05ea108c014800100720b7404a86ff00f2246404e83d307fa01948728120813b038c0148001047209dc2708148812b038c01c82dd047a0bd42118001006a012c01d806508020712048d23f1751019600090e9005240346f28e6d20460e6413388211f4a030414f8fdc80ab009c0e281dd171609dc5408b5f0ede085c27380be808f26ec7de4043800208e40798047008637aa025c0291da900b604382a5009500a63518029005a5b6c00392d0808f000413982711bb6465c7184043800208e407982752092465c7f1402d85ea01940148377007200b487080e305d20154021402d8052038c01c82e900ca0ddc02682f50522000411c830b008e36f47de8043006a171c0fd8d2d0c4a1cac1a1802d050100e600080388087000411c804280530bbc0324003800200a413a800280cb000411c8e2c808f0a848f6404388c609d45f1402b9a66001ca4740299b02382c6a18dd4802f12dc00389a88007425c0488e86800306ec000804701a60aea000c003005208e400082d501a6029c00880171eaa02547888e5d013a0cfc177922f0fbe20541b783690e460d0c06a82391cba3d549e58c9318d1005e06980a704723dbc0018029006e000416a807521b61f843ef87b50f46205400b905f1dee425c8488e87037e0dbc39290930056030c017818d04a203e484693c3126100ae17780fd201a4f2c7f5401780060004014807504e6030c19f83771366009c30b806506ea329c67480168007000416a804701a6029c1e982ab005201d40158a2d00ca3de4001827301860cfc4e489b306ea5a7432490d11a465bfa015d5c71ef2000c1348a01093e3982001d5c71ef22a5c24f8ea080030004071823b047a0aac008802900ea0e3c00182e305d20b74061837906ee32d401580431336018463f833d293202140099473014227ac21040a1871e034c05389f908a2076a042c0d3008e0d441a7858b041a06bc15182550965010e75f879680570de41c7804701a6029c1e982ab002228b403289c90d5a162c71b8edb040a5b6441080c11d9e0a7c14792b71eee49e48e58142800732d4001838f01a6029c0148d0480073b94071802b037200a411c82e10cc625840d5804701a60aac1c780e3014e5264b7f8e691ad2340c803904d000500aea858075019500a60428075008e031c01283d300860b241d782f72792073c014802b067e0b54211918b009a06ec11c95c700f63d547b58725013b3f0484b4029808e0094014914700ce018c155801d231608e40719499021635a2042c04704ca09cc192802527923f548cf81ed064a021204dc04d1bea0ba416e8da3298a379a04cc3650171017eafb80e280630eec018805e8127086c10c822280df009c5468a911d162a12035c07d013500ee13581652ea600ec360403f951a) (q (ReplayFast.packedGroup 5 0x37ac94980df13e62ea400280238062141a00fc2771716173c5404015806e1ba401680150462132c02f81f31ba2220c3e38555003e088c01184ff00fe05cc0a59209296a07dc19580cd0411008e01382770cde077200ac0370dd200b405584cb00be07cc00f8039004e4e54440880f110a201c3b98023002a240c47f8a930aaa00ec27f807f151201dc5458097150a199c9a38be7252606f404f826f27264ab453e80cd14fd00ee01382770cde2a0201cc027272a221c3d588850f7a017c0f981a7029601fa01bc0d31c5900b60138037000e2f1c5468617066e00b400e4037806e2a34016c6e9044a01f46f5832b066e2d9c0168bc6806f2a340138bc90ed6089403e80d31bd656bc195833700222d9c5e380cd00be0e2460390e303e601fc3828dbe801b1ba447c800c80670b5401d40318062038a017d26101c500b609380e28057045417a400180020ab2014c2d503a9008616a950a803b00047a8401b80023e0a00cc0011d6d005e0008278802703fc17a40058cfa0bd2001c0050252004c16d80028027000400282771b6500360008f7e800b000400182d5000a1ba401280bd001a0ddc15581bb0026005c8a383d900c6019c0d481ab039e5264b7f8fb51ad2130c6e9401780020b54009896103b252640d58d692dfe169c03f94aa801b0014164837906ee000c16a8005017a009437483d30376006400b82d5017a003200cc00105aa07cc156801900f2001ca858eb71dca0d9c6554019800200dc16a8019029e3af47198eaf1d56071c00e40199df2009a00bc2ab00c255d418780852931003616a84dc800b219c006800305aa00ec002801728560c7c00d401780060b54006803b005a2f52006c003000a00342c8840105aa01642f8802b17a90036209800d0801004e03c8594801b001400182d506ee11dc1bc8131002e17c40f1802b1b620a3400685cb1276004400c936900a625c409683ff002629b200cc2d50056006a008c2a705e9003636180070d8900161e9800305aa0014008803b003206ec2c8803306ee1bfca15930b0e460034283811f084600042c8800305aa0d046de8daf223218942e3921725c10066433801100060b5401d800507a6433c01086ff28564c2c006850700021c8c1bb800305aa0d0497f830d1b7a1cac6d78fdb0c4618945f985c70032466c0e986c715dd00860088003092a0b5401d8bd4803b10d4aa840118826004466180028023001400182d50022001c00d873708010046002800305aa0d04ada80110801006e00095bb1a7e36a416f8028800b000c16a8005003a00b41bc83770dfe1b041ce800d0e5e01a45388a0b0a0e45ac660801b0d42) (ReplayFast.packedGroup 4 0x132c012807f007e086c9ca8885110e1ef43d5800d029a069a009c009001e00040018029000209dc0618331001b001c5494009801e002400a800d0006004c000400d801e000c265800900190056004800f000200d40e28b8b00060ccc16d801c8013003c00080032d5e07cc1b38015001200cc0108ee4802b000400780032d5e07cc1b3827701b900460008011002737f4086800a8023132c006c001021a01ac0614009ad5637f487d800a80030004002c04d000500068cf8027001237f43748005000e5d4c07581f3028e0004a55861719d20062002c009002237f400782cd001a01ec0098221044613c400240138dd2009c0098a910c2e006a009c027017627cc06683d301261dcc0b58b7b01321c240f9821f18261d4c0159147008a329c33185370356102c5e0863f007900366fe82cd0f02256c0064011801237f454680bb06560cdc5b396ab178d002601384cb005a004c00391c30012034c049801f03fa00dc8d4801504420124745802f03d20044011401581260054013877300fa05ac94992971751005694b806e802700b42658037002a002401c81dd000b009c11086170ee6088c0498049066e3a2c0f48005002600c4038808f02e500e600486e9004e132c00f80391522185caf44039804e132c9ca88870f561dcc03e92f702d6))) (q (ReplayFast.packedGroup 2 0x34c411a400d800e0224004c4cb000e009c0008009006a08840ee83330c2e009437788bf0fd6005c12582db2b5d002600380ab044a00043c0801512b62cfc111807f02e20cc4a594007801e000c00380110025001e0098009001e0004001800d1bfa001cb55800b064e2db2006c013001e000c00480270002) (q (ReplayFast.packedGroup 1 0xc0038001001237f4006803504420774199800a801b37f400082cd00165aac19382088013001c112802700020024118975303e6003411083330c2e) (ReplayFast.packedGroup 0 0x2919f001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33438 : (runProg 6 (evenMask 217) (s33438,get4 s33438 0) p33438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [42] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4285 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4287 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6405 := (m.poolC false [24, 29] [30] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h20 h22 h40 h76 h84 h86 h88 h94 h96 h104 h106 h116 h122
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33438 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3559,(R Z7583 u94 94),(R u1 Z3 1)⟩,⟨(R u79 Z747 79),Z4676,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5622,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u113 Z2632 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u20 Z160 20),Z3758,(R (R Z7749 u40 40) u104 104),(R u20 Z160 20)⟩,⟨(R Z1045 u22 22),(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2122,Z5996,Z2122,Z2122⟩,⟨Z2859,(R (R Z6994 u40 40) u104 104),Z2859,Z2859⟩⟩,⟨⟨Z349,(R (R (R Z4058 u22 22) u76 76) u86 86),Z349,Z349⟩,⟨Z1341,Z5112,Z1341,Z1341⟩,⟨Z2285,Z6404,Z2285,Z2285⟩,⟨Z3116,Z7150,Z3116,Z3116⟩⟩,⟨⟨Z568,(R (R Z4308 u22 22) u86 86),Z568,Z568⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R (R Z5375 u22 22) u86 86) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2401,Z6721,Z2401,Z2401⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7274 u40 40) u104 104),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3635,(R Z7627 u116 116),(R u65 Z28 65)⟩,⟨(R u79 Z788 79),(R Z4742 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1923,Z5784,Z1923,Z1923⟩,⟨(R u49 Z2705 49),Z6869,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3817,(R (R Z7797 u40 40) u104 104),(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),(R Z4976 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2154,(R (R Z6075 u40 40) u104 104),Z2154,Z2154⟩,⟨(R u122 (R u113 Z2946 113) 122),(R Z7028 u116 116),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨Z406,(R Z4108 u76 76),Z406,Z406⟩,⟨(R Z1392 u95 95),(R Z5173 u106 106),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2329,Z6472,Z2329,Z2329⟩,⟨Z3175,Z7179,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z631 15),Z4436,(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1759 u106 106),(R (R Z5391 u22 22) u86 86),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2493,(R Z6745 u116 116),Z2493,Z2493⟩,⟨Z3375,Z7322,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3682,(R Z7675 u116 116),(R u1 Z45 1)⟩,⟨(R (R Z911 u84 84) u86 86),(R (R Z4793 u22 22) u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1959,Z5811,Z1959,Z1959⟩,⟨Z2774,Z6896,Z2774,Z2774⟩⟩,⟨⟨(R Z272 u22 22),Z3866,(R (R Z7828 u40 40) u104 104),(R Z272 u22 22)⟩,⟨Z1259,(R (R Z5037 u76 76) u106 106),Z1259,Z1259⟩,⟨Z2236,Z6148,Z2236,Z2236⟩,⟨(R u122 (R Z3014 u106 106) 122),(R Z7057 u94 94),(R u122 (R Z3014 u106 106) 122),(R u122 (R Z3014 u106 106) 122)⟩⟩,⟨⟨Z460,Z4172,Z460,Z460⟩,⟨(R (R Z1444 u76 76) u84 84),(R (R Z5323 u22 22) u86 86),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2353,Z6548,Z2353,Z2353⟩,⟨(R u63 Z3234 63),Z7223,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z689,Z4506,Z689,Z689⟩,⟨Z1799,(R (R Z5410 u22 22) u86 86),Z1799,Z1799⟩,⟨(R u113 Z2526 113),Z6766,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3437,Z7360,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3718,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u65 Z115 65)⟩,⟨(R Z967 u84 84),Z4875,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2022,(R Z5849 u106 106),Z2022,Z2022⟩,⟨(R Z2804 u86 86),Z6927,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u15 Z302 15),Z3980,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1296,(R (R Z5076 u22 22) u86 86),Z1296,Z1296⟩,⟨Z2253,Z6220,Z2253,Z2253⟩,⟨(R u127 Z3062 127),Z7114,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4280 u22 22) u86 86),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1506,(R (R Z5343 u22 22) u86 86),Z1506,Z1506⟩,⟨Z2372,(R (R Z6636 u40 40) u104 104),Z2372,Z2372⟩,⟨(R u127 Z3258 127),(R Z7246 u94 94),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z722 u94 94),Z4620,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1832,Z5547,Z1832,Z1832⟩,⟨(R u49 Z2544 49),Z6813,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3495,Z7429,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3577,(R (R Z7590 u40 40) u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z753 79),Z4694,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1893,Z5755,Z1893,Z1893⟩,⟨(R u113 Z2636 113),(R Z6845 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3762,Z7754,(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1071 u86 86),(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2133 u106 106),Z6008,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6999,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4074 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1366,Z5152,Z1366,Z1366⟩,⟨(R (R Z2292 u76 76) u106 106),Z6416,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3128 63),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z579,Z4324,Z579,Z579⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5379 u22 22) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6727,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3317,Z7279,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7639 u94 94),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4752 u22 22) u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1931,Z5794,Z1931,Z1931⟩,⟨(R u49 Z2719 49),(R Z6875 u116 116),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3828,(R (R Z7801 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R u88 Z1165 88),(R Z4998 u76 76),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2191,Z6088,Z2191,Z2191⟩,⟨(R u113 Z2955 113),Z7037,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4126 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1397,(R Z5177 u106 106),Z1397,Z1397⟩,⟨Z2340,(R Z6496 u94 94),Z2340,Z2340⟩,⟨(R Z3200 u58 58),Z7183,(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z647 79),Z4452,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1763 u106 106),(R (R Z5395 u22 22) u86 86),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2504 u104 104),Z6751,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3394,(R (R Z7336 u40 40) u104 104),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3688,(R Z7685 u116 116),(R u65 Z65 65)⟩,⟨(R Z915 u86 86),(R (R Z4797 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1969,Z5815,Z1969,Z1969⟩,⟨(R Z2779 u22 22),Z6905,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨Z282,Z3876,(R Z7846 u116 116),Z282⟩,⟨Z1267,(R Z5042 u76 76),Z1267,Z1267⟩,⟨Z2241,Z6185,Z2241,Z2241⟩,⟨Z3018,Z7064,Z3018,Z3018⟩⟩,⟨⟨Z471,Z4184,Z471,Z471⟩,⟨Z1465,(R (R Z5328 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2358,Z6572,Z2358,Z2358⟩,⟨(R u63 Z3241 63),(R (R Z7231 u40 40) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z694,Z4568,Z694,Z694⟩,⟨Z1812,(R (R Z5414 u22 22) u86 86),Z1812,Z1812⟩,⟨(R u113 Z2530 113),Z6771,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3454,(R (R Z7379 u40 40) u104 104),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3725,(R (R Z7727 u94 94) u116 116),(R u65 Z126 65)⟩,⟨(R u20 Z974 20),(R Z4912 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2028 u104 104),Z5865,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u63 Z2815 63),(R Z6960 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4000,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1305,(R (R (R Z5081 u22 22) u86 86) u106 106),Z1305,Z1305⟩,⟨Z2257,Z6256,Z2257,Z2257⟩,⟨Z3091,(R Z7124 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4286 u22 22) u86 86) u106 106),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1521 u22 22) u32 32),(R (R Z5349 u22 22) u86 86),(R (R Z1521 u22 22) u32 32),(R (R Z1521 u22 22) u32 32)⟩,⟨Z2378,(R (R (R Z6644 u40 40) u104 104) u116 116),Z2378,Z2378⟩,⟨(R u63 Z3265 63),Z7252,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4636,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1840 u40 40),(R Z5566 u106 106),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨(R u49 Z2551 49),(R Z6818 u94 94),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3512,Z7448,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3595,(R (R Z7613 u40 40) u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z759 15),Z4712,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1900,Z5760,Z1900,Z1900⟩,⟨Z2658,(R Z6853 u116 116),Z2658,Z2658⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3767,(R Z7760 u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨Z1129,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1129,Z1129⟩,⟨Z2138,Z6032,Z2138,Z2138⟩,⟨(R u88 Z2900 88),Z7014,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4086 u76 76),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1375,Z5160,Z1375,Z1375⟩,⟨Z2300,Z6428,Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z7163,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z587,(R Z4344 u106 106),Z587,Z587⟩,⟨Z1723,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1723,Z1723⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6732,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3323,(R Z7287 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3651,Z7648,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4764,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1941,(R Z5799 u106 106),Z1941,Z1941⟩,⟨(R u113 Z2733 113),(R Z6881 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3832,(R (R Z7818 u40 40) u104 104),(R u65 Z239 65)⟩,⟨(R Z1181 u95 95),(R Z5019 u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2214,Z6108,Z2214,Z2214⟩,⟨(R u122 Z2995 122),Z7044,(R u122 Z2995 122),(R u122 Z2995 122)⟩⟩,⟨⟨(R u65 Z441 65),Z4140,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1408 20),Z5186,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2344,(R (R (R Z6508 u40 40) u94 94) u104 104),Z2344,Z2344⟩,⟨Z3211,Z7194,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z658 79),Z4464,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1786,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1786,Z1786⟩,⟨(R u49 Z2511 49),Z6756,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3412,(R Z7344 u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3703,(R Z7693 u94 94),(R u65 Z69 65)⟩,⟨Z943,Z4829,Z943,Z943⟩,⟨(R Z1973 u104 104),(R Z5838 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z2790,Z6909,Z2790,Z2790⟩⟩,⟨⟨Z291,Z3881,Z291,Z291⟩,⟨Z1286,(R Z5050 u76 76),Z1286,Z1286⟩,⟨Z2245,Z6200,Z2245,Z2245⟩,⟨(R u63 Z3037 63),(R (R Z7075 u40 40) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z480,(R (R Z4260 u22 22) u86 86),Z480,Z480⟩,⟨Z1491,(R (R (R Z5333 u22 22) u86 86) u106 106),Z1491,Z1491⟩,⟨Z2362,Z6584,Z2362,Z2362⟩,⟨(R u127 Z3248 127),(R Z7235 u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z708,Z4582,Z708,Z708⟩,⟨Z1817,Z5421,Z1817,Z1817⟩,⟨(R u113 Z2534 113),(R Z6776 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R Z7385 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3735,Z7736,(R u65 Z130 65)⟩,⟨(R u20 Z984 20),(R Z4916 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2087,Z5960,Z2087,Z2087⟩,⟨(R u127 Z2840 127),(R (R Z6975 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4020,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1322,(R (R Z5085 u22 22) u86 86),Z1322,Z1322⟩,⟨Z2261,(R (R Z6268 u40 40) u104 104),Z2261,Z2261⟩,⟨Z3096,Z7131,Z3096,Z3096⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4292 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5354 u22 22) u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2388,Z6656,Z2388,Z2388⟩,⟨(R u63 Z3270 63),(R (R Z7258 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4652 u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1848,(R Z5571 u106 106),Z1848,Z1848⟩,⟨(R u122 (R u113 Z2575 113) 122),Z6825,(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,⟨Z3524,(R (R Z7470 u40 40) u104 104),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3613,Z7619,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),Z4732,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1918,(R Z5772 u106 106),Z1918,Z1918⟩,⟨(R u20 Z2666 20),(R (R Z6864 u40 40) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u1 Z199 1),Z3794,(R (R Z7777 u40 40) u104 104),(R u1 Z199 1)⟩,⟨(R Z1151 u24 24),(R Z4970 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2145,Z6056,Z2145,Z2145⟩,⟨(R u49 Z2929 49),(R (R (R Z7019 u40 40) u104 104) u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4098 u76 76),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1387,(R Z5165 u106 106),Z1387,Z1387⟩,⟨Z2319,Z6460,Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z7173,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z591,Z4360,Z591,Z591⟩,⟨Z1735,(R (R Z5387 u22 22) u86 86),Z1735,Z1735⟩,⟨Z2477,(R (R Z6741 u40 40) u104 104),Z2477,Z2477⟩,⟨Z3327,Z7297,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3665,(R (R Z7669 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z864,(R (R Z4789 u22 22) u86 86),Z864,Z864⟩,⟨Z1955,Z5807,Z1955,Z1955⟩,⟨(R u113 Z2744 113),Z6889,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z262,Z3861,(R (R Z7823 u40 40) u104 104),Z262⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5027 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2223,Z6136,Z2223,Z2223⟩,⟨(R u122 Z3006 122),Z7049,(R u122 Z3006 122),(R u122 Z3006 122)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4162 u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u96 Z1421 96),(R (R Z5318 u22 22) u86 86),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2349,Z6536,Z2349,Z2349⟩,⟨(R u122 Z3220 122),(R Z7216 u94 94),(R u122 Z3220 122),(R u122 Z3220 122)⟩⟩,⟨⟨Z671,Z4492,Z671,Z671⟩,⟨Z1791,(R (R Z5405 u22 22) u86 86),Z1791,Z1791⟩,⟨(R u49 Z2517 49),Z6760,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3432,(R Z7351 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z88,Z3708,(R (R (R Z7712 u40 40) u94 94) u104 104),Z88⟩,⟨Z963,(R Z4869 u106 106),Z963,Z963⟩,⟨Z1977,(R Z5843 u106 106),Z1977,Z1977⟩,⟨Z2800,Z6915,Z2800,Z2800⟩⟩,⟨⟨(R Z297 u86 86),Z3885,(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1290,(R Z5054 u76 76),Z1290,Z1290⟩,⟨Z2249,(R (R Z6208 u40 40) u104 104),Z2249,Z2249⟩,⟨(R u127 Z3051 127),(R Z7104 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z484,(R (R Z4268 u22 22) u86 86),Z484,Z484⟩,⟨(R (R Z1495 u94 94) u95 95),(R (R Z5337 u22 22) u86 86),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2366,(R (R Z6604 u40 40) u104 104),Z2366,Z2366⟩,⟨(R u127 Z3253 127),(R (R (R Z7241 u40 40) u94 94) u104 104),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4600,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1822,Z5542,Z1822,Z1822⟩,⟨(R u113 Z2538 113),Z6788,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,(R Z7392 u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3741,Z7743,(R u20 Z149 20)⟩,⟨(R (R u20 Z992 20) u24 24),(R (R (R Z4937 u22 22) u76 76) u86 86),(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2105,Z5980,Z2105,Z2105⟩,⟨(R u127 Z2849 127),(R (R (R Z6985 u40 40) u94 94) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4036,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u122 Z1329 122),Z5105,(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨Z2266,(R Z6283 u116 116),Z2266,Z2266⟩,⟨Z3107,Z7135,Z3107,Z3107⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4300 u22 22) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R (R Z5360 u22 22) u86 86),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R Z2395 u106 106),Z6715,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u127 Z3293 127),(R Z7269 u116 116),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4660 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1866 u104 104),Z5608,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u49 Z2596 49),(R Z6835 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3540,(R (R Z7571 u40 40) u104 104),Z3540,Z3540⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,(R Z7584 u94 94),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),Z4680,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1871,Z5623,Z1871,Z1871⟩,⟨(R u113 Z2633 113),Z6842,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u20 Z161 20),Z3759,(R (R Z7750 u40 40) u104 104),(R u20 Z161 20)⟩,⟨(R Z1046 u22 22),(R (R (R Z4943 u22 22) u76 76) u86 86),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2125,(R (R Z6003 u40 40) u104 104),Z2125,Z2125⟩,⟨Z2860,Z6996,Z2860,Z2860⟩⟩,⟨⟨Z353,(R (R (R Z4059 u22 22) u76 76) u86 86),Z353,Z353⟩,⟨Z1355,(R Z5120 u106 106),Z1355,Z1355⟩,⟨(R Z2289 u106 106),(R Z6405 u94 94),(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R Z3122 u116 116),(R (R Z7152 u40 40) u104 104),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨Z569,(R (R Z4310 u22 22) u86 86),Z569,Z569⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5376 u22 22) u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6723,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3298 127),(R (R (R Z7275 u40 40) u104 104) u116 116),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3637,(R Z7630 u116 116),(R u65 Z29 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4743 u76 76),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1924,(R Z5789 u106 106),Z1924,Z1924⟩,⟨(R u49 Z2706 49),Z6870,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3823,(R (R Z7798 u40 40) u104 104),(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),(R Z4982 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2159 u58 58),(R (R Z6076 u40 40) u104 104),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u122 (R u113 Z2947 113) 122),(R Z7031 u116 116),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4112 u76 76),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1393 u95 95),(R Z5174 u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2330,Z6476,Z2330,Z2330⟩,⟨Z3177,Z7180,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z634 15),Z4440,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1760 u106 106),(R (R Z5392 u22 22) u86 86),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2501 u104 104),Z6746,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3378,(R (R Z7325 u40 40) u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3683,(R Z7679 u116 116),(R u65 Z62 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R (R Z4794 u22 22) u86 86),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1960,Z5812,Z1960,Z1960⟩,⟨(R Z2776 u22 22),(R Z6898 u116 116),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z273 u22 22),Z3868,(R (R (R Z7830 u40 40) u104 104) u116 116),(R Z273 u22 22)⟩,⟨Z1260,(R (R Z5038 u76 76) u106 106),Z1260,Z1260⟩,⟨Z2237,Z6156,Z2237,Z2237⟩,⟨(R u122 (R Z3015 u106 106) 122),Z7058,(R u122 (R Z3015 u106 106) 122),(R u122 (R Z3015 u106 106) 122)⟩⟩,⟨⟨Z465,Z4174,Z465,Z465⟩,⟨Z1447,(R (R Z5324 u22 22) u86 86),Z1447,Z1447⟩,⟨Z2354,Z6552,Z2354,Z2354⟩,⟨(R u63 Z3235 63),(R Z7224 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z690,Z4556,Z690,Z690⟩,⟨Z1800,(R (R Z5411 u22 22) u86 86),Z1800,Z1800⟩,⟨(R u113 Z2527 113),(R Z6768 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3439,(R Z7367 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3719,(R Z7718 u94 94),(R u65 Z116 65)⟩,⟨Z969,(R Z4884 u106 106),Z969,Z969⟩,⟨(R Z2024 u104 104),(R Z5850 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2805 u86 86),(R Z6929 u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z3986 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1299,(R (R Z5078 u22 22) u86 86),Z1299,Z1299⟩,⟨Z2254,(R Z6223 u116 116),Z2254,Z2254⟩,⟨(R u127 Z3063 127),(R Z7118 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4282 u22 22) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1507,(R (R (R Z5345 u22 22) u86 86) u106 106),Z1507,Z1507⟩,⟨Z2373,(R (R Z6639 u40 40) u104 104),Z2373,Z2373⟩,⟨(R u127 Z3260 127),Z7249,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4624 u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1833,Z5548,Z1833,Z1833⟩,⟨(R u49 Z2545 49),Z6814,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3496,(R Z7431 u116 116),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3578,Z7592,(R u1 Z12 1)⟩,⟨(R u79 Z755 79),Z4696,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1894,Z5756,Z1894,Z1894⟩,⟨(R Z2645 u116 116),Z6846,(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z189 u76 76),Z3763,Z7755,(R Z189 u76 76)⟩,⟨(R Z1072 u86 86),(R (R (R Z4947 u22 22) u76 76) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2134 u106 106),Z6012,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z7009 u40 40) u104 104),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4076 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1369,Z5153,Z1369,Z1369⟩,⟨(R Z2293 u76 76),Z6420,(R Z2293 u76 76),(R Z2293 u76 76)⟩,⟨(R u63 Z3136 63),(R (R Z7156 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z580,Z4332,Z580,Z580⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5380 u22 22) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6728 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3318,(R Z7280 u116 116),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3645,(R (R Z7640 u94 94) u116 116),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4754,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1932,Z5795,Z1932,Z1932⟩,⟨(R u113 Z2727 113),Z6876,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3829,Z7808,(R u65 Z233 65)⟩,⟨Z1167,(R (R Z5014 u76 76) u106 106),Z1167,Z1167⟩,⟨Z2210,(R Z6092 u116 116),Z2210,Z2210⟩,⟨(R u113 Z2956 113),Z7038,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4128 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1402 20),Z5178,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2341,(R Z6500 u94 94),Z2341,Z2341⟩,⟨Z3201,Z7184,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z648 79),Z4456,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1765,(R (R (R Z5397 u22 22) u86 86) u106 106),Z1765,Z1765⟩,⟨(R Z2505 u104 104),Z6752,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3395,Z7338,Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3697,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u65 Z66 65)⟩,⟨Z917,(R (R Z4798 u22 22) u86 86),Z917,Z917⟩,⟨Z1970,Z5816,Z1970,Z1970⟩,⟨Z2781,(R Z6906 u94 94),Z2781,Z2781⟩⟩,⟨⟨Z284,Z3878,(R Z7849 u116 116),Z284⟩,⟨Z1282,(R Z5043 u76 76),Z1282,Z1282⟩,⟨Z2242,Z6188,Z2242,Z2242⟩,⟨(R u63 Z3023 63),(R Z7065 u116 116),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z472,Z4188,Z472,Z472⟩,⟨Z1470,(R (R Z5330 u22 22) u86 86),Z1470,Z1470⟩,⟨Z2359,(R (R Z6575 u40 40) u104 104),Z2359,Z2359⟩,⟨(R u63 Z3244 63),Z7232,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z702,Z4574,Z702,Z702⟩,⟨Z1813,(R (R Z5415 u22 22) u86 86),Z1813,Z1813⟩,⟨(R u113 Z2531 113),(R (R Z6772 u40 40) u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,(R (R (R Z7380 u40 40) u104 104) u116 116),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3726,(R (R Z7730 u94 94) u116 116),(R u65 Z127 65)⟩,⟨(R u20 Z978 20),(R Z4913 u76 76),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2029,Z5869,Z2029,Z2029⟩,⟨(R u63 Z2826 63),(R (R Z6964 u40 40) u104 104),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z318 15),Z4004,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1316,(R (R Z5082 u22 22) u86 86),Z1316,Z1316⟩,⟨Z2258,Z6260,Z2258,Z2258⟩,⟨(R Z3092 u58 58),(R (R Z7125 u94 94) u116 116),(R Z3092 u58 58),(R Z3092 u58 58)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4287 u22 22) u86 86) u106 106),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R Z1523 u32 32),(R (R Z5350 u22 22) u86 86),(R Z1523 u32 32),(R Z1523 u32 32)⟩,⟨Z2382,(R (R Z6647 u40 40) u104 104),Z2382,Z2382⟩,⟨(R u63 Z3266 63),Z7253,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4640,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1843 u40 40),(R Z5567 u106 106),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z6822 u40 40) u104 104),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,⟨Z3515,(R Z7450 u116 116),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3601,(R (R Z7614 u40 40) u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z760 15),Z4714,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,(R Z5768 u106 106),Z1901,Z1901⟩,⟨(R u20 Z2660 20),(R (R Z6856 u40 40) u104 104),(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3773,(R Z7763 u116 116),(R (R Z193 u76 76) u84 84)⟩,⟨Z1141,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1141,Z1141⟩,⟨Z2140,Z6036,Z2140,Z2140⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7016 u40 40) u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4088 u76 76),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1376,Z5161,Z1376,Z1376⟩,⟨Z2316,Z6432,Z2316,Z2316⟩,⟨(R u127 Z3152 127),(R Z7164 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z588,Z4348,Z588,Z588⟩,⟨Z1729,(R (R Z5384 u22 22) u86 86),Z1729,Z1729⟩,⟨Z2454,Z6736,Z2454,Z2454⟩,⟨Z3324,Z7288,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3654,(R Z7649 u116 116),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4785 u22 22) u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1942,(R Z5800 u106 106),Z1942,Z1942⟩,⟨(R u113 Z2738 113),Z6884,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z244,Z3854,(R (R Z7819 u40 40) u104 104),Z244⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z5021 u76 76),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2217,Z6124,Z2217,Z2217⟩,⟨(R u122 Z2998 122),(R (R Z7046 u40 40) u104 104),(R u122 Z2998 122),(R u122 Z2998 122)⟩⟩,⟨⟨(R u65 Z446 65),Z4152,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u20 Z1409 20),Z5189,(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2345,(R Z6512 u94 94),Z2345,Z2345⟩,⟨(R u122 Z3214 122),(R (R Z7195 u40 40) u104 104),(R u122 Z3214 122),(R u122 Z3214 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4468,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1787,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1787,Z1787⟩,⟨(R u49 Z2514 49),(R (R Z6757 u40 40) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3417,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3704,(R (R Z7694 u94 94) u116 116),(R u65 Z70 65)⟩,⟨Z960,Z4840,Z960,Z960⟩,⟨(R Z1974 u104 104),(R Z5839 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2791,(R (R Z6910 u40 40) u104 104),Z2791,Z2791⟩⟩,⟨⟨(R Z294 u86 86),Z3882,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1287,(R Z5051 u76 76),Z1287,Z1287⟩,⟨Z2246,Z6204,Z2246,Z2246⟩,⟨(R u127 Z3045 127),(R Z7079 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z481,(R (R Z4262 u22 22) u86 86),Z481,Z481⟩,⟨Z1492,(R (R Z5334 u22 22) u86 86),Z1492,Z1492⟩,⟨Z2363,Z6588,Z2363,Z2363⟩,⟨(R u127 Z3249 127),Z7236,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z710,Z4584,Z710,Z710⟩,⟨Z1818,Z5480,Z1818,Z1818⟩,⟨(R u113 Z2535 113),Z6777,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,Z7388,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z139,Z3737,(R Z7738 u116 116),Z139⟩,⟨(R u20 Z985 20),(R Z4917 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2089,Z5964,Z2089,Z2089⟩,⟨(R u127 Z2841 127),Z6977,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4024 u106 106),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u122 Z1323 122),(R (R Z5086 u22 22) u86 86),(R u122 Z1323 122),(R u122 Z1323 122)⟩,⟨Z2262,Z6272,Z2262,Z2262⟩,⟨(R Z3097 u58 58),Z7132,(R Z3097 u58 58),(R Z3097 u58 58)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4294 u22 22) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5355 u22 22) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2389,(R Z6663 u116 116),Z2389,Z2389⟩,⟨(R u63 Z3272 63),Z7261,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z736 15),(R Z4654 u106 106),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1853,Z5573,Z1853,Z1853⟩,⟨(R u122 (R u113 Z2576 113) 122),(R Z6826 u116 116),(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,⟨Z3525,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3620,(R Z7620 u116 116),(R u65 Z25 65)⟩,⟨(R u15 Z767 15),(R Z4733 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1919,Z5775,Z1919,Z1919⟩,⟨(R u20 Z2667 20),(R (R Z6865 u40 40) u104 104),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R (R (R Z7779 u40 40) u104 104) u116 116),(R u1 Z200 1)⟩,⟨(R Z1153 u24 24),(R (R Z4972 u76 76) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2147,(R Z6060 u94 94),Z2147,Z2147⟩,⟨(R u49 Z2932 49),(R (R Z7020 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4100 u76 76),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1388 u95 95),Z5167,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2326,Z6464,Z2326,Z2326⟩,⟨(R u127 Z3163 127),Z7175,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,Z4422,Z618,Z618⟩,⟨Z1736,(R (R Z5388 u22 22) u86 86),Z1736,Z1736⟩,⟨(R Z2478 u40 40),Z6742,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3335,(R (R Z7300 u40 40) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3668,(R (R (R Z7670 u40 40) u104 104) u116 116),(R u1 Z42 1)⟩,⟨(R u20 Z878 20),(R (R Z4790 u22 22) u86 86),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨Z1956,Z5808,Z1956,Z1956⟩,⟨(R u113 Z2745 113),Z6891,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z268 u22 22),Z3862,(R (R (R Z7824 u40 40) u104 104) u116 116),(R Z268 u22 22)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5031 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2224,(R (R Z6143 u40 40) u104 104),Z2224,Z2224⟩,⟨(R u122 Z3009 122),(R Z7050 u116 116),(R u122 Z3009 122),(R u122 Z3009 122)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4164 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1424,(R (R Z5319 u22 22) u86 86),Z1424,Z1424⟩,⟨Z2350,Z6540,Z2350,Z2350⟩,⟨(R Z3227 u94 94),(R (R Z7220 u40 40) u104 104),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z676,Z4496,Z676,Z676⟩,⟨Z1796,(R (R Z5406 u22 22) u86 86),Z1796,Z1796⟩,⟨(R u49 Z2518 49),(R Z6761 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3433,(R (R Z7355 u40 40) u104 104),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3710,(R (R (R Z7713 u40 40) u94 94) u104 104),(R u1 Z91 1)⟩,⟨(R Z964 u84 84),Z4872,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2001 u40 40),(R Z5844 u106 106),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2801 u86 86),(R Z6921 u94 94),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z298 u86 86),Z3886,(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1291,(R (R Z5073 u22 22) u86 86),Z1291,Z1291⟩,⟨Z2250,Z6211,Z2250,Z2250⟩,⟨(R u127 Z3056 127),Z7105,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z485,(R (R Z4274 u22 22) u86 86),Z485,Z485⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5338 u22 22) u86 86),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2367,(R (R Z6631 u40 40) u104 104),Z2367,Z2367⟩,⟨(R u127 Z3254 127),(R Z7243 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z719,Z4604,Z719,Z719⟩,⟨Z1826,Z5543,Z1826,Z1826⟩,⟨(R u113 Z2539 113),(R Z6790 u116 116),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3489,(R Z7395 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3745,Z7744,(R u20 Z153 20)⟩,⟨(R (R u20 Z995 20) u24 24),(R (R (R Z4938 u22 22) u76 76) u86 86),(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2107,Z5984,Z2107,Z2107⟩,⟨(R u127 Z2850 127),(R Z6987 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4040,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u122 Z1330 122),(R Z5108 u106 106),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨Z2273,Z6288,Z2273,Z2273⟩,⟨(R u122 Z3109 122),(R (R Z7138 u40 40) u104 104),(R u122 Z3109 122),(R u122 Z3109 122)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4302 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5361 u22 22) u86 86),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R Z2396 u106 106),Z6718,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7270,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4664 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5617,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u49 Z2597 49),(R (R Z6836 u94 94) u116 116),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3542,Z7572,Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3572,(R (R Z7585 u94 94) u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),Z4684,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1873,Z5663,Z1873,Z1873⟩,⟨(R u113 Z2634 113),Z6843,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z174,Z3760,(R (R (R Z7751 u40 40) u104 104) u116 116),Z174⟩,⟨(R Z1048 u22 22),(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z2130 u106 106),(R (R Z6004 u40 40) u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z2880 u40 40),Z6997,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z354,(R (R (R Z4060 u22 22) u76 76) u86 86),Z354,Z354⟩,⟨Z1356,Z5149,Z1356,Z1356⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6408 u94 94),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3124,(R (R Z7153 u40 40) u104 104),Z3124,Z3124⟩⟩,⟨⟨Z577,(R (R Z4312 u22 22) u86 86),Z577,Z577⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5377 u22 22) u86 86),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6724 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7276 u40 40) u104 104),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u65 Z30 65)⟩,⟨(R u79 Z793 79),(R (R Z4744 u76 76) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1929,Z5792,Z1929,Z1929⟩,⟨(R u49 Z2707 49),(R Z6871 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3826,(R (R Z7799 u40 40) u104 104),(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),(R Z4989 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2162 u58 58),Z6080,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u113 Z2952 113),Z7032,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4114 u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1394,(R Z5175 u106 106),Z1394,Z1394⟩,⟨Z2338,Z6480,Z2338,Z2338⟩,⟨Z3197,(R (R Z7181 u40 40) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z645 79),(R Z4444 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1761,(R (R Z5393 u22 22) u86 86),Z1761,Z1761⟩,⟨(R Z2502 u104 104),Z6748,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3380,(R Z7329 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3684,Z7680,(R u65 Z63 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R Z4795 u22 22) u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1967,Z5813,Z1967,Z1967⟩,⟨(R Z2777 u22 22),Z6899,(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨Z275,Z3874,Z7833,Z275⟩,⟨Z1262,(R (R Z5039 u76 76) u106 106),Z1262,Z1262⟩,⟨Z2238,Z6172,Z2238,Z2238⟩,⟨(R u122 (R Z3016 u106 106) 122),(R (R Z7061 u40 40) u104 104),(R u122 (R Z3016 u106 106) 122),(R u122 (R Z3016 u106 106) 122)⟩⟩,⟨⟨Z466,Z4176,Z466,Z466⟩,⟨Z1452,(R (R Z5325 u22 22) u86 86),Z1452,Z1452⟩,⟨Z2355,Z6556,Z2355,Z2355⟩,⟨(R u63 Z3237 63),(R Z7227 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z691,Z4560,Z691,Z691⟩,⟨Z1808,(R (R Z5412 u22 22) u86 86),Z1808,Z1808⟩,⟨(R u113 Z2528 113),Z6769,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3451,(R (R Z7377 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R Z7723 u94 94),(R u65 Z117 65)⟩,⟨(R u20 Z972 20),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2025 u104 104),Z5853,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2806,Z6930,Z2806,Z2806⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z3988 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1300,(R (R Z5079 u22 22) u86 86),Z1300,Z1300⟩,⟨Z2255,Z6244,Z2255,Z2255⟩,⟨Z3068,(R (R (R Z7121 u40 40) u94 94) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4284 u22 22) u86 86),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1510,(R (R Z5346 u22 22) u86 86),Z1510,Z1510⟩,⟨Z2376,(R (R Z6640 u40 40) u104 104),Z2376,Z2376⟩,⟨(R u127 (R Z3263 u95 95) 127),(R (R Z7250 u40 40) u104 104),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4628,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1834,(R Z5552 u106 106),Z1834,Z1834⟩,⟨(R u49 Z2547 49),(R Z6815 u116 116),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3498,(R (R Z7441 u94 94) u116 116),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3579,(R Z7594 u116 116),(R u1 Z18 1)⟩,⟨(R (R u79 Z757 79) u95 95),Z4700,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1896,Z5758,Z1896,Z1896⟩,⟨Z2652,(R (R Z6849 u40 40) u104 104),Z2652,Z2652⟩⟩,⟨⟨(R Z190 u84 84),Z3764,(R Z7756 u116 116),(R Z190 u84 84)⟩,⟨(R Z1074 u86 86),(R (R (R Z4948 u22 22) u76 76) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2135,Z6016,Z2135,Z2135⟩,⟨(R (R Z2885 u24 24) u40 40),Z7011,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4082 u76 76),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1370,Z5157,Z1370,Z1370⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z6423 u40 40) u104 104),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u63 Z3137 63),Z7158,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z581,Z4336,Z581,Z581⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5381 u22 22) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6729,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3320,Z7283,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z35,Z3647,(R (R Z7645 u40 40) u104 104),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4759,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1933,(R Z5797 u106 106),Z1933,Z1933⟩,⟨(R u113 Z2731 113),(R Z6878 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3830,Z7813,(R u65 Z237 65)⟩,⟨Z1168,(R Z5015 u76 76),Z1168,Z1168⟩,⟨Z2211,Z6096,Z2211,Z2211⟩,⟨(R u113 Z2958 113),(R Z7042 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4132,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u20 Z1403 20),Z5179,(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2342,(R Z6504 u94 94),Z2342,Z2342⟩,⟨(R u122 Z3208 122),Z7186,(R u122 Z3208 122),(R u122 Z3208 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4460,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1770,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1770,Z1770⟩,⟨(R u49 Z2509 49),(R Z6753 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3397,Z7339,Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3699,(R Z7691 u94 94),(R u65 Z67 65)⟩,⟨(R u20 Z922 20),Z4816,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R Z1971 u104 104),(R Z5818 u106 106),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2782,Z6907,Z2782,Z2782⟩⟩,⟨⟨Z286,Z3879,Z286,Z286⟩,⟨Z1283,(R Z5045 u76 76),Z1283,Z1283⟩,⟨Z2243,(R Z6192 u94 94),Z2243,Z2243⟩,⟨(R u63 Z3024 63),Z7066,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z475,(R (R Z4254 u22 22) u86 86),Z475,Z475⟩,⟨Z1471,(R (R Z5331 u22 22) u86 86),Z1471,Z1471⟩,⟨Z2360,(R (R Z6576 u40 40) u104 104),Z2360,Z2360⟩,⟨(R u63 Z3245 63),Z7233,(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨Z704,Z4576,Z704,Z704⟩,⟨Z1814,(R (R Z5416 u22 22) u86 86),Z1814,Z1814⟩,⟨(R u113 Z2532 113),Z6774,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R (R Z7381 u40 40) u104 104),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3729,Z7733,(R u65 Z128 65)⟩,⟨(R u20 Z979 20),(R (R Z4914 u76 76) u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2083,Z5918,Z2083,Z2083⟩,⟨(R u127 Z2834 127),(R Z6968 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4012,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1317,(R (R Z5083 u22 22) u86 86),Z1317,Z1317⟩,⟨Z2259,Z6264,Z2259,Z2259⟩,⟨(R Z3094 u58 58),Z7129,(R Z3094 u58 58),(R Z3094 u58 58)⟩⟩,⟨⟨Z512,(R (R (R Z4288 u22 22) u86 86) u106 106),Z512,Z512⟩,⟨(R Z1525 u22 22),(R (R Z5351 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2383,(R (R Z6648 u40 40) u104 104),Z2383,Z2383⟩,⟨(R u63 Z3267 63),(R Z7254 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4644,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1844 u40 40),(R Z5568 u106 106),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨(R u113 Z2573 113),Z6823,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3517,(R (R Z7468 u40 40) u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3602,(R (R (R Z7615 u40 40) u104 104) u116 116),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),Z4716,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1906,(R Z5769 u106 106),Z1906,Z1906⟩,⟨Z2664,Z6861,Z2664,Z2664⟩⟩,⟨⟨Z194,Z3774,Z7764,Z194⟩,⟨Z1142,(R Z4966 u76 76),Z1142,Z1142⟩,⟨Z2141,Z6040,Z2141,Z2141⟩,⟨Z2912,(R (R Z7017 u40 40) u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u88 Z382 88),(R Z4092 u76 76),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1377,Z5163,Z1377,Z1377⟩,⟨Z2317,(R Z6452 u94 94),Z2317,Z2317⟩,⟨(R u127 Z3153 127),(R Z7167 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z589,Z4352,Z589,Z589⟩,⟨Z1730,(R (R Z5385 u22 22) u86 86),Z1730,Z1730⟩,⟨(R Z2475 u40 40),(R Z6737 u94 94),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨Z3325,(R Z7290 u116 116),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3661,(R (R Z7653 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4786 u22 22) u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1943,(R Z5801 u106 106),Z1943,Z1943⟩,⟨(R u113 Z2739 113),Z6885,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z247,Z3858,(R (R (R Z7820 u40 40) u104 104) u116 116),Z247⟩,⟨(R u96 (R u88 Z1217 88) 96),(R (R Z5022 u76 76) u106 106),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨Z2218,(R Z6128 u94 94),Z2218,Z2218⟩,⟨(R u122 Z3002 122),Z7047,(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R u65 Z447 65),Z4156,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1410,(R (R Z5313 u22 22) u86 86),Z1410,Z1410⟩,⟨Z2347,(R Z6516 u94 94),Z2347,Z2347⟩,⟨(R u122 Z3215 122),Z7197,(R u122 Z3215 122),(R u122 Z3215 122)⟩⟩,⟨⟨(R u79 Z660 79),Z4480,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1788,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1788,Z1788⟩,⟨(R u49 Z2515 49),Z6758,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3418,(R Z7348 u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3706,(R (R Z7702 u94 94) u116 116),(R u65 Z71 65)⟩,⟨Z961,Z4859,Z961,Z961⟩,⟨Z1975,(R Z5840 u106 106),Z1975,Z1975⟩,⟨Z2793,Z6912,Z2793,Z2793⟩⟩,⟨⟨Z295,Z3883,Z295,Z295⟩,⟨Z1288,(R Z5052 u76 76),Z1288,Z1288⟩,⟨Z2247,(R (R Z6205 u40 40) u104 104),Z2247,Z2247⟩,⟨(R u127 Z3049 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z482,(R (R Z4264 u22 22) u86 86),Z482,Z482⟩,⟨Z1493,(R (R Z5335 u22 22) u86 86),Z1493,Z1493⟩,⟨Z2364,Z6596,Z2364,Z2364⟩,⟨(R u127 Z3250 127),(R Z7238 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z712,Z4592,Z712,Z712⟩,⟨Z1820,Z5511,Z1820,Z1820⟩,⟨(R u113 Z2536 113),Z6783,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z7389 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z141,Z3738,(R (R Z7741 u40 40) u104 104),Z141⟩,⟨(R u20 Z986 20),(R Z4918 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2096,Z5967,Z2096,Z2096⟩,⟨(R u127 Z2846 127),Z6978,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4028,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u122 Z1324 122),(R (R Z5087 u22 22) u86 86),(R u122 Z1324 122),(R u122 Z1324 122)⟩,⟨Z2263,Z6276,Z2263,Z2263⟩,⟨(R u122 Z3100 122),Z7133,(R u122 Z3100 122),(R u122 Z3100 122)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4296 u22 22) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2390,Z6713,Z2390,Z2390⟩,⟨(R u127 Z3291 127),(R (R Z7265 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4656 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1859,Z5574,Z1859,Z1859⟩,⟨(R u113 Z2577 113),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3536,(R (R Z7472 u40 40) u104 104),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3632,Z7623,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1920,Z5777,Z1920,Z1920⟩,⟨Z2668,(R (R (R Z6866 u40 40) u104 104) u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z201 1),Z3813,(R Z7788 u116 116),(R u1 Z201 1)⟩,⟨(R Z1154 u24 24),(R Z4973 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2149,Z6064,Z2149,Z2149⟩,⟨(R u122 (R u113 Z2940 113) 122),(R Z7024 u116 116),(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u88 Z396 88),(R Z4104 u76 76),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1389 u95 95),Z5168,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2327,(R (R Z6467 u40 40) u104 104),Z2327,Z2327⟩,⟨(R u127 Z3164 127),(R Z7177 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4424,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1737,(R (R Z5389 u22 22) u86 86),Z1737,Z1737⟩,⟨(R Z2479 u40 40),Z6743,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3341,(R Z7304 u116 116),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R (R Z7671 u40 40) u104 104),(R u1 Z43 1)⟩,⟨(R u20 Z879 20),(R (R Z4791 u22 22) u86 86),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1957,Z5809,Z1957,Z1957⟩,⟨Z2753,Z6893,Z2753,Z2753⟩⟩,⟨⟨(R Z270 u22 22),Z3863,(R (R Z7825 u40 40) u104 104),(R Z270 u22 22)⟩,⟨Z1235,(R Z5032 u76 76),Z1235,Z1235⟩,⟨Z2225,(R (R Z6144 u40 40) u104 104),Z2225,Z2225⟩,⟨(R u122 (R Z3012 u106 106) 122),Z7051,(R u122 (R Z3012 u106 106) 122),(R u122 (R Z3012 u106 106) 122)⟩⟩,⟨⟨Z455,Z4168,Z455,Z455⟩,⟨(R u96 Z1427 96),(R (R (R Z5320 u22 22) u86 86) u106 106),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2351,(R (R Z6543 u40 40) u104 104),Z2351,Z2351⟩,⟨(R u63 Z3232 63),Z7221,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z679,Z4500,Z679,Z679⟩,⟨Z1797,(R (R Z5408 u22 22) u86 86),Z1797,Z1797⟩,⟨(R u49 Z2524 49),Z6762,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3434,Z7358,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3715,(R (R (R Z7714 u40 40) u94 94) u104 104),(R u1 Z92 1)⟩,⟨(R Z965 u84 84),Z4873,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5846 u106 106),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2802 u86 86),Z6922,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R Z299 u86 86),Z3950,(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1293,(R (R Z5074 u22 22) u86 86),Z1293,Z1293⟩,⟨Z2251,Z6212,Z2251,Z2251⟩,⟨(R u127 Z3057 127),(R Z7107 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z491,(R (R Z4276 u22 22) u86 86),Z491,Z491⟩,⟨(R (R Z1497 u94 94) u95 95),(R (R Z5340 u22 22) u86 86),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2368,(R (R Z6632 u40 40) u104 104),Z2368,Z2368⟩,⟨(R u127 Z3255 127),(R Z7244 u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4608,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1827,(R Z5544 u106 106),Z1827,Z1827⟩,⟨(R u113 Z2540 113),(R (R Z6811 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3491,(R Z7420 u116 116),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3746,Z7746,(R u20 Z158 20)⟩,⟨Z1023,(R (R (R Z4939 u22 22) u76 76) u86 86),Z1023,Z1023⟩,⟨Z2108,(R Z5988 u94 94),Z2108,Z2108⟩,⟨(R u127 Z2852 127),(R (R Z6989 u94 94) u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4052 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u122 Z1334 122),Z5110,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2274,(R (R Z6323 u40 40) u104 104),Z2274,Z2274⟩,⟨(R u122 Z3110 122),(R (R Z7145 u40 40) u104 104),(R u122 Z3110 122),(R u122 Z3110 122)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4304 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,(R (R Z5373 u22 22) u86 86),Z1659,Z1659⟩,⟨(R Z2397 u106 106),Z6719,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3295 127),(R (R Z7272 u40 40) u104 104),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4668 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1868 u116 116),Z5619,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u49 Z2598 49),Z6839,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3553,Z7574,Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3575,(R Z7586 u94 94),(R u1 Z8 1)⟩,⟨(R u79 Z751 79),Z4688,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,Z5694,Z1892,Z1892⟩,⟨(R u113 Z2635 113),Z6844,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z180,Z3761,(R (R Z7752 u40 40) u104 104),Z180⟩,⟨(R Z1070 u86 86),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2131 u106 106),Z6007,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6998 u116 116),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z364,(R Z4072 u76 76),Z364,Z364⟩,⟨Z1364,(R Z5150 u106 106),Z1364,Z1364⟩,⟨(R (R Z2291 u76 76) u106 106),Z6412,(R (R Z2291 u76 76) u106 106),(R (R Z2291 u76 76) u106 106)⟩,⟨(R u63 Z3127 63),(R (R Z7154 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z578,Z4320,Z578,Z578⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5378 u22 22) u86 86),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6726,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 (R u96 Z3300 96) 127),Z7278,(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7638 u94 94),(R u65 Z31 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4747 u76 76),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1930,Z5793,Z1930,Z1930⟩,⟨(R u49 Z2717 49),Z6874,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3827,(R (R (R Z7800 u40 40) u104 104) u116 116),(R u65 Z227 65)⟩,⟨(R u88 Z1162 88),(R Z4996 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,Z6084,Z2189,Z2189⟩,⟨(R u113 Z2953 113),(R Z7034 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4116 u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u20 Z1396 20),(R Z5176 u106 106),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2339,(R Z6483 u116 116),Z2339,Z2339⟩,⟨(R Z3198 u58 58),Z7182,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4448,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1762 u106 106),(R (R Z5394 u22 22) u86 86),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2503,Z6749,Z2503,Z2503⟩,⟨Z3392,Z7333,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3686,(R Z7682 u116 116),(R u65 Z64 65)⟩,⟨(R Z914 u84 84),(R (R Z4796 u22 22) u86 86),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1968,Z5814,Z1968,Z1968⟩,⟨(R Z2778 u22 22),Z6901,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z277,Z3875,(R Z7837 u116 116),Z277⟩,⟨Z1264,(R (R Z5040 u76 76) u106 106),Z1264,Z1264⟩,⟨Z2240,Z6184,Z2240,Z2240⟩,⟨(R u122 (R Z3017 u106 106) 122),Z7063,(R u122 (R Z3017 u106 106) 122),(R u122 (R Z3017 u106 106) 122)⟩⟩,⟨⟨Z470,Z4180,Z470,Z470⟩,⟨Z1456,(R (R Z5327 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2357,Z6564,Z2357,Z2357⟩,⟨(R u63 Z3238 63),Z7228,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z693,(R Z4564 u106 106),Z693,Z693⟩,⟨Z1809,(R (R Z5413 u22 22) u86 86),Z1809,Z1809⟩,⟨(R u113 Z2529 113),Z6770,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3452,(R (R Z7378 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R (R Z7724 u94 94) u116 116),(R u65 Z118 65)⟩,⟨(R u20 Z973 20),(R Z4907 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2027 u104 104),Z5858,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u63 Z2814 63),(R (R Z6939 u40 40) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3992,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1302,(R (R Z5080 u22 22) u86 86),Z1302,Z1302⟩,⟨Z2256,Z6248,Z2256,Z2256⟩,⟨Z3071,(R Z7123 u94 94),Z3071,Z3071⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R Z4285 u22 22) u86 86) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1519,(R (R Z5348 u22 22) u86 86),Z1519,Z1519⟩,⟨Z2377,(R (R (R Z6643 u40 40) u104 104) u116 116),Z2377,Z2377⟩,⟨Z3264,Z7251,Z3264,Z3264⟩⟩,⟨⟨(R u15 Z728 15),Z4632,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1838,(R Z5559 u106 106),Z1838,Z1838⟩,⟨(R u49 Z2548 49),Z6816,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3510,(R (R Z7446 u40 40) u104 104),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,(R (R Z7605 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z758,Z4708,Z758,Z758⟩,⟨Z1899,Z5759,Z1899,Z1899⟩,⟨(R u20 Z2654 20),Z6851,(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3765,Z7759,(R (R Z191 u76 76) u84 84)⟩,⟨Z1075,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1075,Z1075⟩,⟨Z2137,(R Z6019 u116 116),Z2137,Z2137⟩,⟨(R u88 Z2889 88),Z7012,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4084 u76 76),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1371,(R Z5158 u106 106),Z1371,Z1371⟩,⟨Z2295,(R (R Z6424 u40 40) u104 104),Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z7159,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z586,Z4340,Z586,Z586⟩,⟨Z1712,(R (R Z5382 u22 22) u86 86),Z1712,Z1712⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6731,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3321,(R Z7284 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3649,Z7647,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4761 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1934,(R Z5798 u106 106),Z1934,Z1934⟩,⟨(R u113 Z2732 113),Z6879,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3831,(R Z7815 u116 116),(R u65 Z238 65)⟩,⟨Z1171,(R Z5017 u76 76),Z1171,Z1171⟩,⟨Z2212,Z6104,Z2212,Z2212⟩,⟨(R u122 Z2992 122),Z7043,(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u65 Z440 65),Z4136,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5183,Z1404,Z1404⟩,⟨Z2343,(R (R (R Z6507 u40 40) u94 94) u104 104),Z2343,Z2343⟩,⟨(R u122 Z3209 122),(R Z7191 u94 94),(R u122 Z3209 122),(R u122 Z3209 122)⟩⟩,⟨⟨(R u79 Z657 79),Z4462,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1783,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1783,Z1783⟩,⟨(R u49 Z2510 49),Z6754,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3399,(R Z7343 u94 94),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3701,(R Z7692 u94 94),(R u65 Z68 65)⟩,⟨(R u20 Z925 20),(R Z4819 u106 106),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R Z1972 u104 104),Z5828,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2787,Z6908,Z2787,Z2787⟩⟩,⟨⟨Z288,Z3880,Z288,Z288⟩,⟨Z1285,(R Z5047 u76 76),Z1285,Z1285⟩,⟨Z2244,Z6196,Z2244,Z2244⟩,⟨(R u63 Z3025 63),Z7069,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z478,(R (R Z4258 u22 22) u86 86),Z478,Z478⟩,⟨Z1490,(R (R Z5332 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2361,Z6580,Z2361,Z2361⟩,⟨(R u63 Z3247 63),Z7234,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z706,Z4580,Z706,Z706⟩,⟨Z1815,(R (R Z5417 u22 22) u86 86),Z1815,Z1815⟩,⟨(R u113 Z2533 113),Z6775,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z7383,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3733,(R (R Z7734 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u20 Z980 20),(R Z4915 u76 76),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2084,Z5956,Z2084,Z2084⟩,⟨(R u127 Z2837 127),(R Z6971 u94 94),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4016,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u122 Z1318 122),(R (R Z5084 u22 22) u86 86),(R u122 Z1318 122),(R u122 Z1318 122)⟩,⟨Z2260,(R (R Z6267 u40 40) u104 104),Z2260,Z2260⟩,⟨(R Z3095 u58 58),(R (R Z7130 u40 40) u104 104),(R Z3095 u58 58),(R Z3095 u58 58)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4290 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1526 u22 22) u32 32),(R (R Z5353 u22 22) u86 86),(R (R Z1526 u22 22) u32 32),(R (R Z1526 u22 22) u32 32)⟩,⟨Z2384,Z6655,Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z7255,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4648,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1846,(R Z5569 u106 106),Z1846,Z1846⟩,⟨(R u113 Z2574 113),Z6824,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3521,(R (R Z7469 u40 40) u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3604,(R (R Z7616 u40 40) u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4724,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1907,(R Z5770 u106 106),Z1907,Z1907⟩,⟨(R u20 Z2665 20),(R (R Z6863 u40 40) u104 104),(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3793,(R Z7766 u116 116),(R u1 Z195 1)⟩,⟨Z1145,(R Z4969 u76 76),Z1145,Z1145⟩,⟨Z2143,Z6052,Z2143,Z2143⟩,⟨(R u49 Z2926 49),(R (R Z7018 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z4096 u76 76) u106 106),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1381,Z5164,Z1381,Z1381⟩,⟨Z2318,Z6456,Z2318,Z2318⟩,⟨(R u127 Z3154 127),(R Z7170 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z590,Z4356,Z590,Z590⟩,⟨Z1733,(R (R Z5386 u22 22) u86 86),Z1733,Z1733⟩,⟨(R Z2476 u40 40),Z6738,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3326,(R Z7296 u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3663,(R (R Z7668 u40 40) u104 104),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4787 u22 22) u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1944,Z5803,Z1944,Z1944⟩,⟨(R u113 Z2743 113),Z6888,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z258,Z3860,(R (R Z7821 u40 40) u104 104),Z258⟩,⟨(R u88 Z1218 88),(R Z5026 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2219,Z6132,Z2219,Z2219⟩,⟨(R u122 Z3004 122),Z7048,(R u122 Z3004 122),(R u122 Z3004 122)⟩⟩,⟨⟨(R u65 Z449 65),Z4160,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u20 Z1414 20),(R (R Z5317 u22 22) u86 86),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨Z2348,(R Z6520 u94 94),Z2348,Z2348⟩,⟨Z3217,(R Z7199 u116 116),Z3217,Z3217⟩⟩,⟨⟨Z669,(R Z4488 u106 106),Z669,Z669⟩,⟨Z1789,(R (R Z5404 u22 22) u86 86),Z1789,Z1789⟩,⟨(R u49 Z2516 49),Z6759,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3420,(R (R Z7350 u94 94) u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z87,Z3707,(R (R (R Z7705 u40 40) u94 94) u104 104),Z87⟩,⟨Z962,(R Z4861 u106 106),Z962,Z962⟩,⟨(R Z1976 u104 104),(R Z5841 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2796,(R Z6914 u116 116),Z2796,Z2796⟩⟩,⟨⟨(R Z296 u86 86),Z3884,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1289,(R Z5053 u76 76),Z1289,Z1289⟩,⟨Z2248,(R (R Z6207 u40 40) u104 104),Z2248,Z2248⟩,⟨(R u127 Z3050 127),Z7102,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z483,(R (R Z4266 u22 22) u86 86),Z483,Z483⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5336 u22 22) u86 86),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2365,(R (R Z6603 u40 40) u104 104),Z2365,Z2365⟩,⟨(R u127 Z3251 127),(R Z7239 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z715,(R Z4596 u106 106),Z715,Z715⟩,⟨Z1821,(R Z5514 u106 106),Z1821,Z1821⟩,⟨(R u113 Z2537 113),(R (R Z6786 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,Z7390,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3739,Z7742,(R u20 Z147 20)⟩,⟨(R u20 Z990 20),(R Z4920 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2104,Z5968,Z2104,Z2104⟩,⟨(R u127 Z2847 127),(R Z6979 u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4032,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1328,Z5102,Z1328,Z1328⟩,⟨Z2264,Z6280,Z2264,Z2264⟩,⟨(R u122 Z3101 122),(R Z7134 u116 116),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4298 u22 22) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5359 u22 22) u86 86),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2394,Z6714,Z2394,Z2394⟩,⟨(R u127 Z3292 127),Z7267,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4658 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1865 u104 104) u116 116),Z5581,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2594,(R Z6834 u94 94),Z2594,Z2594⟩,⟨Z3539,(R Z7476 u116 116),Z3539,Z3539⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3633,(R Z7624 u116 116),(R u65 Z27 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4737 u76 76),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1922,Z5779,Z1922,Z1922⟩,⟨Z2700,(R (R Z6867 u40 40) u104 104),Z2700,Z2700⟩⟩,⟨⟨(R u1 Z213 1),Z3816,(R Z7791 u116 116),(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),(R Z4975 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2151,Z6068,Z2151,Z2151⟩,⟨(R u122 (R u113 Z2943 113) 122),Z7027,(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4106 u76 76),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R Z1390 u95 95),(R Z5172 u106 106),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2328,(R (R Z6468 u40 40) u104 104),Z2328,Z2328⟩,⟨(R u127 Z3166 127),Z7178,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4432,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1751,(R (R (R Z5390 u22 22) u86 86) u106 106),Z1751,Z1751⟩,⟨Z2492,Z6744,Z2492,Z2492⟩,⟨Z3372,(R Z7321 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3680,Z7674,(R u1 Z44 1)⟩,⟨(R Z889 u22 22),(R (R (R Z4792 u22 22) u86 86) u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1958,Z5810,Z1958,Z1958⟩,⟨Z2767,(R (R Z6894 u40 40) u104 104),Z2767,Z2767⟩⟩,⟨⟨(R Z271 u22 22),Z3864,(R (R (R Z7827 u40 40) u104 104) u116 116),(R Z271 u22 22)⟩,⟨Z1236,(R (R Z5036 u76 76) u106 106),Z1236,Z1236⟩,⟨Z2229,Z6147,Z2229,Z2229⟩,⟨(R u122 Z3013 122),Z7055,(R u122 Z3013 122),(R u122 Z3013 122)⟩⟩,⟨⟨Z459,Z4170,Z459,Z459⟩,⟨(R u96 Z1433 96),(R (R Z5321 u22 22) u86 86),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2352,(R (R Z6544 u40 40) u104 104),Z2352,Z2352⟩,⟨(R u63 Z3233 63),Z7222,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z688,Z4504,Z688,Z688⟩,⟨Z1798,(R (R Z5409 u22 22) u86 86),Z1798,Z1798⟩,⟨(R u113 Z2525 113),Z6764,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3436,(R Z7359 u116 116),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3716,(R (R (R (R Z7715 u40 40) u94 94) u104 104) u116 116),(R u1 Z104 1)⟩,⟨(R Z966 u84 84),Z4874,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,(R Z5848 u106 106),Z2015,Z2015⟩,⟨(R Z2803 u86 86),(R (R Z6925 u40 40) u104 104),(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨Z300,(R Z3976 u76 76),Z300,Z300⟩,⟨Z1294,(R (R Z5075 u22 22) u86 86),Z1294,Z1294⟩,⟨Z2252,Z6216,Z2252,Z2252⟩,⟨(R u127 Z3061 127),(R (R Z7111 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z502,(R (R Z4278 u22 22) u86 86),Z502,Z502⟩,⟨(R Z1499 u95 95),(R (R Z5342 u22 22) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2370,(R (R Z6635 u40 40) u104 104),Z2370,Z2370⟩,⟨(R u127 Z3257 127),(R (R Z7245 u94 94) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4612,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1828,Z5546,Z1828,Z1828⟩,⟨(R u49 Z2542 49),Z6812,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3493,(R (R Z7427 u40 40) u104 104),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z159,Z3756,(R (R Z7748 u40 40) u104 104),Z159⟩,⟨Z1038,(R (R (R Z4940 u22 22) u76 76) u86 86),Z1038,Z1038⟩,⟨Z2109,Z5992,Z2109,Z2109⟩,⟨Z2855,Z6993,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z346 79),(R (R (R Z4057 u22 22) u76 76) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1335 u94 94),Z5111,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2276,(R (R Z6324 u40 40) u104 104),Z2276,Z2276⟩,⟨(R u122 Z3113 122),Z7147,(R u122 Z3113 122),(R u122 Z3113 122)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4306 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5374 u22 22) u86 86),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2400 u106 106),(R Z6720 u94 94),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u127 Z3296 127),(R (R Z7273 u40 40) u104 104),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4672 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1869 u104 104) u116 116),Z5621,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u49 Z2610 49),Z6840,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3557,Z3557⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33438 ok33438)
