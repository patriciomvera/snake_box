import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s27351 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375473) (lf 57349) (lf 57349)) (node (lf 15101075617) (lf 927847081589604392) (lf 15101075617) (lf 15101075617)) (node (lf 129206375243915) (lf 1004406080392364044) (lf 129206375243915) (lf 129206375243915)) (node (lf 16443662515) (lf 97863514849330) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624254603) (lf 981897979403911246) (lf 13624254603) (lf 13624254603)) (node (lf 1466419) (lf 123157785346106) (lf 1466419) (lf 1466419)) (node (lf 981902380672499858) (lf 14965997648) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980599019) (lf 120958896275516) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161240211) (lf 8855364976076177129488) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023607) (lf 918833285667848244) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718605909) (lf 846753701128798220) (lf 68725718605909) (lf 68725718605909)) (node (lf 8657969249) (lf 16375513176) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280084) (lf 9298023790048298139676) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581247) (lf 9150512914241415659596) (lf 1581247) (lf 1581247)) (node (lf 1925283) (lf 1098959680724336660) (lf 1925283) (lf 1925283)) (lf 3391803))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298439) (lf 1008919572671741992) (lf 127005875298439) (lf 127005875298439)) (node (lf 51132727140421) (lf 9932890132) (lf 51132727140421) (lf 51132727140421)) (node (lf 136905641320629) (lf 7748515317645549535288) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 112709673787525) (lf 810727101253877776) (lf 112709673787525) (lf 112709673787525)) (node (lf 33538930286643) (lf 119860458373196) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133264076821) (lf 1826920) (lf 51133264076821) (lf 51133264076821)) (node (lf 14020102025499227422780) (lf 107759119564868) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 810733704834072708) (lf 9298167898639304491024) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1531963) (lf 7527136373262611120182) (lf 1531963) (lf 1531963)) (node (lf 123709890977997) (lf 9395961868) (lf 123709890977997) (lf 123709890977997)) (lf 3195139)) (node (node (lf 121506572181645) (lf 8265105201110486532124) (lf 121506572181645) (lf 121506572181645)) (node (lf 565315) (lf 1008919572671791182) (lf 565315) (lf 565315)) (node (lf 7047274535) (lf 7305757421183091310630) (lf 7047274535) (lf 7047274535)) (lf 3162439))) (node (node (node (lf 13221666949) (lf 1008895937198424092) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1117015860944044072) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 1004418177570586674) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712130803) (lf 101162049798200) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892722831) (lf 113259361976336) (lf 13892722831) (lf 13892722831)) (node (lf 134702859460787) (lf 16912449620) (lf 134702859460787) (lf 134702859460787)) (node (lf 1108007568553951430) (lf 9002758780282980319240) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1056887) (lf 134153707094086) (lf 1056887) (lf 1056887))) (node (node (lf 12416376969) (lf 100066027552796) (lf 12416376969) (lf 12416376969)) (node (lf 9224227823600260169882) (lf 9298023806540972556346) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 828743700665794580) (lf 794719) (lf 794719)) (lf 3293461)) (node (node (lf 188431) (lf 14362001448) (lf 188431) (lf 188431)) (node (lf 15369543813) (lf 1080981565829988436) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 990883183661350950) (lf 16040943787) (lf 16040943787)) (lf 3162451))) (node (node (node (lf 9740061023700435124228) (lf 14631067738) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 16040452267) (lf 119858847760436) (lf 16040452267) (lf 16040452267)) (node (lf 62128917192781) (lf 12617244732) (lf 62128917192781) (lf 62128917192781)) (node (lf 113643749955258445950943288) (lf 9002902924058358759484) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 88520417976457) (lf 7084369458605781860368) (lf 88520417976457) (lf 88520417976457)) (node (lf 101717107957927) (lf 819754093865517108) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510733439179) (lf 9127526408) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056415) (lf 720976) (lf 2056415) (lf 2056415))) (node (node (lf 10537361547) (lf 7896017197248293535772) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021045) (lf 9298086860234290741312) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589668572) (lf 9002893894868871446548) (lf 140752589668572) (lf 140752589668572)) (lf 3211559)) (node (node (lf 1826959) (lf 1135006070465789992) (lf 1826959) (lf 1826959)) (node (lf 13289160840) (lf 9298239994716249522262) (lf 13289160840) (lf 13289160840)) (node (lf 16040911023) (lf 134151828045866) (lf 16040911023) (lf 16040911023)) (lf 3244381)))) (node (node (node (node (lf 155659) (lf 3539313) (lf 155659) (lf 155659)) (node (lf 160535408967720) (lf 1116998268757737512) (lf 160535408967720) (lf 160535408967720)) (node (lf 8634058124478226456770) (lf 76972190007308) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16846315699) (lf 1098976173398622258) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624369291) (lf 123156241842260) (lf 13624369291) (lf 13624369291)) (node (lf 102816619602099) (lf 112163071557696) (lf 102816619602099) (lf 102816619602099)) (node (lf 51133264076883) (lf 122609640079442) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846315707) (lf 134153036005436) (lf 16846315707) (lf 16846315707))) (node (node (lf 46732801187861) (lf 1008885487811330064) (lf 46732801187861) (lf 46732801187861)) (node (lf 66524279119913) (lf 8265069185507607035956) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555767885) (lf 103363488743436) (lf 53332555767885) (lf 53332555767885)) (node (lf 17249050865) (lf 16375513192) (lf 17249050865) (lf 17249050865))) (node (node (lf 86322065875085) (lf 8265060165114212745244) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581121) (lf 1117004865827668044) (lf 1581121) (lf 1581121)) (node (lf 1876069) (lf 6936777503711955402790) (lf 1876069) (lf 1876069)) (lf 3375425))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981061849222) (lf 117653516222504) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 1004418176765280294) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905641205941) (lf 891813886658396216) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 7526974222789667537028) (lf 918813493921382416) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3557187605) (lf 138552156323916) (lf 3557187605) (lf 3557187605)) (node (lf 64327672045637) (lf 6124949611188743929864) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067049149) (lf 9003002007648207601732) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 5838921751) (lf 819740897712603164) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 9150503894947532996662) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733389981) (lf 747678907372978196) (lf 121510733389981) (lf 121510733389981)) (lf 3211529)) (node (node (lf 8117288054694580748428) (lf 9298140883638609985564) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1614019) (lf 8043744299713359953998) (lf 1614019) (lf 1614019)) (node (lf 16577781959) (lf 846767996390572070) (lf 16577781959) (lf 16577781959)) (lf 3293511))) (node (node (node (lf 4765048839) (lf 10939433000) (lf 4765048839) (lf 4765048839)) (node (lf 129205167055019) (lf 105564793733166) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405532684431) (lf 1099000916571226162) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880279) (lf 120958627840056) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706439) (lf 136349106503696) (lf 13892706439) (lf 13892706439)) (node (lf 134702591025301) (lf 136353804124246) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798001593970114710) (lf 828737104132898824) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1007727) (lf 13556645962) (lf 1007727) (lf 1007727))) (node (node (lf 12416458889) (lf 113260167282716) (lf 12416458889) (lf 12416458889)) (node (lf 68723839311931) (lf 9298167921729048674362) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843423) (lf 7231970434992514236436) (lf 1843423) (lf 1843423)) (lf 3473693)) (node (node (lf 1319063) (lf 16643981352) (lf 1319063) (lf 1319063)) (node (lf 12027664488512300269574) (lf 1135026961187029076) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1126030764498567338) (lf 120957419880486) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3359063))) (node (node (node (lf 9731907719) (lf 16644333688) (lf 9731907719) (lf 9731907719)) (node (lf 131403384971407) (lf 138550545711156) (lf 131403384971407) (lf 131403384971407)) (node (lf 12396716473473078771788) (lf 107758515585092) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 141303956283577) (lf 103361072988220) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 720655664502898824) (lf 7600923328666862616592) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 135801968418983) (lf 7896044232040197341236) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855771) (lf 1098953083654569992) (lf 138003407855771) (lf 138003407855771)) (node (lf 2023615) (lf 134148204068944) (lf 2023615) (lf 2023615))) (node (node (lf 14698111123) (lf 7084369465202851627036) (lf 14698111123) (lf 14698111123)) (node (lf 139101174472861) (lf 1135012667535818816) (lf 139101174472861) (lf 139101174472861)) (node (lf 140752589668512) (lf 1098959680724140052) (lf 140752589668512) (lf 140752589668512)) (lf 3244331)) (node (node (lf 6509830173) (lf 927841584031383592) (lf 6509830173) (lf 6509830173)) (node (lf 1605768) (lf 1564767) (lf 1605768) (lf 1605768)) (node (lf 1657395039200723048) (lf 9002839868166017318962) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3408225)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 963882476215304232) (lf 1368103) (lf 1368103)) (node (lf 8634058124478159274122) (lf 1099000914021089292) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867093) (lf 134152364916786) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 15944059559947) (lf 702640709391581200) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816619585683) (lf 119859653066816) (lf 102816619585683) (lf 102816619585683)) (node (lf 51132995625029) (lf 1099000918718709842) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298289549712696230074) (lf 13153992772) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10182981059645083369476) (lf 8265105194513416765456) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 136901614297269) (lf 1008905279020630068) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332555702301) (lf 909804097522712588) (lf 53332555702301) (lf 53332555702301)) (lf 17249018081)) (node (node (lf 121506572230797) (lf 8043708243428550230044) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601568) (lf 9150548943038434689100) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852564549) (lf 6936804525309719674918) (lf 7852564549) (lf 7852564549)) (lf 3522881))) (node (node (node (lf 172037) (lf 1008895936393117712) (lf 172037) (lf 172037)) (node (lf 7046766631) (lf 136347495596072) (lf 7046766631) (lf 7046766631)) (node (lf 120960038027460) (lf 11409285162) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135043461982863540) (lf 101160975990840) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 918820095555379332) (lf 1008885487810969616) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7852204085) (lf 131955220676686) (lf 7852204085) (lf 7852204085)) (node (lf 102762974726248130400632852) (lf 666607518621007880) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664395965) (lf 108857557385286) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1761431) (lf 85767544438812) (lf 1761431) (lf 1761431)) (node (lf 138001394393259) (lf 8043744286519220420662) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218653) (lf 6936777493816350752788) (lf 139103322218653) (lf 139103322218653)) (lf 3326221)) (node (node (lf 8117414157133615890572) (lf 11677319208) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1613893) (lf 9298122896727891165262) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 9002893904764476096550) (lf 66528037642281) (lf 66528037642281)) (lf 3244363))) (node (node (node (lf 13355786375) (lf 12080930868) (lf 13355786375) (lf 13355786375)) (node (lf 1053944579064422562) (lf 136351119769646) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1071978770998018190) (lf 122607895248952) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577650871) (lf 882808886426894396) (lf 16577650871) (lf 16577650871))) (node (node (lf 44531361882121) (lf 7527082309176361648144) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296319124) (lf 138553095848026) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769429) (lf 846751502642413576) (lf 66526963769429) (lf 66526963769429)) (node (lf 115457138689183988937637950) (lf 1098989367538286666) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 101165137297544) (lf 123155772080156) (lf 101165137297544) (lf 101165137297544)) (node (lf 35738221977629) (lf 9150503900445091135552) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 846758100785922068) (lf 1843297) (lf 1843297)) (lf 3408159)) (node (node (lf 1269911) (lf 837768490630152232) (lf 1269911) (lf 1269911)) (node (lf 15503843527) (lf 1117024657037197396) (lf 15503843527) (lf 15503843527)) (node (lf 7449731119) (lf 134151559610406) (lf 7449731119) (lf 7449731119)) (lf 3211609))) (node (node (node (lf 1187977) (lf 927847087293972544) (lf 1187977) (lf 1187977)) (node (lf 16174669969) (lf 123157516910646) (lf 16174669969) (lf 16174669969)) (node (lf 47834460741651) (lf 14966882372) (lf 47834460741651) (lf 47834460741651)) (node (lf 136905708437688) (lf 945859282820808764) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5570453523) (lf 9150449830861283524624) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925142) (lf 7527136372163099492404) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029609626) (lf 747674510937079820) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105473) (lf 1098993765584666706) (lf 2105473) (lf 2105473))) (node (node (lf 8043618171440365453450) (lf 8855274910680699322396) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 9298023808194401697948) (lf 8265123235300205346880) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1925349) (lf 115458653700116) (lf 1925349) (lf 1925349)) (lf 3457327)) (node (node (lf 1319069) (lf 864793387331960872) (lf 1319069) (lf 1319069)) (node (lf 99739700883462732043010058) (lf 1004400582565707784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657395039200673872) (lf 8117414167024857743410) (lf 1657395039200673872) (lf 1657395039200673872)) (lf 3514795)))) (node (node (node (node (lf 1335431) (lf 3187075) (lf 1335431) (lf 1335431)) (node (lf 10847144912192706764806) (lf 1117004865827602472) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 44535388921869) (lf 1004411578487455764) (lf 44535388921869) (lf 44535388921869)) (node (lf 112434676557187077582389332) (lf 8117414170323392626744) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 86321394720907) (lf 7084252365015470014480) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929043885775664726162) (lf 138551351017536) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 46734814781461) (lf 134155384815704) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727329235005) (lf 945863680867319876) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12147925139) (lf 8265123208911926280208) (lf 12147925139) (lf 12147925139)) (node (lf 136902151184565) (lf 9298122882434240004148) (lf 136902151184565) (lf 136902151184565)) (node (lf 68725718556701) (lf 9395896332) (lf 68725718556701) (lf 68725718556701)) (lf 17248821441)) (node (node (lf 103914654638221) (lf 1008892084881096732) (lf 103914654638221) (lf 103914654638221)) (node (lf 17248559293) (lf 9298167931624653324364) (lf 17248559293) (lf 17248559293)) (node (lf 16376438980) (lf 828753597881057318) (lf 16376438980) (lf 16376438980)) (lf 3227973))) (node (node (node (lf 10000343173) (lf 864780749122306076) (lf 10000343173) (lf 10000343173)) (node (lf 7046897705) (lf 1117010363385823272) (lf 7046897705) (lf 7046897705)) (node (lf 990904631520952460) (lf 1004410480989077554) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023543) (lf 1098979471933440056) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 98965710602256) (lf 5301985295) (lf 5301985295)) (node (lf 103916265447603) (lf 14630469716) (lf 103916265447603) (lf 103916265447603)) (node (lf 103367511432038939215151126) (lf 747672310840082440) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609606779068) (lf 120959567364166) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 14429642887) (lf 1116978477548240924) (lf 14429642887) (lf 14429642887)) (node (lf 7010609527555859234970) (lf 7600923351756606799930) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1135030266232520860) (lf 801722104512135188) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 3490065)) (node (node (lf 778273) (lf 12885426216) (lf 778273) (lf 778273)) (node (lf 11953940565910645915652) (lf 9150593980134220103758) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 13282196226605860044840) (lf 990883183661285414) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 13691543628) (lf 13355901063) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 112162266251316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523155985) (lf 1004410481660166204) (lf 44535523155985) (lf 44535523155985)) (node (lf 66528306077753) (lf 107764756545596) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10035389081661512728584) (lf 8043591143241168617488) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 136355548954736) (lf 31339772796967) (lf 31339772796967)) (node (lf 51133398278219) (lf 74773770665992) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105567) (lf 115455700910160) (lf 2105567) (lf 2105567))) (node (node (lf 3959660571) (lf 6862999529118679597084) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187765) (lf 8043708263219759530048) (lf 106115557187765) (lf 106115557187765)) (node (lf 106390194929471084095537184) (lf 882786896731209748) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3260709)) (node (node (lf 1237135) (lf 98961684070440) (lf 1237135) (lf 1237135)) (node (lf 15503777927) (lf 9150566962934502342742) (lf 15503777927) (lf 15503777927)) (node (lf 16175194287) (lf 11409162282) (lf 16175194287) (lf 16175194287)) (lf 3342681))) (node (node (node (lf 5033517067) (lf 1080969474624847936) (lf 5033517067) (lf 5033517067)) (node (lf 16107552912) (lf 112162668904506) (lf 16107552912) (lf 16107552912)) (node (lf 120410953375891) (lf 14966898758) (lf 120410953375891) (lf 120410953375891)) (node (lf 8389615707) (lf 103361073053756) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161191059) (lf 8855355968876922372112) (lf 14161191059) (lf 14161191059)) (node (lf 35737953558581) (lf 8043645206227906461748) (lf 35737953558581) (lf 35737953558581)) (node (lf 53332555817037) (lf 101164465455116) (lf 53332555817037) (lf 53332555817037)) (node (lf 8658067521) (lf 14764703832) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569877) (lf 7600923335263932383260) (lf 51131384569877) (lf 51131384569877)) (node (lf 532543) (lf 9298167925027583557696) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 9932832788) (lf 1925351) (lf 1925351)) (lf 3227955)) (node (node (lf 1319057) (lf 1008908577555300392) (lf 1319057) (lf 1319057)) (node (lf 129206509478091) (lf 14966390792) (lf 129206509478091) (lf 129206509478091)) (node (lf 7718199347) (lf 891810588123512882) (lf 7718199347) (lf 7718199347)) (lf 3260777))))) (node (node (node (node (node (lf 155653) (lf 3457393) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 105558753935400) (lf 1368227) (lf 1368227)) (node (lf 129207314800843) (lf 1004410478438940684) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577880275) (lf 11946033202) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476787339) (lf 1008919577168183374) (lf 11476787339) (lf 11476787339)) (node (lf 32439284441139) (lf 131953878499386) (lf 32439284441139) (lf 32439284441139)) (node (lf 1089988771729391762) (lf 655423) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599003) (lf 9003002003250161090620) (lf 16980599003) (lf 16980599003))) (node (node (lf 14161436819) (lf 9150512881256066826256) (lf 14161436819) (lf 14161436819)) (node (lf 66524279136297) (lf 8265060178308352278580) (lf 66524279136297) (lf 66524279136297)) (node (lf 51133398294557) (lf 846753701665669132) (lf 51133398294557) (lf 51133398294557)) (node (lf 8657969217) (lf 14764802140) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663781805736280076) (lf 7600977378459460927516) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1564859) (lf 9298086866831360507980) (lf 1564859) (lf 1564859)) (node (lf 1990851) (lf 134150351650836) (lf 1990851) (lf 1990851)) (lf 3440955))) (node (node (node (lf 1089541) (lf 3539325) (lf 1089541) (lf 1089541)) (node (lf 819750800901554310) (lf 1080977167783411752) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 14966489108) (lf 44535388872717) (lf 44535388872717)) (node (lf 139104664576181) (lf 882806687940509752) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 112710479126669) (lf 819734300642836496) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639475) (lf 123158993305676) (lf 3825639475) (lf 3825639475)) (node (lf 64327403610181) (lf 16375513183) (lf 64327403610181) (lf 64327403610181)) (node (lf 14020102025498824769596) (lf 13154058308) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 1237015) (lf 9150666003643397701648) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 7600923349557583544374) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 120955675049996) (lf 139103322218715) (lf 139103322218715)) (lf 3219847)) (node (node (lf 121508719730837) (lf 8855401011470265925660) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 1080977167783460942) (lf 581699) (lf 581699)) (node (lf 6912794663) (lf 846767994779959334) (lf 6912794663) (lf 6912794663)) (lf 3211591))) (node (node (node (lf 1105927) (lf 1335336) (lf 1105927) (lf 1105927)) (node (lf 1342130966160039946) (lf 1135030259721961512) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 100949364644900102929432590) (lf 122607492595762) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16712130791) (lf 12348751928) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745222795) (lf 9664364560) (lf 11745222795) (lf 11745222795)) (node (lf 134702322573461) (lf 119861129461846) (lf 134702322573461) (lf 134702322573461)) (node (lf 999917328870719638) (lf 9002812823478508863496) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1056879) (lf 111056580640842) (lf 1056879) (lf 1056879))) (node (node (lf 10805747849) (lf 102265050841116) (lf 10805747849) (lf 10805747849)) (node (lf 1548349) (lf 1008908577555513402) (lf 1548349) (lf 1548349)) (node (lf 778331) (lf 828743701202665492) (lf 778331) (lf 778331)) (lf 3326229)) (node (node (lf 778255) (lf 14630469672) (lf 778255) (lf 778255)) (node (lf 1026932878448541828) (lf 1117010363385823316) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16846250187) (lf 91266445148198) (lf 16846250187) (lf 16846250187)) (lf 3195219))) (node (node (node (lf 1188972292462395396) (lf 15033720928) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 11745419407) (lf 123157382692916) (lf 11745419407) (lf 11745419407)) (node (lf 53331750395921) (lf 14966816828) (lf 53331750395921) (lf 53331750395921)) (node (lf 113643749955258445950812216) (lf 909830484728037436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 9731940489) (lf 9150404794865009737744) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 7896026217641687826484) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 990866691792273416) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056383) (lf 134148203937872) (lf 2056383) (lf 2056383))) (node (node (lf 12550643867) (lf 8264952078723155656732) (lf 12550643867) (lf 12550643867)) (node (lf 139100906021021) (lf 963875879145603136) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709958095008) (lf 81369766690836) (lf 123709958095008) (lf 123709958095008)) (lf 3309863)) (node (node (lf 8191210140627507527822) (lf 837769590141796392) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13289160840) (lf 9298167939321234718810) (lf 13289160840) (lf 13289160840)) (node (lf 16040714415) (lf 6936804531906789441586) (lf 16040714415) (lf 16040714415)) (lf 3277149)))) (node (node (node (node (lf 9518817189505810874372) (lf 3277173) (lf 9518817189505810874372) (lf 9518817189505810874372)) (node (lf 160535408869380) (lf 1135012667535654952) (lf 160535408869380) (lf 160535408869380)) (node (lf 8043708269824413548682) (lf 122604942458892) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16309182643) (lf 9003001997752602951730) (lf 16309182643) (lf 16309182643))) (node (node (lf 13624500363) (lf 1008926174237950042) (lf 13624500363) (lf 13624500363)) (node (lf 100617462112403) (lf 113262583201856) (lf 100617462112403) (lf 100617462112403)) (node (lf 48933972369477) (lf 990907373118521426) (lf 48933972369477) (lf 48933972369477)) (node (lf 16846250203) (lf 909834883848290372) (lf 16846250203) (lf 16846250203))) (node (node (lf 10182836931262867980292) (lf 1080943082922999824) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 66524816023593) (lf 8855364995867386429492) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057749) (lf 9002857861673805905932) (lf 68725987057749) (lf 68725987057749)) (lf 17249050849)) (node (node (lf 103914386186389) (lf 9298077833243826683932) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806208975238779568160) (lf 1135019264605585484) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7852597349) (lf 801731998506172454) (lf 7852597349) (lf 7852597349)) (lf 3408193))) (node (node (node (lf 1409392645) (lf 3539327) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 119852807913512) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 112713566560397) (lf 11140849702) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104664461493) (lf 108863999754296) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 918813498284261508) (lf 927820693310341136) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7852171315) (lf 13825114190) (lf 7852171315) (lf 7852171315)) (node (lf 51132995510293) (lf 630578721601978376) (lf 51132995510293) (lf 51132995510293)) (node (lf 141304224719069) (lf 13154189380) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1237139) (lf 837755296490520604) (lf 1237139) (lf 1237139)) (node (lf 103916399648923) (lf 7896134305132256542774) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766813) (lf 747678907909849108) (lf 139103053766813) (lf 139103053766813)) (lf 3293449)) (node (node (lf 8117414157133615939732) (lf 9150593952646429409308) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1630403) (lf 8265105228598277226574) (lf 1630403) (lf 1630403)) (node (lf 16577781927) (lf 103365233573926) (lf 16577781927) (lf 16577781927)) (lf 3342663))) (node (node (node (lf 9597689991) (lf 123156241842216) (lf 9597689991) (lf 9597689991)) (node (lf 129204361715851) (lf 112161863598126) (lf 129204361715851) (lf 129204361715851)) (node (lf 1071978770998051014) (lf 1004406083345154104) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577880247) (lf 12348883000) (lf 16577880247) (lf 16577880247))) (node (node (lf 13892968591) (lf 138548129792016) (lf 13892968591) (lf 13892968591)) (node (lf 134702859460757) (lf 123159932829786) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348821) (lf 8117396129536604045320) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007711) (lf 990902974870650954) (lf 1007711) (lf 1007711))) (node (node (lf 828750302433935496) (lf 10469670940) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 33539064504349) (lf 9298276008120105762874) (lf 33539064504349) (lf 33539064504349)) (node (lf 1827035) (lf 846758099175309332) (lf 1827035) (lf 1827035)) (lf 3490077)) (node (node (lf 1319055) (lf 16912449576) (lf 1319055) (lf 1319055)) (node (lf 12027736546106338197510) (lf 1080987063388209236) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1957999) (lf 9003001991155533185062) (lf 1957999) (lf 1957999)) (lf 3408215))) (node (node (node (lf 1122439) (lf 16644595832) (lf 1122439) (lf 1122439)) (node (lf 8781505959233624260750) (lf 105565330604086) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12396644407632502292496) (lf 122608700555332) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 140754200477940) (lf 12617121852) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 1204243) (lf 864770298930003984) (lf 1204243) (lf 1204243)) (node (lf 135801968418967) (lf 8264979113515059462196) (lf 135801968418967) (lf 135801968418967)) (node (lf 138003407790235) (lf 134149546344456) (lf 138003407790235) (lf 138003407790235)) (node (lf 1958111) (lf 16375513168) (lf 1958111) (lf 1958111))) (node (node (lf 12550627467) (lf 9150404801462079504412) (lf 12550627467) (lf 12550627467)) (node (lf 139100905971869) (lf 8043744292016778559552) (lf 139100905971869) (lf 139100905971869)) (node (lf 843877) (lf 945837291514511380) (lf 843877) (lf 843877)) (lf 3309867)) (node (node (lf 4362346513) (lf 1008906378532012072) (lf 4362346513) (lf 4362346513)) (node (lf 1663051) (lf 1004379691844468744) (lf 1663051) (lf 1663051)) (node (lf 1657386792662138960) (lf 7231970451485188653106) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 3440993)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 30239724216359) (lf 981896874993221672) (lf 30239724216359) (lf 30239724216359)) (node (lf 1679437) (lf 1004400583371014164) (lf 1679437) (lf 1679437)) (node (lf 68727597867061) (lf 7231970454783723536440) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 15944059559941) (lf 85771570872336) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213631667) (lf 123158187999296) (lf 133603213631667) (lf 133603213631667)) (node (lf 64327672045651) (lf 120952655151192) (lf 64327672045651) (lf 64327672045651)) (node (lf 2072701) (lf 1098986069003206724) (lf 2072701) (lf 2072701))) (node (node (lf 83418980840616371454885892) (lf 8855401004873196158992) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12953526455) (lf 1080962874132299828) (lf 12953526455) (lf 12953526455)) (node (lf 68725987057693) (lf 111060070252556) (lf 68725987057693) (lf 68725987057693)) (lf 17249018049)) (node (node (lf 121508719730843) (lf 9298086840443081441308) (lf 121508719730843) (lf 121508719730843)) (node (lf 11806492703664705568800) (lf 9298122895628379537484) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 958565) (lf 828753596270444582) (lf 958565) (lf 958565)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 89620666974236) (lf 4630683653) (lf 4630683653)) (node (lf 57728185999399) (lf 138546787287080) (lf 57728185999399) (lf 57728185999399)) (node (lf 990904631520952460) (lf 1004403883919212594) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 1117027414004498612) (lf 990893079265935416) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1171471) (lf 1080943082922639376) (lf 1171471) (lf 1171471)) (node (lf 4094074901) (lf 136353267253326) (lf 4094074901) (lf 4094074901)) (node (lf 1761367) (lf 6789149491433807593480) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975708) (lf 108858631127110) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12282159251) (lf 963856087935942684) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 8855401025763917086774) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053652125) (lf 7231925398996240449556) (lf 139103053652125) (lf 139103053652125)) (lf 3375377)) (node (node (lf 270363) (lf 12080021544) (lf 270363) (lf 270363)) (node (lf 11953940565911115702338) (lf 9150566958536455831630) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 13282196226605860044900) (lf 891803991053746214) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3293515))) (node (node (node (lf 11208351879) (lf 12215148598) (lf 11208351879) (lf 11208351879)) (node (lf 1053937981793255562) (lf 100067638165556) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 8781650092016033906830) (lf 12348809272) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9150697582724241866934) (lf 7748515319844572790844) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10035172900632860393480) (lf 7600869285471334072336) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 1098981675319574676) (lf 131956428636256) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 12691900407449987498068) (lf 846751503716155400) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2105595) (lf 134153975529546) (lf 2105595) (lf 2105595))) (node (node (lf 101165808402568) (lf 131951865233436) (lf 101165808402568) (lf 101165808402568)) (node (lf 68723839311925) (lf 9298077853035035983936) (lf 68723839311925) (lf 68723839311925)) (node (lf 53332555800657) (lf 103364025614356) (lf 53332555800657) (lf 53332555800657)) (lf 3473695)) (node (node (lf 1269903) (lf 864790088797028392) (lf 1269903) (lf 1269903)) (node (lf 13893165191) (lf 1135043453861691476) (lf 13893165191) (lf 13893165191)) (node (lf 16175194347) (lf 101166478721066) (lf 16175194347) (lf 16175194347)) (lf 3227993))) (node (node (node (lf 1138699) (lf 105564055699520) (lf 1138699) (lf 1138699)) (node (lf 16174817425) (lf 131953610063926) (lf 16174817425) (lf 16174817425)) (node (lf 102158438020456222141603906) (lf 1099000917779185732) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 140754200477880) (lf 115461338054716) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 10134659219) (lf 9298023783451228373008) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651826838) (lf 7600923348458071916596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9224371956382669815962) (lf 6789203536828359393292) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8658067577) (lf 9003002015344788996178) (lf 8658067577) (lf 8658067577))) (node (node (lf 1286173) (lf 9150422815860589019164) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 9298140903429819285568) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 1990885) (lf 9002956945263654748180) (lf 1990885) (lf 1990885)) (lf 3522863)) (node (node (lf 10805813393) (lf 918836583665713192) (lf 10805813393) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 1004406080123928584) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17181843694) (lf 846774593460338738) (lf 17181843694) (lf 17181843694)) (lf 3539297)))) (node (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 1135019264605519912) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688581) (lf 1004418175557320724) (lf 51132458688581) (lf 51132458688581)) (node (lf 112434528969722038816768052) (lf 846777891995222072) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 112709673787531) (lf 8264843985735028801552) (lf 112709673787531) (lf 112709673787531)) (node (lf 8929061900174174208146) (lf 113263388508236) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 64327135158293) (lf 14764728412) (lf 64327135158293) (lf 64327135158293)) (node (lf 14020102025499227619420) (lf 115461874925636) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 10537312389) (lf 9298140877041540218896) (lf 10537312389) (lf 10537312389)) (node (lf 16711622837) (lf 8855446060660679245876) (lf 16711622837) (lf 16711622837)) (node (lf 68725718491165) (lf 1098955282677628940) (lf 68725718491165) (lf 68725718491165)) (lf 9482761497348356702400)) (node (node (lf 121506840682637) (lf 1116978477548601372) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953526433) (lf 9298276018015710412876) (lf 12953526433) (lf 12953526433)) (node (lf 7449944167) (lf 101166210285606) (lf 7449944167) (lf 7449944167)) (lf 3260741))) (node (node (node (lf 13221568645) (lf 927831143905607708) (lf 13221568645) (lf 13221568645)) (node (lf 7046766601) (lf 1135024762163740712) (lf 7046766601) (lf 7046766601)) (node (lf 120960037978252) (lf 1004411580500721714) (lf 120960037978252) (lf 120960037978252)) (node (lf 8121147479) (lf 945857082723811384) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956875) (lf 102264245534736) (lf 9731956875) (lf 9731956875)) (node (lf 101716973740181) (lf 15033172052) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215052822) (lf 8117315064743311228936) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1139548161054572732) (lf 9003002008747719229510) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 14429905047) (lf 1134992876326158364) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029098) (lf 864793388674187322) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135028616763637916) (lf 97866467393556) (lf 1135028616763637916) (lf 1135028616763637916)) (lf 3522833)) (node (node (lf 221207) (lf 13690830888) (lf 221207) (lf 221207)) (node (lf 97926681115943859833552900) (lf 9150666037728258162766) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860028456) (lf 91266445082662) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3490127))) (node (node (node (lf 13356032135) (lf 13825761358) (lf 13356032135) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 113261777895476) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62128917192783) (lf 1004411581171810364) (lf 62128917192783) (lf 62128917192783)) (node (lf 66528305946681) (lf 9002893916859104002108) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035389081661512712200) (lf 8264952072126085890064) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 30239992635415) (lf 138554572243056) (lf 30239992635415) (lf 30239992635415)) (node (lf 104575551798932480008470554) (lf 9127460872) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2105535) (lf 14093533264) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 7084360458003596869660) (lf 6107144219) (lf 6107144219)) (node (lf 106115557187741) (lf 8265069192104676802624) (lf 106115557187741) (lf 106115557187741)) (node (lf 106390194929471084095471648) (lf 8117450179329202356244) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3309861)) (node (node (lf 1564823) (lf 963869282075574312) (lf 1564823) (lf 1564823)) (node (lf 8486466157489704943750) (lf 9298140915524447191126) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943823) (lf 990885382684606506) (lf 16040943823) (lf 16040943823)) (lf 3359067))) (node (node (node (lf 9597722763) (lf 927853684363739212) (lf 9597722763) (lf 9597722763)) (node (lf 131954281660560) (lf 113262180548666) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605092909203) (lf 13556768842) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389615675) (lf 12617187388) (lf 8389615675) (lf 8389615675))) (node (node (lf 12013723795) (lf 927820693713305616) (lf 12013723795) (lf 12013723795)) (node (lf 31339772813353) (lf 8265006135112823734324) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725987057755) (lf 9002839847275296391180) (lf 68725987057755) (lf 68725987057755)) (node (lf 8658034801) (lf 1098999263142838360) (lf 8658034801) (lf 8658034801))) (node (node (lf 51131384569869) (lf 8265006121918684200988) (lf 51131384569869) (lf 51131384569869)) (node (lf 516155) (lf 8043708269816829296716) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 1098959680724205588) (lf 1990887) (lf 1990887)) (lf 3359031)) (node (node (lf 1581217) (lf 1116994970222805032) (lf 1581217) (lf 1581217)) (node (lf 113813212455051) (lf 1099000913752653832) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577896691) (lf 945853783786258482) (lf 16577896691) (lf 16577896691)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 90119) (lf 90119)) (node (lf 1400995) (lf 963875879145439272) (lf 1400995) (lf 1400995)) (node (lf 120410416439435) (lf 122604942393356) (lf 120410416439435) (lf 120410416439435)) (node (lf 16577880243) (lf 1098976173398556722) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624270987) (lf 1080977171206242382) (lf 13624270987) (lf 13624270987)) (node (lf 11289920813158069854226) (lf 136351925076026) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1089990970752647314) (lf 778320) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980598971) (lf 12617318460) (lf 16980598971) (lf 16980598971))) (node (node (lf 7748434236364146507923) (lf 963849490866536464) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 8855355988668131672116) (lf 35737953542185) (lf 35737953542185)) (node (lf 68725718605901) (lf 8117414146134136815628) (lf 68725718605901) (lf 68725718605901)) (node (lf 8657838145) (lf 1098999263142936668) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663780156267462668) (lf 918820091528314908) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1564855) (lf 981896874993287244) (lf 1564855) (lf 1564855)) (node (lf 1990819) (lf 9002776811174164250662) (lf 1990819) (lf 1990819)) (lf 3506491))) (node (node (node (lf 872488965) (lf 3359103) (lf 872488965) (lf 872488965)) (node (lf 1035927981531652258) (lf 1117005965339246632) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51132727140365) (lf 1099000914557960212) (lf 51132727140365) (lf 51132727140365)) (node (lf 139104933028069) (lf 107764488110136) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112710479093893) (lf 837748699420753936) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325255864371) (lf 131955086458956) (lf 64325255864371) (lf 64325255864371)) (node (lf 48933972254741) (lf 16376389748) (lf 48933972254741) (lf 48933972254741)) (node (lf 139105067245789) (lf 1098986069003272260) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 5838659603) (lf 10469310492) (lf 5838659603) (lf 5838659603)) (node (lf 94905178124558541550665754) (lf 8265006136212335362102) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890977949) (lf 134149814779916) (lf 123709890977949) (lf 123709890977949)) (lf 3285391)) (node (node (lf 121508719730829) (lf 9150548916650155622428) (lf 121508719730829) (lf 121508719730829)) (node (lf 614467) (lf 1117005965339295822) (lf 614467) (lf 614467)) (node (lf 16040911047) (lf 846767995316830246) (lf 16040911047) (lf 16040911047)) (lf 3227975))) (node (node (node (lf 2617319431) (lf 102265520603176) (lf 2617319431) (lf 2617319431)) (node (lf 1342130966965346314) (lf 1135043453861691432) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 131405532717255) (lf 11946156082) (lf 131405532717255) (lf 131405532717255)) (node (lf 16712130775) (lf 1098979471933505592) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892706443) (lf 123154966773776) (lf 13892706443) (lf 13892706443)) (node (lf 103916265447573) (lf 123159664394326) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 6936804508817045258248) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1056863) (lf 990902974870585418) (lf 1056863) (lf 1056863))) (node (node (lf 12416458901) (lf 105563585773596) (lf 12416458901) (lf 12416458901)) (node (lf 35738222026805) (lf 1135009369000935482) (lf 35738222026805) (lf 35738222026805)) (node (lf 778327) (lf 101165002326036) (lf 778327) (lf 778327)) (lf 3375389)) (node (node (lf 86441664369572614215221262) (lf 15033172008) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1630279) (lf 1135024762163740756) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 1098969576328855590) (lf 16846250155) (lf 16846250155)) (lf 3277139))) (node (node (node (lf 1188972292932182020) (lf 16107462768) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 16040452263) (lf 131953475846196) (lf 16040452263) (lf 16040452263)) (node (lf 62127843418129) (lf 1099000917242314812) (lf 62127843418129) (lf 62127843418129)) (node (lf 113643749955258445145505848) (lf 111063291478076) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10805715085) (lf 7084387473004291375120) (lf 10805715085) (lf 10805715085)) (node (lf 135802102669491) (lf 7084387492795500675124) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003407855819) (lf 9003001974662858768392) (lf 138003407855819) (lf 138003407855819)) (node (lf 2023663) (lf 14764703824) (lf 2023663) (lf 2023663))) (node (node (lf 14698127515) (lf 8855247889082935050268) (lf 14698127515) (lf 14698127515)) (node (lf 106115557138589) (lf 1008911876090396736) (lf 106115557138589) (lf 106115557138589)) (node (lf 1153045214564941984) (lf 81370840432660) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3457321)) (node (node (lf 2214830097) (lf 864791188308672552) (lf 2214830097) (lf 2214830097)) (node (lf 13289160840) (lf 9150666047623862812768) (lf 13289160840) (lf 13289160840)) (node (lf 8855513644349823500462) (lf 828760193340211250) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3318163)))) (node (node (node (node (lf 1106053) (lf 3309941) (lf 1106053) (lf 1106053)) (node (lf 1315106070263562244) (lf 927853678659469352) (lf 1315106070263562244) (lf 1315106070263562244)) (node (lf 8634004080183119200394) (lf 9396019212) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9224480056519836713138) (lf 11946229810) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7453250302387237781643) (lf 1008926176385433690) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 12885590080) (lf 133602945179827) (lf 133602945179827)) (node (lf 64327403610195) (lf 14093639762) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846250171) (lf 111063828348996) (lf 16846250171) (lf 16846250171))) (node (node (lf 10182981046450943836164) (lf 1116971880478834704) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106115288719541) (lf 963869282075836468) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332555767837) (lf 882782499758440460) (lf 53332555767837) (lf 53332555767837)) (lf 17249050817)) (node (node (lf 121506572230805) (lf 927827290783072284) (lf 121506572230805) (lf 121506572230805)) (node (lf 11806492703664705601592) (lf 8265105227498765598796) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047258181) (lf 801732000116785190) (lf 7047258181) (lf 7047258181)) (lf 3440961))) (node (node (node (lf 106501) (lf 10939924496) (lf 106501) (lf 106501)) (node (lf 3825541159) (lf 123151745450024) (lf 3825541159) (lf 3825541159)) (node (lf 121509793849485) (lf 14966636582) (lf 121509793849485) (lf 121509793849485)) (node (lf 1135043461982863588) (lf 111063023042616) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 918820095555379338) (lf 79170474672144) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 4094107701) (lf 119860592590926) (lf 4094107701) (lf 4094107701)) (node (lf 64327672045589) (lf 6124985639985762959368) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224719037) (lf 1098986069003403332) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237127) (lf 864776894657396764) (lf 1237127) (lf 1237127)) (node (lf 138001394393267) (lf 9150512902146787754038) (lf 138001394393267) (lf 138001394393267)) (node (lf 139103322218701) (lf 747678908983590932) (lf 139103322218701) (lf 139103322218701)) (lf 3178765)) (node (node (lf 8117414157133615939724) (lf 9298167905236374257692) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663171) (lf 8855401038958056620110) (lf 1663171) (lf 1663171)) (node (lf 15503777959) (lf 9002857875967457067046) (lf 15503777959) (lf 15503777959)) (lf 3162443))) (node (node (node (lf 10134560903) (lf 136350381572136) (lf 10134560903) (lf 10134560903)) (node (lf 129205167022219) (lf 11677630510) (lf 129205167022219) (lf 129205167022219)) (node (lf 999912930287337614) (lf 1004410481391730744) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577781975) (lf 1098979471933636664) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 6862999522521609830416) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 846777897163571348) (lf 131956025983066) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 66526426882133) (lf 828737105206640648) (lf 66526426882133) (lf 66526426882133)) (node (lf 974959) (lf 120959835799626) (lf 974959) (lf 974959))) (node (node (lf 87970997764232) (lf 117658213859356) (lf 87970997764232) (lf 87970997764232)) (node (lf 68723570860085) (lf 7600977398250670227520) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827031) (lf 846758099712180244) (lf 1827031) (lf 1827031)) (lf 3522845)) (node (node (lf 1564833) (lf 864786790262095912) (lf 1564833) (lf 1564833)) (node (lf 12027736550504384708614) (lf 1117015860944044116) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7584211023) (lf 11140923430) (lf 7584211023) (lf 7584211023)) (lf 3424599))) (node (node (node (lf 9731907717) (lf 16912769148) (lf 9731907717) (lf 9731907717)) (node (lf 12953444497) (lf 112162400469046) (lf 12953444497) (lf 12953444497)) (node (lf 1728595) (lf 990899676537126980) (lf 1728595) (lf 1728595)) (node (lf 1153058410315284664) (lf 1098981670956695612) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3422724115) (lf 8265006115321614434320) (lf 3422724115) (lf 3422724115)) (node (lf 7010591510958326464662) (lf 8855274923874838855732) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675210) (lf 666609716570521612) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1958079) (lf 990907372917162066) (lf 1958079) (lf 1958079))) (node (node (lf 14698111115) (lf 7084387479601361141788) (lf 14698111115) (lf 14698111115)) (node (lf 864795044787683484) (lf 8855401031261475225664) (lf 864795044787683484) (lf 864795044787683484)) (node (lf 876647) (lf 8117513229723985657876) (lf 876647) (lf 876647)) (lf 3359023)) (node (node (lf 6509830161) (lf 1116992771199516712) (lf 6509830161) (lf 6509830161)) (node (lf 50033081294923) (lf 1004384089891045384) (lf 50033081294923) (lf 50033081294923)) (node (lf 1657395039200723024) (lf 846774591849726002) (lf 1657395039200723024) (lf 1657395039200723024)) (lf 3473761)))) (node (node (node (node (lf 1138823) (lf 3473785) (lf 1138823) (lf 1138823)) (node (lf 10847144912193109426215) (lf 1008918473160097832) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 44535388921925) (lf 1004406080929234964) (lf 44535388921925) (lf 44535388921925)) (node (lf 66528305913909) (lf 846777890384609336) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 42333143965709) (lf 6641530507245635469328) (lf 42333143965709) (lf 42333143965709)) (node (lf 6863008549520194945170) (lf 131954281152576) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 51132995624981) (lf 778328) (lf 51132995624981) (lf 51132995624981)) (node (lf 68727732084797) (lf 945863679793578052) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10182981059645553156100) (lf 9150548910053085855760) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 16711622839) (lf 1135006070466052148) (lf 16711622839) (lf 16711622839)) (node (lf 68725718556749) (lf 76971720179724) (lf 68725718556749) (lf 68725718556749)) (lf 17248952545)) (node (node (lf 88521223348365) (lf 963856087936303132) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559225) (lf 9298140910026889052236) (lf 12953559225) (lf 12953559225)) (node (lf 827461) (lf 828753596807315494) (lf 827461) (lf 827461)) (lf 3178821))) (node (node (node (lf 565253) (lf 10940022812) (lf 565253) (lf 565253)) (node (lf 57727112241161) (lf 981902372551442472) (lf 57727112241161) (lf 57727112241161)) (node (lf 112713499443340) (lf 860290894866645042) (lf 112713499443340) (lf 112713499443340)) (node (lf 1135041812513980596) (lf 101162049732664) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 3154255887) (lf 1116971880478474256) (lf 3154255887) (lf 3154255887)) (node (lf 7852236853) (lf 138552290541646) (lf 7852236853) (lf 7852236853)) (node (lf 48934106587207) (lf 6936723444023752441864) (lf 48934106587207) (lf 48934106587207)) (node (lf 1153060609606975676) (lf 13288210502) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 14429642899) (lf 981870486713860124) (lf 14429642899) (lf 14429642899)) (node (lf 138001260109979) (lf 9150593966940080570422) (lf 138001260109979) (lf 138001260109979)) (node (lf 1135030266232520908) (lf 801722102901522452) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3408145)) (node (node (lf 270359) (lf 12214255656) (lf 270359) (lf 270359)) (node (lf 11953868503918561476612) (lf 9298140911126400680014) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 13282160193960349040680) (lf 945847186716491814) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 12483584058) (lf 13355835527) (lf 13355835527)) (node (lf 1053944578863022218) (lf 102266661453876) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412365) (lf 14966784056) (lf 53331750412365) (lf 53331750412365)) (node (lf 2039929) (lf 882808886963765308) (lf 2039929) (lf 2039929))) (node (node (lf 10035389073414974177288) (lf 810727103401459728) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1098981675520925844) (lf 136354475212896) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1549304248486510676) (lf 103363220307976) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2105591) (lf 115454627168336) (lf 2105591) (lf 2105591))) (node (node (lf 101165808386184) (lf 136349911810076) (lf 101165808386184) (lf 101165808386184)) (node (lf 68723839311901) (lf 927847081992372288) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471084095537232) (lf 9002857866071852417044) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3178789)) (node (node (lf 1564827) (lf 918833285130780712) (lf 1564827) (lf 1564827)) (node (lf 15503909063) (lf 8265123247394833252438) (lf 15503909063) (lf 15503909063)) (node (lf 16175194343) (lf 93464394596394) (lf 16175194343) (lf 16175194343)) (lf 3277145))) (node (node (node (lf 1006739467) (lf 981890282822516800) (lf 1006739467) (lf 1006739467)) (node (lf 12886327440) (lf 136351656640566) (lf 12886327440) (lf 12886327440)) (node (lf 102158438002440724053245970) (lf 1004418178912763974) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 140754200461496) (lf 9002956967253887303740) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 10403094675) (lf 7600977371862391160848) (lf 10403094675) (lf 10403094675)) (node (lf 9076653868811560468630) (lf 864790090139303988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810525) (lf 6936777489418304241676) (lf 1810525) (lf 1810525)) (node (lf 8658067569) (lf 1098993765584797778) (lf 8658067569) (lf 8658067569))) (node (node (lf 33537050976269) (lf 9297996768450533867548) (lf 33537050976269) (lf 33537050976269)) (node (lf 1135011022429913244) (lf 8855446067257749012544) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 1876163) (lf 990873288056700948) (lf 1876163) (lf 1876163)) (lf 3162419)) (node (node (lf 12953329821) (lf 102260219002920) (lf 12953329821) (lf 12953329821)) (node (lf 99740291233317385788735498) (lf 1004418174752014344) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7852679251) (lf 103366038880306) (lf 7852679251) (lf 7852679251)) (lf 3178857)))) (node (node (node (node (lf 1335435) (lf 3375485) (lf 1335435) (lf 1335435)) (node (lf 127005875364007) (lf 113255335444520) (lf 127005875364007) (lf 127005875364007)) (node (lf 42336231399437) (lf 122605479329812) (lf 42336231399437) (lf 42336231399437)) (node (lf 112434676543674628493180980) (lf 103366441533496) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 112710479093899) (lf 9297861653864642740240) (lf 112710479093899) (lf 112710479093899)) (node (lf 8929061901273685835922) (lf 13690896460) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133264076869) (lf 14967079004) (lf 51133264076869) (lf 51133264076869)) (node (lf 14020102025499227619388) (lf 9002956971651933814852) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 12147990677) (lf 8855446040869469945872) (lf 12147990677) (lf 12147990677)) (node (lf 16711688377) (lf 9298167918430513791028) (lf 16711688377) (lf 16711688377)) (node (lf 105181121531399715726983244) (lf 990868890010189836) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (lf 3162371)) (node (node (lf 121508719763613) (lf 1134992876326518812) (lf 121508719763613) (lf 121508719763613)) (node (lf 17248559289) (lf 963883575726997582) (lf 17248559289) (lf 17248559289)) (node (lf 7986815079) (lf 9002839861568947552294) (lf 7986815079) (lf 7986815079)) (lf 3293509))) (node (node (node (lf 10000375941) (lf 89620667334684) (lf 10000375941) (lf 10000375941)) (node (lf 57728185999369) (lf 1008926169741606952) (lf 57728185999369) (lf 57728185999369)) (node (lf 1695823) (lf 1004413779524010034) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 115461069619256) (lf 8121147447) (lf 8121147447))) (node (node (lf 9731956871) (lf 105562780467216) (lf 9731956871) (lf 9731956871)) (node (lf 134702591025331) (lf 16107044948) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116164807) (lf 747672311913824264) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153060609204125884) (lf 13288407110) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 10134659209) (lf 95667980976156) (lf 10134659209) (lf 10134659209)) (node (lf 9224227824150620029082) (lf 8265006138411358617658) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266232406172) (lf 9002812830075578630164) (lf 1135030266232406172) (lf 1135030266232406172)) (lf 3178773)) (node (node (lf 221199) (lf 13825065000) (lf 221199) (lf 221199)) (node (lf 15369609413) (lf 981902372551442516) (lf 15369609413) (lf 15369609413)) (node (lf 7181262891) (lf 11140726822) (lf 7181262891) (lf 7181262891)) (lf 3211601))) (node (node (node (lf 7305658333200028598407) (lf 1335380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11745452199) (lf 12080283700) (lf 11745452199) (lf 11745452199)) (node (lf 53331750412305) (lf 1004418178241675324) (lf 53331750412305) (lf 53331750412305)) (node (lf 66527500640313) (lf 891816086218522684) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 9731956877) (lf 8855247882485865283600) (lf 9731956877) (lf 9731956877)) (node (lf 93696104730989123407855638) (lf 138555109113976) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104576584825608357357961242) (lf 1098953083654373384) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056439) (lf 120952453791824) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 7527082315773431414812) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472891) (lf 8855365002464456196160) (lf 139101174472891) (lf 139101174472891)) (node (lf 106390194929471083827036192) (lf 882786897804951572) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3326245)) (node (node (lf 1826967) (lf 981883680853491752) (lf 1826967) (lf 1826967)) (node (lf 13356277897) (lf 8855446079352376918102) (lf 13356277897) (lf 13356277897)) (node (lf 16040943791) (lf 120957688315946) (lf 16040943791) (lf 16040943791)) (lf 3391835))) (node (node (node (lf 10403029131) (lf 1008918477656555596) (lf 10403029131) (lf 10403029131)) (node (lf 131954281660560) (lf 12482936890) (lf 131954281660560) (lf 131954281660560)) (node (lf 133605361344659) (lf 14966931530) (lf 133605361344659) (lf 133605361344659)) (node (lf 8255135803) (lf 1098981670956761148) (lf 8255135803) (lf 8255135803))) (node (node (lf 14161207443) (lf 7896134284241535614992) (lf 14161207443) (lf 14161207443)) (node (lf 66524279136309) (lf 8855301945472603127860) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555816989) (lf 7305757406889440149516) (lf 53332555816989) (lf 53332555816989)) (node (lf 8658034785) (lf 852056) (lf 8658034785) (lf 8658034785))) (node (node (lf 85835946946058649289785356) (lf 8855301932278463594524) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516151) (lf 8265069198701746569292) (lf 516151) (lf 516151)) (node (lf 1892515) (lf 9003001981259928535060) (lf 1892515) (lf 1892515)) (lf 3424567)) (node (node (lf 1843361) (lf 1135009369000722472) (lf 1843361) (lf 1843361)) (node (lf 129207314784459) (lf 1004384090159480844) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846332147) (lf 97862441107506) (lf 16846332147) (lf 16846332147)) (lf 3342697))))) (node (node (node (node (node (lf 155655) (lf 3506545) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 1008911876090232872) (lf 1466531) (lf 1466531)) (node (lf 129206509461643) (lf 1004418175020449804) (lf 129206509461643) (lf 129206509461643)) (node (lf 16846315731) (lf 990889780731117618) (lf 16846315731) (lf 16846315731))) (node (node (lf 11476885643) (lf 119857706909780) (lf 11476885643) (lf 11476885643)) (node (lf 11289920815357093109778) (lf 138550948364346) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 8929206034056095482002) (lf 1826896) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16846315739) (lf 1098981670956892220) (lf 16846315739) (lf 16846315739))) (node (node (lf 1220629) (lf 981863889644453904) (lf 1220629) (lf 1220629)) (node (lf 66524816023605) (lf 9298077846437966217268) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 846753702739410956) (lf 68725718605853) (lf 68725718605853)) (node (lf 17249050873) (lf 134155183489116) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127663781805736230924) (lf 7896125283639350624284) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564847) (lf 1008918473160163404) (lf 1564847) (lf 1564847)) (node (lf 8929278100447367282850) (lf 6789203551122010554406) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935))) (node (node (node (lf 73733) (lf 3383707) (lf 73733) (lf 73733)) (node (lf 1035923583015338118) (lf 1135020364117164072) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458639373) (lf 1004400584578973734) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104933028021) (lf 9002893914660080746552) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 702640716170477700) (lf 864770297587630096) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4094074931) (lf 136353133035596) (lf 4094074931) (lf 4094074931)) (node (lf 64327403610133) (lf 5460866824533992112136) (lf 64327403610133) (lf 64327403610133)) (node (lf 139105067245757) (lf 120959433146436) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 5838659591) (lf 810733698323644444) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124558541550600218) (lf 9150449851752004452406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766861) (lf 7231871355800711905300) (lf 139103053766861) (lf 139103053766861)) (lf 3318163)) (node (node (lf 6936696433977169445004) (lf 8265123215508996046876) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 680003) (lf 1135020364117213262) (lf 680003) (lf 680003)) (node (lf 16040911015) (lf 8117414160427787976742) (lf 16040911015) (lf 16040911015)) (lf 3260743))) (node (node (node (lf 4764803079) (lf 105564055535656) (lf 4764803079) (lf 4764803079)) (node (lf 102816082649227) (lf 98967723868206) (lf 102816082649227) (lf 102816082649227)) (node (lf 113813078204559) (lf 14966734898) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130743) (lf 990893080071340088) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222791) (lf 131951059927056) (lf 11745222791) (lf 11745222791)) (node (lf 134702859493557) (lf 131955757547606) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108007568553853078) (lf 828737103596027912) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1007735) (lf 111057654382666) (lf 1007735) (lf 1007735))) (node (node (lf 12416360585) (lf 112160655638556) (lf 12416360585) (lf 12416360585)) (node (lf 35738222026781) (lf 8043744288718243676218) (lf 35738222026781) (lf 35738222026781)) (node (lf 778319) (lf 9002839851673342902292) (lf 778319) (lf 778319)) (lf 3391773)) (node (node (lf 1319067) (lf 16107044904) (lf 1319067) (lf 1319067)) (node (lf 12027736550504854511682) (lf 1008926169741606996) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15772246187) (lf 990883184466690086) (lf 15772246187) (lf 15772246187)) (lf 3424597))) (node (node (node (lf 9731907719) (lf 16107044931) (lf 9731907719) (lf 9731907719)) (node (lf 16040452239) (lf 136351522422836) (lf 16040452239) (lf 16040452239)) (node (lf 62128917192721) (lf 1004418178778546244) (lf 62128917192721) (lf 62128917192721)) (node (lf 136905775554745) (lf 103359999246396) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10805715081) (lf 9297996761853464100880) (lf 10805715081) (lf 10805715081)) (node (lf 135802102669479) (lf 837768492375031860) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 9127657480) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023647) (lf 852048) (lf 2023647) (lf 2023647))) (node (node (lf 12550627475) (lf 9297969746852769595420) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472885) (lf 1116998268757901376) (lf 139101174472885) (lf 139101174472885)) (node (lf 1153045214564941984) (lf 9932767252) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3162411)) (node (node (lf 4362346525) (lf 918834384642424872) (lf 4362346525) (lf 4362346525)) (node (lf 1622152) (lf 9298276029010826690656) (lf 1622152) (lf 1622152)) (node (lf 1974385) (lf 101167015591986) (lf 1974385) (lf 1974385)) (lf 3375457)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 160535408967684) (lf 112155823800360) (lf 160535408967684) (lf 160535408967684)) (node (lf 8634058123378647646346) (lf 14966423564) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 2007157) (lf 1098976173398753330) (lf 2007157) (lf 2007157))) (node (node (lf 1155085) (lf 1080987066810892384) (lf 1155085) (lf 1155085)) (node (lf 133603213615283) (lf 117660629778496) (lf 133603213615283) (lf 133603213615283)) (node (lf 48933972369429) (lf 14966997074) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846119099) (lf 107759119499332) (lf 16846119099) (lf 16846119099))) (node (node (lf 10182981059645553156114) (lf 1134986279256752144) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 12416639157) (lf 981883680853753908) (lf 12416639157) (lf 12416639157)) (node (lf 68725987057741) (lf 107761535320076) (lf 68725987057741) (lf 68725987057741)) (lf 17249018097)) (node (node (lf 103914386186381) (lf 7896134290838605381660) (lf 103914386186381) (lf 103914386186381)) (node (lf 96718788228421268288241696) (lf 8855401037858544992332) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 860261) (lf 9002812839971183280166) (lf 860261) (lf 860261)) (lf 3506497))) (node (node (node (lf 4630618117) (lf 927831143100301328) (lf 4630618117) (lf 4630618117)) (node (lf 2751782921) (lf 131948912214056) (lf 2751782921) (lf 2751782921)) (node (lf 121509793800333) (lf 1099000915765919782) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298276040563618513076) (lf 945857082321141816) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 918820095354028164) (lf 963849490866176016) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 3825639445) (lf 123159127523406) (lf 3825639445) (lf 3825639445)) (node (lf 64327135043605) (lf 6567707497755597504520) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224522429) (lf 134153572876356) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1499287) (lf 918820090991149084) (lf 1499287) (lf 1499287)) (node (lf 103916399583387) (lf 1008906378532257846) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890863261) (lf 9002758786880050085908) (lf 123709890863261) (lf 123709890863261)) (lf 3293453)) (node (node (lf 8117414155484147122316) (lf 9298275991627431346204) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1728707) (lf 9150548944137946316878) (lf 1728707) (lf 1728707)) (node (lf 1108016365720617126) (lf 882796792335859750) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3195211))) (node (node (node (lf 11208302727) (lf 11678277678) (lf 11208302727) (lf 11208302727)) (node (lf 837765199679471754) (lf 131953073193006) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770998050958) (lf 105015709204536) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577781943) (lf 134152767569976) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 7084360451406527102992) (lf 1187857) (lf 1187857)) (node (lf 1098981675520925874) (lf 136354072559706) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66526963769431) (lf 846751502105542664) (lf 66526963769431) (lf 66526963769431)) (node (lf 909407) (lf 13556842570) (lf 909407) (lf 909407))) (node (node (lf 101165808402580) (lf 119857237147676) (lf 101165808402580) (lf 101165808402580)) (node (lf 68723570860061) (lf 7896125303430559924288) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 8117414150532183326740) (lf 1827023) (lf 1827023)) (lf 3359007)) (node (node (lf 1826977) (lf 819754091852234792) (lf 1826977) (lf 1826977)) (node (lf 14430101703) (lf 1135030259721961556) (lf 14430101703) (lf 14430101703)) (node (lf 7584210991) (lf 1098969576328986662) (lf 7584210991) (lf 7584210991)) (lf 3178841))) (node (node (node (lf 1122437) (lf 864790095440904244) (lf 1122437) (lf 1122437)) (node (lf 16174817455) (lf 12214501430) (lf 16174817455) (lf 16174817455)) (node (lf 50033618231379) (lf 13154115652) (lf 50033618231379) (lf 50033618231379)) (node (lf 1153058410315284664) (lf 945859281747066940) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5570207763) (lf 8855301925681393827856) (lf 5570207763) (lf 5570207763)) (node (lf 9076653869361651925158) (lf 9297996781644673400884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029675162) (lf 747674509863337996) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445859000902036996286) (lf 14093582418) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14698373275) (lf 8264979100320919928860) (lf 14698373275) (lf 14698373275)) (node (lf 1135012671898730676) (lf 9150548936441364922432) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 1892581) (lf 945837292588253204) (lf 1892581) (lf 1892581)) (lf 3440943)) (node (node (lf 6510092321) (lf 1135007169977434152) (lf 6510092321) (lf 6510092321)) (node (lf 99740291233317385855918146) (lf 1004393985495842824) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13577380161132323209296) (lf 846774592386596914) (lf 13577380161132323209296) (lf 13577380161132323209296)) (lf 3490145)))) (node (node (node (node (lf 1204359) (lf 3539321) (lf 1204359) (lf 1204359)) (node (lf 10847144907794660253702) (lf 1080976068271767592) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 51132727140427) (lf 1004410478975811604) (lf 51132727140427) (lf 51132727140427)) (node (lf 68727329169461) (lf 846777890921480248) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 9887797112474035109892) (lf 6862891436130552741904) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 8929061901273753084066) (lf 136352327729216) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 64327135158341) (lf 1826904) (lf 64327135158341) (lf 64327135158341)) (node (lf 70926889558077) (lf 8117513256112264724548) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10537312403) (lf 9298122862643030704144) (lf 10537312403) (lf 10537312403)) (node (lf 12953526453) (lf 8265105214304626065460) (lf 12953526453) (lf 12953526453)) (node (lf 51132995575837) (lf 76972793921548) (lf 51132995575837) (lf 51132995575837)) (lf 17248952513)) (node (node (lf 121506840682645) (lf 981870486714220572) (lf 121506840682645) (lf 121506840682645)) (node (lf 12953559201) (lf 8855446073854818779212) (lf 12953559201) (lf 12953559201)) (node (lf 16443547845) (lf 8117396146029278461990) (lf 16443547845) (lf 16443547845)) (lf 3195205))) (node (node (node (lf 9463472261) (lf 10469531676) (lf 9463472261) (lf 9463472261)) (node (lf 3825541129) (lf 1008923970718318632) (lf 3825541129) (lf 3825541129)) (node (lf 120960038027404) (lf 1004406082942500914) (lf 120960038027404) (lf 120960038027404)) (node (lf 1135043461982748852) (lf 12348686392) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 5301739535) (lf 1134986279256391696) (lf 5301739535) (lf 5301739535)) (node (lf 7852171285) (lf 14362001492) (lf 7852171285) (lf 7852171285)) (node (lf 103367511432038939215151174) (lf 747672310303211528) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9445872513900345000124) (lf 990900775847395398) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12282159239) (lf 1008892084880736284) (lf 12282159239) (lf 12282159239)) (node (lf 138001260044443) (lf 9150666024534118629430) (lf 138001260044443) (lf 138001260044443)) (node (lf 1008927827197264028) (lf 801722103438393364) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3457297)) (node (node (lf 270351) (lf 12482723880) (lf 270351) (lf 270351)) (node (lf 11953940561512599404548) (lf 8855446074954330406990) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 13282196222757368004648) (lf 91265371340838) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3408207))) (node (node (node (lf 11208417415) (lf 12886237248) (lf 11208417415) (lf 11208417415)) (node (lf 1433647) (lf 105565196386356) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 1099000916973879352) (lf 62127843434573) (lf 62127843434573)) (node (lf 66528306077785) (lf 882808888037507132) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10035389081661512728588) (lf 7896017190651223769104) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 138553498501216) (lf 1499191) (lf 1499191)) (node (lf 1549304248956297302) (lf 9002857859474782650376) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 2105583) (lf 990907372917112912) (lf 2105583) (lf 2105583))) (node (node (lf 1269787) (lf 138548935098396) (lf 1269787) (lf 1269787)) (node (lf 68723570810909) (lf 7896134310629814681664) (lf 68723570810909) (lf 68723570810909)) (node (lf 106389051217826615441096736) (lf 7748515297854340235284) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (lf 3195173)) (node (node (lf 1826971) (lf 927840484519739432) (lf 1826971) (lf 1826971)) (node (lf 14430036103) (lf 8855419057754612645974) (lf 14430036103) (lf 14430036103)) (node (lf 16175194319) (lf 990885382684540970) (lf 16175194319) (lf 16175194319)) (lf 3293529))) (node (node (node (lf 5033271307) (lf 1008911880586788928) (lf 5033271307) (lf 5033271307)) (node (lf 16107700398) (lf 105565599039546) (lf 16107700398) (lf 16107700398)) (node (lf 133605361377491) (lf 13288333382) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 990895278289256508) (lf 2056315) (lf 2056315))) (node (node (lf 12013707411) (lf 8265060158517142978576) (lf 12013707411) (lf 12013707411)) (node (lf 1515577) (lf 7896071253637961613364) (lf 1515577) (lf 1515577)) (node (lf 53332555817045) (lf 801717704855011340) (lf 53332555817045) (lf 53332555817045)) (node (lf 8658067553) (lf 134154512400466) (lf 8658067553) (lf 8658067553))) (node (node (lf 51129237020685) (lf 7527136358968959959068) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898681500) (lf 9150593972437638709312) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 1876131) (lf 81370840498196) (lf 1876131) (lf 1876131)) (lf 3195187)) (node (node (lf 15100813469) (lf 981886979388424232) (lf 15100813469) (lf 15100813469)) (node (lf 120410416455883) (lf 9127583752) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 9002857882564526833714) (lf 7852679219) (lf 7852679219)) (lf 3211625)))) (node (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 127005338427527) (lf 963883575726948392) (lf 127005338427527) (lf 127005338427527)) (node (lf 51132458688525) (lf 990873288258060308) (lf 51132458688525) (lf 51132458688525)) (node (lf 139104933028083) (lf 9002857885863061717048) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 86321394720901) (lf 9664004112) (lf 86321394720901) (lf 86321394720901)) (node (lf 1482805) (lf 117661435084876) (lf 1482805) (lf 1482805)) (node (lf 64327672078421) (lf 852063) (lf 64327672078421) (lf 64327672078421)) (node (lf 114852675792889672658288700) (lf 990899676335767620) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12147925125) (lf 9150593946049359642640) (lf 12147925125) (lf 12147925125)) (node (lf 1116998273120780468) (lf 7084387493895012302902) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105180088500219139439820828) (lf 76972793987084) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (lf 3187075)) (node (node (lf 103914386137229) (lf 8043744272225569259548) (lf 103914386137229) (lf 103914386137229)) (node (lf 9445602264933595545760) (lf 981897974504915022) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7047274567) (lf 7231970444888118886438) (lf 7047274567) (lf 7047274567)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 981874339434151964) (lf 13221601413) (lf 13221601413)) (node (lf 10920940896786378440712) (lf 1080987063388209192) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 44535523139655) (lf 122607492530226) (lf 44535523139655) (lf 44535523139655)) (node (lf 7986667575) (lf 9002956965054864048184) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745239183) (lf 112159850332176) (lf 11745239183) (lf 11745239183)) (node (lf 103915996995733) (lf 16643981396) (lf 103915996995733) (lf 103915996995733)) (node (lf 118211661586583) (lf 91268592222216) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056891) (lf 1098987168515031110) (lf 1056891) (lf 1056891))) (node (node (lf 12416376981) (lf 98966515908636) (lf 12416376981) (lf 12416376981)) (node (lf 9224227824150619963546) (lf 8855301948771138011194) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1826911) (lf 6936804515414115024916) (lf 1826911) (lf 1826911)) (lf 3277077)) (node (node (lf 778267) (lf 688168) (lf 778267) (lf 778267)) (node (lf 13758931077) (lf 1008923970718318676) (lf 13758931077) (lf 13758931077)) (node (lf 16040943819) (lf 1098969576328790054) (lf 16040943819) (lf 16040943819)) (lf 3244369))) (node (node (node (lf 1122313) (lf 14362632278) (lf 1122313) (lf 1122313)) (node (lf 11745452175) (lf 117659824472116) (lf 11745452175) (lf 11745452175)) (node (lf 62127843434513) (lf 122608163684412) (lf 62127843434513) (lf 62127843434513)) (node (lf 113643749955258445950943320) (lf 891816087292264508) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 9731956873) (lf 9297969740255699828752) (lf 9731956873) (lf 9731956873)) (node (lf 93696104730989123407757334) (lf 7084369478396991160372) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357895706) (lf 74773770731528) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2056431) (lf 6980042832) (lf 2056431) (lf 2056431))) (node (node (lf 10537361555) (lf 810733700471226396) (lf 10537361555) (lf 10537361555)) (node (lf 103916399665309) (lf 9150512907644345892928) (lf 103916399665309) (lf 103916399665309)) (node (lf 141302345474209) (lf 107762072190996) (lf 141302345474209) (lf 141302345474209)) (lf 3162407)) (node (node (lf 1564815) (lf 1008905279020367912) (lf 1564815) (lf 1564815)) (node (lf 1622212) (lf 9150666042126304673878) (lf 1622212) (lf 1622212)) (node (lf 16040911055) (lf 1098971775352242218) (lf 16040911055) (lf 16040911055)) (lf 3490139))) (node (node (node (lf 11476770955) (lf 1080976071694614604) (lf 11476770955) (lf 11476770955)) (node (lf 16107700368) (lf 119859250413626) (lf 16107700368) (lf 16107700368)) (node (lf 1089990970954113218) (lf 122609640030288) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16980599027) (lf 990895279094595644) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013756563) (lf 8265069165716397735952) (lf 12013756563) (lf 12013756563)) (node (lf 35737953558569) (lf 9298023803242437673012) (lf 35737953558569) (lf 35737953558569)) (node (lf 51133398294605) (lf 7453331359479384997900) (lf 51133398294605) (lf 51133398294605)) (node (lf 8658034753) (lf 134148204068952) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127537679366701088780) (lf 9150449837458353291292) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516143) (lf 8855365009061525962828) (lf 516143) (lf 516143)) (node (lf 1990891) (lf 9932963860) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 15100813457) (lf 918839882200645672) (lf 15100813457) (lf 15100813457)) (node (lf 120410282221707) (lf 1004400582834143244) (lf 120410282221707) (lf 120410282221707)) (node (lf 16443662547) (lf 990889780731052082) (lf 16443662547) (lf 16443662547)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p27351 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x418e07c8f371fba3e92830c0330771417e7e683b88e831f943a08110a04b04c4812814c8efb204c3be505d828e0fa2406c61b07721e74406505b84be020c1295059809e016c1f2505780b616b41ed5055818e030c01043b987420ee2829c3850c8e04bc17850518a821c142ac48f588c223d2827d0350be54136826848d094e128c6ab504b868e412a826d04d0936125c6ac504d9ad612bc74a4483875e120a695d04d1b5e12bc695504d894e128c693504b8a1a407a824c131204d411e0ac8180836b1bf42a2904108de1f6c3ee882710421f9c3e58fc7036a12e2822c6fd09a21434816904383d21fcc0c0874d8f261d3280fc1ef203d41060ae867d08de137281fc1f9029540f6342833aa077092419d455d8a82157281cc4d1099a28da81bcd2b1b4a05d467750358baa174c2c35033870a04bc17650318a821bf47e3865f205f1fac408c813102140b62a081e90a1a1562815cd611d4a123c74e50298daa1b7435944838c16120a80dd01b12a9409e2a6864d07aa131a812c54d164e402432684c6a047355473a84991cb540860fe814e8907040c241501f8a821c142ac8f81072140761d685c70b0d406e54b83471509406601e8f408acb15240fe870b0ac93d3601f8f4c867b0e0c19e5017838e07440a543c388520f0a80ad003202707c40e881aaa02303e4242500fa00a4022806c29d0042091c0b5833ea0171b5c35c5009809e08a2803c54b0a9a11fa802c5ab0b4e1bba801c1f102954006564846f159d3ffe1d780f909053ff6342833c9eef1c247bb4ffb8e1a0e7a7fcc3af09051cae3f2872a9fef07e40a94ff5825e0bca7f9c38103f60d9c1cf4ff1816a096a7f7c1f306c614cc7f5433f87060cfa7f6c3830d0a0cfa7f5c16303593fa62e3808b04a93f9e37986130d3d3f962f085dd0b0d3f8e25a84d4876b0e841da45698e2a15a220dcd231a26106c6874fe18dba1b4c3394fdf8dea1a7a7eec13109893f6e1c185fd0c020d02393c3a50b7a1c9c122441f883e10747534fd9838e07440a6424580f209123cec7e50f393f5e0e381d102a53f560778031056e126c7a48fd39e8a04427e8c7e50e813f3e35886309f9b1e7c3a1c7870e853f2e2bc857b0d212c9e2d68b269f9304240c0421f8dc61b7c10f826a9f8f13442ac444f8a9203042274fc587021c64100839e9f871c642b34fc18e1a1ae27dfc4671f7b1c042e787ed1f77201440185ec9f731be41c74fb78a821c04233855a9f6b1d9c3aa4fb39f221c1c3774fb18e323ec2121c07904851dd640c87749f63152410085689f5f07e47d6c0c101d105562c98eae82a305440e481549f57040c24342dd86fa0b727d4c7290f2d3df61bc8f7c9f4f00a41db4fa58756015406583da9f470b845934fa18102102a7cfc16502c2102a47ac46708b623d27cec7890edb209c3b64f9b839a077c0744f998a82156c0bf8f978fd21d1e41087469f2b07ec7c9c13102a53e46340867f0b0d02c62df85e4815b02b400780b0844f080c1134f8f81021032593c203164d3e367488ec9083a34627c5c1bd01ad3e26341852b0d711af62a780cb0d793e1e040840e9f0b3a442138d189f0715040f78f7d0ab63e063c787ef8fe21fba7bfc37d05fe3df60f783929ef704bc0fd831302a53de633e815d06493dde2e986ee9eeb152c1c1868f0ddd3dce3058103053106c62fd85870c8618ca0d7c1af038e06c27b8c58f04193dbe2d1804907993db60fc80e880c308bc10580611ed71d5c394c81b0e513da601e819f02413d9e06782788ceb1a1437746718cea1b543384f658e121aca7b1c23b04153d8601b80e301553d7e15a820e9ebb07c40a74f5b814e06240ca81e29eb30cbc0f14f578bce09e27aac65102760bc27a9c59504153d460a1813d03c50eee2c88033095e0eea7a7c5830ae63d3621783c29e97126c07781129e93164c15b820e9e8f194409d84c49e8b1d6439fc7ff0e7d3d0e34184ee9e8301fc0534f3f8a9215a279ec145027e078a79dc68d06753ce603f825d04a53cde07a80f303c51af62f1844e88a7153c2f184528d771aec36986bc9e47081c1618f229e6b04bc187814a8f53153c22747638ec61f943d447ad90321eb23d0c3a907851c7e38f87a08fef0ea479a476790321d9a3e2c76b0f5d1e8e09881e28e4b1c943e247238e461fda3b5c7230f451c9e1f987270ed51d8640d87609e6b165c1e147b381ee0482393c7270f651de637d86628ebf20643af47698ef2203c3b44f3381f20482798c0db1e5f1fb439bc8050e6d3cb609a813900413cae09b813300413ca6096812b00413c9e341816509dd2c9e02d82289413152c1fb844e87230de41c84637857603dc14c46318c6e15cc31849ed94120c1c17c830513d928267938b2705f62822793c2fd0612279253fcf27068a29fc54084f714f93c9e5468a9109ee2a4a792c90d1212133c4824f2381ee180414c4f2183e204bc0a94f1f82c205942074f1d9c5a10747124f1b8db61b640c6819703c53c5e0e581d3035937a66f48f1b1e2d3c5678a82ad054637b267accf50556342a78dc2b1054637da6f4c2ad1bd13c6636d86d302c60cf278bcf171bd30ad41538de89e2f378c1558e1e9e2b37941538e149e27014c02b81e29e1b00fc7864f11807a0482787c48b093a35b2653c027006200b46534f0d88560f0a785c1ef071d) (q (ReplayFast.packedGroup 6 0x43f63858fc2a1f715c42bf8632a15b094c12785c7215943e60f881aaa1ef1f343f550f587a61142879c7090d7143c666c8231196d159627a8564a1df14b42b350ed8fba1fa2875c1f70a5e4302874c39103061d2c3c750e7816e035a872d0bd077141a63859068a1c7017c1f1432782b20c9a870c15f02c20082193c34f064d437e2ff8ffea1bb1cdc0e247b78fba1eda86dc8010bd943660b18feca1af165c31950d58daa1b7435c50d38c921bba1f6c3ed0ba21102302c6050ddd3fae0fa8feaa1a316dc867c7230ead43368338438a1971e3c3f7855ca19300bc04b50c78d1a0cfa850c35521413fd61a78ff4a18b144c861c6f7078d0c9e33d8326a1831c542b347a38a9a1e8a350c3910d4242fe405878aa157046c855508f8d060594847507783de41da835d06b0bd942f63ae879ea1773cbc2ae44df8cfa0fb426f50b98d1e13ca85bc63f025212ea7fac67b0a261bdc7fa50b588ce41da859c12f05e141d62e69074a16300f405450af872241f406b50ad82de13c23a6c74d104542ae08b8020a153072c0ec814ca14f013c11350a59fea0f1a7c5cf8b0305428e2ec85f2a1431be41c8509f8e2a3f0a84ec16509e1426e2e68440a13314bc84bc1f70ac542560e980e8a12719e426f50918476336a847c3f709e13ebe0388faea11b0fec046508b87ee1af2844c3f7210f05bc34784f08d870f3c22885f18dca131a2f5c5f10d8617aa842c1e721071c0c1c850818bf618ca83fc07101d141f639c878ea0d314c4834507b8e0a0e4283bc70520ee0e4283cc151025e0c7a83bcf81078d41d605b8440a0e71cdc06c5071810202ba837c1831f2e0f1a836c1ff0acd41ae403855ca0d307dc2b3506382b619e4820c46f09b940ee1e388078fde201a818c5d104b540ae06c873b0bdd4096392879aa01f19e426e500d83b2054a7fac6a11fe3202c3f44fc79efa3cbc06c4fc383fa3cfa7dcc43b086a0fdc29c4f31809601340f1480988ce3cc47be473b8e762022406c5d708a116462c8880c9f4f175c2f94f99879e131a7c2c0b701b13e0e37b85130ab13dfe081860b05353dde006801702413d7e1c390629eb7081c8064f49807a3d6a79cc203204906d631d81b49e171344818482b870a3fd2414c203201d209e0f48f9880c3009c0304825a09a40aa410c6fd1f8d207e1bc8f8290373e1477248198a864102409c3872075203e3408f768e4f01e439343c3875a0f0a402c37f1fe11fc62a48fc28fcb0de47dc43a187423e9a121c5bd04851f7e0188f488f27164c7af455b8e0a3dfa1fac2051e710e4e1bc839284b30dfc12c43a5874a0fd21e3c5410ab50e8e1d183c6879b0e8c1e642df86fa0b7a12dc37f04b50fce1d283f288eb0de4785438f86f20e3a1c6c37907190e2e1bc838a876f0e841db43b387420eca1d3c3a708e90f261d183c887970e8c1e54473874e11ca26dc54309b5137e2a184de8883151c22047918f261e423b9c7930ee51cee3c9873a8e971fc43a547bb8fe21eea3c3c7f10fbd1ce63f887388ebb1e1c3ae47318f0e1cc23ebc7e50fad1cbe3f2872e9007201440147b9900a1ee23b8c8050ee11d9640287648f8f204c3e347cd90261f32405c821103d1f7641087dc8f0320843c0474f904e1d3a390c8270e411f6e41387da8f93209c3e447b5904e1ed23bfc8270efd1dee413877a8fff1ffc40547e38ffe1f8a3eac7ff0fa91f8640787e08f7f203c3df47b1901e1ec23e8c81b0fa11ef640d87bc8e3b206438e47c190321f02368c82b0da11d4e41486d08e9f209436841c58ea60712390c74f0389002e390800a8e3b1c7400550678876103a82dc0410f410c961bd8324864f0dec19344dd8a86137225bc545096d12e62a284b88977151425d44438a8e110a1f8c3a507e10fbe1d283ee8ab315042ac45558a8215522abc5410aad3c3e2528f0ea0a3081482d503d83de414280ec38320793d0e2a58f428ad315242b44ffb87023fea805c6df2015402610190089e9b0ea47a64fdd8a9a3f72808c20520393ff61c18ffc9fdf028c7f74ff3875e40427dbc3171fe53e8e2d68fa29efb07b47db42458e0a3df210fc5bd0489031e063821e9f3f0eb47cf4fa1875a3e827d5c60b1f553e1e1d68f8687770e841dd4f7986f63de27c7c3ad1f1d3dbe1d18f6e9e9f00fc7a74f3b87063cea793c52b1e4d09ae1c3826a849f08141274253840a094a128c20504a13c361d68f0c89db152c2764411875a1042205c3ad081510261d684088c6f081c31b444d8a9e1132225c54f089511462a7845085df0e1417742f3870a0bca17ac38505e911fe1d7847e86830e0c1a0433b87060cea19cc383067108a61018228844b080c112422b840608aa12ac20504a90a5610382948533081c14c4487875e121a240c3af0901088e10182228993153426444c78a9a131a262c54d09890bb61c282ec85e30e14178429d840e0a7214bc207052d0a6e103829a87b70eac1ed440d875a1032207c3ad081d12161d784848983153426044c38a9a130a1cfc381073d28262eb8a0889e7152c27944ef8a9613ba278c54b09e13c7e1d68f1e8ac715242b145618a9215822b3c5490acd415e1d59056a0a70c548295007875e401a7f4c2051fd13d1e2a68f469ee7081c7b94f55870a3d52832c0410fed34be59383e48ea31d440e24d2b9a5634bc6e284a51b61) (ReplayFast.packedGroup 6 0x490e03f8252986730cc15182ad186d30ce62582a7186549065cf850b1769458e0229162a47f152c2a7842b1f4120260f68808a47b0a641a044d998fa1364647523b88ba2ad291cc5070a262f1a918c54d0a9e16842cf9230a46b10fc1e55233a466308a908c173242148ce01692329ec7163c7b15233a46a2fe4650823b0b1e082c3ad872b2466018a91bc58f041548d6650814718aa1b643738673192e197464386eb0db215242a785f300e2240a919c54d0a9e011c022923198f248be82b8c2ca45b068c2a4854b242548ae1ca82c506ed48a60f7870507263e0481e47318e620eda913c39504fd42ee22e80b703da42ec06c43e3878a0f8a912d20518cd488e07b829aa4430c8c10f521f8c0203dc161829aa38f16548e3521d885a3e821e5c0490b460f2a90dc6e10db215242a5842f0a6a14dc0d286b4890f15fc243499d8a92152c4ce8bc909fa2f3a90cc08b0b8e104290bc60105354856214907ea4271ac429c52118d2614e2907c015014d41fe2a5854f0816102400785710f413ea6194836c975b08bc7d44bab8d720b1c35948fd8a9a153c5d588fd175a41fc22e8912a41b07a440383c68fa31f443cb520b8dd61b642f9507f83c2073c83f4bdd8e02119c7be8807900e17ba47ec1e10a9a073c2a7845b08ce41fc47e4bab83c215242a681cf0a9e2eac5ee845f20fe2442904d0bf0d3d01968d08064a40f122c60392058a9a152c90150078bfe401a901c0f909013eae1d78faaa4030adc10646a38dee1a8a8ffc07104fd47f64ce899789f6265a8fdc68f02de0cfa350c6f90cf21a828fcc5410a16184441091f7a05e198a8fac3611ff947ce38786728ceb1c2433a51f18cba08cc2db5095838e42528f7c049042d47b62bf8254a3d71c3c33591e98dca17ca8f3c39506dd479632b84d2a3c71a0c27651e18af2089a8efc5c7081d4776867820aa3b714d40b2853ca3b3001c03151d7855634d28eac6850d69474e2cf85b6a3a30b8414c51cf8262130a8e6c6dd0daa472e31586b4a3930f6c02883e8a38f00d410751c381e20a9c14391c3041d44f6161913ca38b1bfc1c788170cc5470e3ba8754a3830b1c31850e983ce43a27e9c595006a0aa410780ed1fa546fe1a48a56902f1e4440b5197885a465a8dec6ff072546ee1aa8a86a37315c42bf862ca36f1e7c3a18110a36b004400d80aa80c30114030517d8dda1b6c8be47c58b3e16d21f9c7c507e546ce2ff8ff8a337466c10651b1856208328d7c65914cd46b6872820ca357009c1558f70a353433c2da51a7887e01dc8d2c5bd07e51e9e39287a6a347163c8688f709ed73dac03151a19ed6082a8cfc595006a4676107919b8eb61e741db472f80ee1d6c3978096a333167c1d1519789c23e1a8cacfd3041d464e0bb8998a323165c7a6518f869e29da8bec387070245f28c6c5ff0c59462e0188110a313040c305829ca3030e0c1c39180a30f0bfc49251858c020a5a577c34715dd259e0d08f1092b3256c4ac834912cd460e32b8a66a30301fc1274f45806204447a2820ca2ff17e407883a68c37186c3ff8758a2fb17cc13b517b8bfe3fca8bcc385070e45de0278222a2eb0dec33d874ea15f07ac85750bda17a082a8b9c47b099118163048604a2e32bc4467846315f545be6a082b71c7141b638a906ca2db07fc2b4516b83a213ca8b4c1310299459e042807b086911060f680b7088215728b2c0a303e606b28b1c0631ed608327d4c0450052018c7d483b4a2c305bc34784eea2471bdc891515f817602f401050ef82c2057c0368067004141f60fe870b21dd1fc683e8392840308043f8515d83fe3cfa873c1ed08ba439a8adc63f02520b7a3c1c77d0f0545662898a32a2af16541dc4ff19fe21a8a8aacf2b00420a2c178474990061d228a9c5070a062f3a676cced1c96196c7844ced8cae1974727417982f205ec6765151a2a22b4427e8956a2a313ec289894ea29f18ec331514d82be069a8a5c41b083e3b328a4c10101fa078a8a3d0b3025e0afc0a751458a1e1444284899ca287058c1af81a6a20b0e0c0b181e2a1eb03242eb90f497cb058c19f4bbb974a11744864bb988ba2d7a491c2530bb64412481c90317ca248c22e8bba9207240c233845f1771240e48f845b120545062f180cb08a14236062908ca23b04a488e478187221e043c550d986c6436283dc1ef20f5423e293908ea27f058c7fe513d8c0218ca89dc15b0a063f22856d11b02de42b419f50db83a6414419f4fbb8a361bd40f48461218a3eec8524f8b8e9e436a39cc1e50e721d2c7c55139812a079423190c5226f3cbc06b50dda1ba035a89ac037014d44be8978169052944be7b9912f052d44ce2e28254a2631e140c0512f8c1213ba220c4410f731ee43f6512d85da192c14d512b85063de2894c0f70529449e09d84c6a24b04c426351238ab244867f8869ea14b1bdc852511f82c606aa88ec63f05b9446e1ff816d09e1445e1fb9116a23304bc0a5805f01b1445e36986d7222b13c40e987a88f0b1d2c3c24fbb8fda1b247dd5113807a029a860c1311f313c5e0ad84dc8e631cc43cf4069835e3c5c0d6806901d107de0fb90c080d300e403490e0a22303042eb910f879e1142886c0391e620082885c3cf0895442673e8d4d095e3952883cff10ab144162e387a8a2071c542b05101964e0f9a87fc12f029d))) (q (q (ReplayFast.packedGroup 6 0xc3c14647e583ce0d543f28817263917962bd857f0bc90fb622a83ec85df0bbc49f834714a90bbe1a88345128504de17882ef026e089a995c16b04a54c9e36f86e505264c9c17a41818a320602994d27508694c8e37981e926453f260ac834b1f914c9e0e88340a64b080c10382eea6470d5c289861325c74b8c2ac53218dbe1b5c1b586b48ea7151483186790fba1d4a934c5df24d14c7e4a9835515b54c7637986110cc535c66b8848b1abd4c6e1ab8944a63305bc1b95317858a1ad21d7c207075e182c2c3486b90d221ac2c35315825e0c547fb428d851a42ca989c5ff0c654c461638fcea61f05940d4530d8c221a7a985c1e9113147de37e86150a1247da984c52709e14c1e30b810909614c1630a861314654c0e284850b15514b8e3f587e91022202c33186c71fcd2e6e26392e309811ede04182528e9b2e6c30a8b0689bf137c3db83ec83031a7c3a68180a603185c5335175a2ea1d1297fc6130c22276297ec35512a147de8fb8554a5f714cc35c452b8a56427297cc6fd0ab94bde00d801701994bd633d9122a5e70a247aa52f182760bd2944c3672395441e2a8846325111a8e88386a2a5df04a425c4ff18a2643141ab8ff0a087410c1e352ed88ce116c46052eb86b20a7416852e986ba0d9c14d52e78dee142c2ac52e58a260d5481e52e3826a1212394c28923e9002e394800aa5c313c427681691ff14b7e380855c85bf1df416f52dd8b3e468a032c02700c94b6e1e785e4a5b303fc0f14f1d9e3a33e296bc13b05e5083601a820ca5ab0d8c35c41b3806a06ca8f7c5a323dd4b4e07f832aa5a3079c1aa87e4a17b1f743c541b3a17a4a3a0c3c45b138906160c281b3030d472e36f86d723954b3e0ac810920894b3658588dd08ba2c6a965c32906e54b2645988ab258f116c45852c580ae08a2961c42f015d4ad603e92b4a5833dfc17a52bf86b644d295ec5270d652dd60b78340923b016c11349019202247422a88f896bb2d7422e8b74a5770e3c40b8664a573184c8fb855ca56f18f48bc432b86560a6a907c00d241d4ad60c780a6a19707bc86552b380fa063c05743cd8e3e0f32958c0f705314abe0d280aca07b40f47c08474a1971c148658474a55b196478052ab94ba2b043098abea553006c05352a788ba2ac2952d02f0ab93e3e2168f8e950f4a941a98345150d4a9653b834d15314a8e03f80aaa543185c30a8adca53f03ec14c529d806e02aa94dc1f3034d085616b8214a533272c492835513714a160848826a38717e48e151f98c924a128bcc6f323f1110622e8440a28f0c3c8a350ad8d1e42b20dac4cf036920a68bc8828a4df03fc9374c0589fa3012923c58f248d4a5e0719134a52b00b410550618b1a418233ac3830ce9454e27e915287db02e41f644df82ba137a85ac1ed2169418e281906290431504410528f8b2a4a3a8b9c64922e542860f390a0a18b07a4862529383fa3e4a409c68d102511d63828474a52303044064fb78e1a3eda793c54b1e4d4a3e01a83b69b67167c2d08db2a51b0dbc1bb816306814a2e01f842b20e14a26506845d14294a1e270840ea50b16142c18f2d00420f5c26352839e6e0482034c1f300d14a061fd80c50899449e3289126a4ff180415e8632a3f313448fc527d8c7a0b7293dc52503ed1ee61e387b9088549e60b284eea4ef07440e481a8a4eb16fc208405580aa078a939c2b3054e34da938c1f3017a078a8ebd1d705520adc70251d7a3ae35a2789d0051e2608a2937c1d703aa49b6302829a96c7133c5b14963868a0d1c4b1526b868a0d1c4b052698bb6161a2b3c52107ee445c2b381c7039613c4933c6df0f51207e382881ea4cb1804316525b8112138c207525780fe095292ac6d70dbe1aca922c7070cd548fe342828906c20cf40e882eca45f07d41cf4bdd8b9a2f72905c31b029d30be24784a7094a496c6394c0582b607a40c14b638dfa453a47ec7f30f22091226ccc97200e323c91784d9096a2d8c0839233241623f46024b63a45e48fc25a86d90a921534373854f184649545ce8bbf24162f04380845b145216c45e1867305ee207c5b18c2f06322c3291fd22f09b248fc24484b509ea15242a681cf03ae49144ca81a9020e48cc5df85531809491624484b50a92153493284fd177d48fe27a84d9200e15240e781d7180e48cc0bb810724aa06a49228c7e89b3495c8038c97245e464491f8c9d09b2323c932c54d0a9612d42448bbca4c712d48bf50198dc2075c19e90190681498615e8298a4bf0c4c0a7525d9452133c516525ba00e319a928c39523fd40660cf9018945f2874516845b145d47f68fe899897470e54928490b97462f2c22e890aa4b342f41dc5257a45e0f141ef521ba322486a922c55313313ed67da8242985f1b64373829f056e0acc15782a924ae30bc6328c57248a312292bcc97200e48bc92a9257096a323a92bc54d156d495664b84a7091e323c8038ca4a4a71ad429c4f63804e3d8a928c2e1063d493e0e781dd029948be9178c788217083c3ad8fd1021548be2a7854d245d49360cf9112a49715242a78bcd00e22eea088c0ef091e0442613c54d0a9e309a924c2a91875491e11d820c98eb051c6114c279876415c6134c298a9a153c614905718e949161708395248946ae11d91aa9ed7009c7b54bef846208ec5f751ad806a46b2922c66b063d) (ReplayFast.packedGroup 6 0x7ac1c8414b825e052a9cdc5ff08fd4e66300829ca37f29548df8a68a2970d9418b922e85bb1e343c4877d0efe452c16e53978dbe1b4c2f952c18276449c7a3891d25814e5626c8ca0822b07f4087c7111e7d000e08a8003021d4836380920c9f1b0d244954b3987563e324bcc97916720d3c5b05359925a282c1a789f096972d2c9ac52d983f2047487781a6836b13dc0da52d78dfa4b62923c027248d0a36325828c8a571a0c29551738ca24b5a48ec5ad123944fe09a917296530d8c89f474181de1d02590c5e30bae09da4f3c9e716522c845a84b2985fe0c2c5944b2186062c826cace41046236529c9c239045a370a7c6c5a50b0d344e6898f8ca72338d41188d92a71f38dc712842319f14e3637e8558a71705948b25389845a36ea9c3c2311b39365e6cb82311c8d41c601b9070a70b29bc1098a4ca0e310b4838537388c2115c4414e8d95362a8c22d8aa494f32a2453c89469a27344c20c84231d19344e68784151a254cfe6d582311d094c8672a928923354c5e6db82311dbd4b0e0a081e287c301c41f04d73904a4134252848b1ae54a2673c82311b49471e6d182311cd1469602791f4a337165401a919a830f061c4e350e59d0e08c46d64e579b3e08c472b4db19d5a08c46d84d279a4e08c46ae4b359e0a08c46e543e187c24dc47fb83e126e22cd40fc814c966b1b7c36b82c9262d27de0ad815913ed2c9659282ff06162cd2655ccab047608bc6e3503b8b4e08922f6c701207617b2836c2892039339e4dc89c9060226d24f3ca1913fe0c044f34cb999be08c465c4187830e26f265fccbf1b9a08bc6734cbf847608c465f4b2596ee0c0c5924d9980f246926b6c48f09423bca678c4a7093e12346b64ccda6e62a5265dca8d12960d1c53e4cab997608c46714ca9845e33c25d5cca9046232aa424cf29207d20ce8e38595006a43921f0c3e10dbe1b5c06e80e504e60fa41d4803f1092333431586272322211c3d0906d0d722eac0518361196620ca666c03f0dda1b7c37586d70d6a1acc21792b303c64c8436b86df0d6610bc99f85d702624aec1f34849807e0ea42ec86df0dae080c8fa8849108e00541b592c30d65188e185830314d50f8636f86d707d20f8435a91910d710f861f483a90dae45741f0836106d60d9c66686230c4e0b041639385196620cc9444ccd87d20f8436f86d71e9a1aca65ec58f1e1132ce6cc8cb3047208b465e4cb3996633326ccc2371b314e1637282030b4e3f9409b82249b3308ec1178d98a6f7163c2ca8eaaa5133f9413b51f58b4e089a8e5c5a704ca089a659c231196532d62d084bf8462468a1f0c62b0ae21bb436f86eb0dae472c94493210d66037407282770bc63e3c1f083bd007e4cfc95981e322ba0f9c29b92bb097e13ca1f0c6d70dbe18ac359928904ee178c07280dd23960d8499083e1196a4aec8b482c51f2532d637686eb002a005c02c933f03c6149c0b8461d8bea1872426c84d19a608c465a484d845e08ec6d4484b82de47d2030c58f00c1211e315884690931b7c36b86b52396211e3119034908b0d1c9bd48339092212c42684d11092212c4238833209621129c1c31b0cdd43c665b90f0a703271480f89b8996f08dc65b50f19b2608bc6634445888a43c265bc22d196d111611d822f1b7502c622280b0a6ff3ca40a94591806612bc2c853618c164d829bec2cd0d620b425d5c6df0dae2eaa9bdc15921d129e61a38a78a6f345242404aed8c762bb29b9d37312a54dde3818392836716540d9506b8e0241aa9bac1ef0e0a15747c0907aa6e70d1c541532ba03a4cac7fe53718392076407444b78c7612da5a5cb4b06920d544b74b4b96920d1c4d6497396960d241aa8972969726bc1a38b4aa5b7169496d478586963de43c2913aa5731bf495c52a58dfa133c9528b62a6df2394479536d83a207640468f28a4fb49f48a5c1bb064941be0f6906e883f1844268850b2245106e20d914b083e109c746506f812a1444837536b91e60d5c467404980920862472d36b11320d3c4725027a04e161a4c0c34b069a260244bc351068a225a96cc6ff25b14dae1a48355112d2ede22c8bb6902f205c8a75369856635a29b3ce350cae38e2718ce311dc6196476f53659a7e0aa46f1536383de157234dc80b0d354d860818484a6bf0474801534185124d0419e47b98dee1ee29aed35d06a60d5444a535d913a0d4446f51a1a342018a02ec3d300b9433e8678208a5b31bcc5bc432b8dda1bac37282f503c60cac37686eb01f64b629adc6ff071d4d664bd8b3d069e2de2702c2a71c094d5e6f682ab1cd94d5631986b2a57716941ed4b3f8c020a624bec96515fa2cfc1a5897c96670aac69d4aed8dfe4aea571c63b0c7a2cca4bac34506a20d4c4ba49718c762b8a4b2c97112ca0d1c576497186a20d144b8422b8dda1b7c37586d704554d462df840ca20f01f403d81e29157441c9a888aaa6a700fc0534f598dda1bac99d87b71eb14d4622a88a8a69f1704129534d850644729a5c511141d4d2604381e28457401411553478a1a40f28fbc4d123ed4d1626792e4a6870a248fa934183a20bc299fc00d002a02ba298c53120d94b8e30986fd25c54cf60f692b6a677170412853398c623c0299bc6df0dae1ad299ac511104d4cce40b8474a6630d4489d51c9a3920f7a997c345136d4cb607b8966851b)) (q (ReplayFast.packedGroup 6 0x1efc2ff85850b0615ec36d86d70da614fc28f87a909c610140f1828d1e5201bc96285450fa632fc51447d38f5e32546469065091e30823dfc043000a17fc36a8fdc88d711ac22847bd86021f92264c16f0766120c26447498f42344a272c16f09931a3c19e44bd863a07ec1cf447390461e441c840439f86010c1d6c5450a822b120efc6451f31010e0ef87bf03b200142a18541075a223444583cf0b1211cc02183de875b1efc0e58f3e83bf1efc3a487d90992139425e844b09c2100c32681df0a7e00148908541075a1ef42c4c59707bd0eb61d680130aee1e841ef43ad875a00143e985888a3b00146498421084a31a460485971e1913963a487bf0992147425ec6dd097a147a264c1df03b214fc37783cf0992139422547d98e920fdc88547d38b2e05f23e8c5770b0a18b23e7c8b108ca28fa3e1c5ff1fb91efe3a4910e8f7b0eb42ff84e10b0e158443e47af98de3254245849d191a138464d4799800a165c3b5cc7b082a31ba3a4c6e521811c9623b84c48d9f1b5c36a93c08d170c7413e404380861e82002c005193d1a1e0b480208bd31c1c9c14589a4d2112c228840303b24f2c2c3457583a2076493384f28adb45ac262451f83a6111c279451d898613040ec86e508a1135e9d9858689a70d5404a90e888e74f2c7cc86e50c92112c1fc858688d7076426443b382de42e21d2c367073d0e86343868b0b0d085e2eb87a882fb326c2108c6e81e7030422840e188463032039c25d1239010e01d83e6800b328c2c580050826010c0be8c6e8087325400284131946151c2a08043093e326c2178429181a31ec03987af0ed61ef41d04043800a104c65185470a8615041d987cf0fa61c7c3d687bf0fc246642358c77019e085c606803f085610bc63d8c9b01e6147c61881731e8100160218005194615142a0905b1842325432b84a709a61f3c3ec871f0eba466463b87a107ba008c5fb823b056e3dc2021cca30b1631bc0218c6f1946162c0708035204903862c580e118f610540be40e18b1603841f58c8d1936465c270857f1fe62ef461040f38a8e150c03c85bd0749001664f8ca301e60012234c5d707e31c3c2f943ef8e1e191433541c381023d82079c5730b12325432b83ef0f9e1f643ea871f0eba1fe48cc8c7707e230840e18027047646ac07985b7188a314c2d0863705c230aa1f8c2b7248e070a1f7c6570a8a150426b43b38a8a15048f243a1a33211ac63b821781a2070e1ee8bf681e708e48d84005800a31ba014c081015500166518589000a00a464d80e1884205f2014c005194616240148043884605f2014c005194615dc2ba85710b1214fc60681c3092e40942398023005200cc3e187250ed61e6c8cc83b3082610546108c7717d22fdc63d81a1008602047c7802101e603820e1cca3000a13d42b881c3082a465a0e1c58902fb32542a285410946195c1d987d109a501ce2a3854327bd00166518073074205f45fb84f50f2a1eb43af8589005240942b886cf0a8e150c0e186c527ce1e6423480d1181a465c2f483f107de200400280790ada1db4618825907ea30ac1178216874316245fb8029074240949f3417d97ee05f425184a9192505f62c48029204a1e6c3f186cf0a8606fc0dc86c50a8231849f38c9b0f3211a428e851f01a21a640be87490bd131863cd87e30b1200a481285430a824f9c64d879908d20adc28e80cf0bce466c34c823718c2489c6294bbd895e2ef2039c07319452ef62a385430a8a2e7c5de83cf07bd0f2612b827880e7162401a902527ce4a3c3ca879f0f5a1d7438f8c8d008601cc3ef8c2080e72fa42bb85750a8e150c29f803901f2008403983f127d231ea021c5470a8a010c02883c918ed4fa604480851ea14f9e21093e6a04b125c81253e7884610549f350258772409423953e78ae2465e64d8c0d18f6465c64644738a8615142fa847281c300dc7c384470102138c0f180e101514f960408020a7c71f043e753e180f602043d44a0d8a8e151450683cf142146662a3854523314f7e03b83f0a7bb03e4010502787520ef481347998a8e1504947879908d511a62a3854108d14f6e2fc8284a7b3019c7fb53d78eba3d8a9ead2df21ee12ea9e9c701078d2c26233845f16114f4630f862524d14f3e1c286470ddd477e04591dea79b07f42b145b38ff216ca9e5c64d098d44ce1989132a263181414b432782b244c419353018c224c02301c6070c061bba9e4c6490dde181c2644b0197162c043098b8888d34a3c3cc84688f0b0a0c3c247998f7e1e62890c5fd0bf61bba40bc1eb0dfe205c1c950318d0a0d022aac6f70a16185c33d91210aa9314605c9030989f314462781e2a78f17441098804a78b1d1c3c5838aa77f190c3208586a77b1c4c18c93bc9c7707ac9df4e239c76391424b8e22a7870c5441553c1879e3e640ec8450a77f1fc406c53bd86ca48ba5cdc6830cfe1b74922862517360f547c853b58e024ed29ddc7070d654ee61e791408cbf1bec23393b50fd61fb440888030cbe4ede36685eea76b07b4233855ca767007420753b18bae4ebe38485f2a75b187c92253ab8c8a131a9d4c35f17c94e9e3888560a74316a437753558ae215fc9aa5305a60a4e829d2cfd903514e8e08d8117070e41540f1816121554d563409354a743299c518861714894e7e101826a96770d341a98b3aa73b) (ReplayFast.packedGroup 6 0x2142e44bd78dca1b5c3394407818a101a5eac61f0c4a161a5e0c03524b12c6e58d846311b92ef69568efc976b07c49d1814e976744245d98d49094635525d9c4a5094e396a5d8c387018602240f14b4186ae2d0251cc4d1099628e25d4c70d23a92e7e710848d1c4d2e4e6b0849f1ab52e3e5c78d790946360a5c7c4a5095e3c025c6c5c506792e1e39185e88b5316a432283da9707108c01783b697030f6c2bc841096f735742538eac96db49941664a2188b2288223dc3ab07aa04d4262847b0b0d2dae453830111451d062478740880f101c3d44b598b2a46b25abc5d725752d3e0608216969b04c45a3c64509892cc6299843a965707b497c42a5825e4b12003c5f7054a001a580d05f000528d632892f081e70f3c0794a2983f6052a3c1c34d050644ac3c1911c941b16848f846a38d46415a4d1c08b0b8e094a4cfc603090926462cb8634931f1384242498d85560ad415b8d30930f261c15482b31bed261e6aa82a71a79261614f9304837f11bc36481be9307191c9e1496d8a1a207a4acc3472109060e0ac834f030512f638984bc922f1c341b492fa922715c42bf8634920b06ac8c881a6911b25644ba898112d9208e01991b6903b0a0c6f148078a9a434a400c60505391fe66f48a6687eb098c11341b780724f7206dc25d23c20fd206ac0d5036e036a3f2c6f902b6141c87447e387fa4b823f0c4f504011f663428fc08fa7118c83747cb8ade15ec31a451f869a147a3dfc24f01064d223d7c30b04891e6638093b508ce201a3bdd2ff13c11d3658093010e9908fe2d8823e884b1094687476b81e24f6a104c58f04111c4675584231dcd1b2e3e882ce8d8b3974733843f1cc51b06102939e8d473d1c593469da24e24748b946878c8e0bc22fdd0e1034d17a62d085b48bc30e0c1c282bb0529160e1d8881b08461084691456d80724a0c0c68f508acf159c6bc8ea309323bba2b3cd71094a123c74d45638c4e17a22afc9851716144c5c340078b420b6411985b70fea1d7c3ba8219000e0a122a3c461155d14fe22f8aae8a5f119c510452d891e2e72292c6f70d45148e215803f0151147e17e82830cf61bcc309851f103a1a7228fc77b0efe49f226ec51303d2448a1d2d3b51f024dda18cc501103106fe2818f1683730d747fe41818d821afc23784b909ba05f63ee87ca821f0c641d240e1870e1784377404385960b1c0a7400582fa0014070810f0302148402141818a46165c2b18561038e1c448c68566808705f408785250a46001407085971f62010c365854703721b142a2818116ae263c3d7858283030014070859702fa043c3d0800f00861a1c79f855f0daa1b4c2bf85ff081a15b2087c17d21fa038400285970a7e150c2a3804302fa15145d4810f0f4200ec83283ad0a75043e29681fd1e7e043c36a87c30c5903860be8fb10086001430786cb0a8e150c0df81b90d8a151428f8ba916b214fc27a85fb176a07f40878bb3173e0384297899106aa0604235810705ee04c481040e18086151c2a180e08bf705f402185470a8614b4070cb7b0ed63e84070453fa79a05f228fc17d03fa147c00285fb02fa148c7d880430c1e1b2c2a381b90d8a158c08784f50a421e645a68b830a7e2e023ccc57100861e647c780e08a3f17ec0be85250086151c34385630a42263428f89828d0f07f40be45fb82fa14942918fb100860014365854703721b142a286870bf62d5c3d7898e8a4b149484b47af97622e74307851906aa04543188baf051a11ac1808b2a8bf700142fd87c28d0f05f4002858383fa157a291c70b0a4615822b3c4ef0da615822afcf3f0ac6043c355862c81c30384637451d82da1a1a269c03727c9113e3229124875b04c41c8c1f1029905f602185470a822aba021c0430d9e0eb4269856700861c6438587110722001430786cb03721b142a2851d089e05f45a78b93279a13d4292862d130e165c29fc35508d60f7c1858a0c82fb1474269856700861c2c38a87110722001431685970f321ebc0be84e10a8a2f041f480710abd113e28e84d30ace010c38a87110dae00142a28bdf1722119448a81ff089e158c27087d31785147e3d7879889a7010c2a185450a82134c3678bd489a7134c2a280430e2a150c28e8bd7193e16c451a451d8d9e010a269c0430d9e150c2a2854117aa1c445ec440583fe158a1c8c043080a1c6438587110722001430086d50c1e1b2c2a181b90d8a15143df8bdb16d62f649e684f509a611ac17b830121662cc2269c5430a8a0d0c1aa8349133e3c645a3446b8d3e42fc9ad44058a820e442a180430daa1b5c00285ff0a8a2f541e7846a872300142ff80430dae1b4c36a85450a82134c1fb839109de49e40e884050a3e131428e8bbf1342145c645848f0916307c8328c6c8a3f101402186d30dae00142ff84d307ee0e4427781d308a215142a083cf1719101602186d3000a17fc1c884ef038e158a1c8c043000a1aac36986d70bfe134c1fb87bf07221012269c44b0a3e1ea2202c5450a822efc2ff91db0fa613ca1c8c7bf0086001435584f50bfe1b5c0df86c50a8a1c5438c85670a4a10142258451018214fc1c88b6d171e268c26989128723001430786cb03721b142a2855f130e2d3c1aa8391217e3f7a2afc0050a8a11943e989048a7f245c5f08465172510162b38043000a1aac38886310abe)))) (q (q (q (ReplayFast.packedGroup 6 0x80c63746cb897a1b2a317c7030b0a081c2bb820310da07ec25e86cb073e21a431788510626184c42982131b1e0a9c6d6484183f63fea41fd3931b291b2e10383171f6e1b2a41dc85110aa0d2c41a474990a221b41a688548e330c3c103820320651c0e421871910c620ec3a48203040a213c38185d904d602cc0f6883f0e0a210440f83c7196e1fb402f9072908317649d7886d0a16217241fc84f0e0609bc42b483b909e20ec3814749909e1c0c3a4883b84e220b241cc4d125cd20c61b58d308e93213c38c92670e92218a417d03106d91d2622e885a8e071c0c3a48719109e499c417887d10f6116c43f482f8e32213c933882f110a1154447482f8e32213c93393728e93213c2c09267003a1c0c20685770406004c417844501c61d2442c482f905e20c4101939104064e22418c20304724e42417c865107e09fa381c703107221944178831107620fe1038203088a051c18b831d107e16c47008d650552214241fc5850aee16042be886a9077161410385770b02080c2be84bd20664e44435830310a520c63818865105e20e41ca883a905f1c644279267107e20bc418483f8e32213c933846708be220a41dc719109e499c2c28577003a1604101857d002643c402f882d10b6218c05b870103da036471387330e6e21ac3da87ed21363df41f584f5086e19c47f080a7122e0d9431a48398e0609fa417c45b105d1c0e381883b10ca213c136883f0e32499c41c885b10ae20d4436886308b6144c83b4839909e02fc36086eb070e20e241fc34325ca14a49c54839814607cc2948838907b366c1188e4a90771c0c293884f017e1b041f091230dbe1bac36b826d070e1ae41b680a303e620e60b28c6d01d11c0e427826d0e32080c93e808f01c6028c3818cab1072222c4448840907320e441f84f7107920e627e850d110d1c0e42792e5017e1b0438c84f50a720f8441c88650e32213c933870310de41ec83b878f08b61d2c41d8c05110121be44592f9108120e638c884f24ce21c443c883910ea21dc439886f08b6056c3809284a4fb213c05f8f6d109e09b48ff48898a06222238cc84f24fa1c6297cc15b21d14b961a192e510ae4bc641a834710a932a60f593768e333f0c427871919514b96103820506720cec0e986df0d8132a6654827ea5b33ec413f52ad8a421042654c203040a176413581cb0ad12eae6548baaa54f0d249ce527d817e1b0436b915ca4cf032c2f186c082fb05f440c40638c7e018a92ece83055637c292cc7912141491e230851120ed4836103811d06ca0b3266bcdad045e335a891c16f2245482e2ee826aa4130c7418b8630a3e30ea40fc811b2156457c04c80e89ae31b7436a83591ae20cf28f2c291068147861d480e325b147562f19350a3630da47e048af916a22bc26788b0a35b0cf419c85c52485413e1d4870f209d46ae81c925ca33316842c782310b6d4136588846711a93ab62338461117d35ce32185ae904b41344128d731d59465e37c9209071938ee3828e3aa2e70d4c4c5516b8a26207a74bc4a3091a3a5a74ec49f093a122474e4be38a0614642868be295ff0d3c57f513783d2079c0f288eca247081c102868f0681447e06580c104e944763678fa6a21f0c7413b510b863a09fa884c509103d41be387866a91fb1c1447e47bb8c7e41ba0aac59502a90fb63dd83ec8f031e047bc50ed8e261c3c13d50d3868641ea85fc46f0961156637b8558a1730d6c917509783f60c4c386835d073d424e2859228837712e40dd900ea10b18f41808662992719ec0f78c9280c741bc0be83188017002c031506f88de4bba744c4551d1123f647e9362a0bf173c9065047a666453a815c30b25c940961af911ea0430d3c8234fdf8da60e7a34dc69b0fd1356e9748ffa9aaf3c3c6ad848f1d2d2e7e2448d568fcb0d543f245f9973e128c2458e3e843f17e410f4f9983e2069c7c7c1d1029d0e9e7f184b501e217e49f183a69f031be471d4f7f9cea122c72d4f19891e129472947778cf21be434f476183ae1bba106c59504190a1e165837680930b643b587770ec2012210fc0f106460a1c3b4821e9e2f058c19c4aef856a0acc6bd497595de25d2777cfb10a71168e1178dc28093168c0244ead9af612647784e9b8dba1ad2744c4f909bd398e0f680d69cbb07b489b83c6931b144c0f486f70996418c8768558930f26344c34e27816e117c2e685b120550b9e17382289c4307b42f64df786d212f2654c23b1951378e1ae84bc9ae3071c1cf480983ea0da47fd471d9fea4312238c71d024a11c425c43ab812a20221d4c3a907560f7a69eceed1d3e125c77d4d378bae112a229c0cb08a534c60f8811d03551a1e14486869a47485c7bf80ff1e85181e303847e9a1f07d41b281aa99470c5487f4c9f83e24412577c355111925d6446897515dd326e0f8930e931314644c44c9582ba424a649c349083d323671c82ad1cd9322e098920a98f7354c15b8e8898ef18a43384c6f862640ca636cf51035131a60f484fd2085318628981e92149314e0448410988b143c2848a3298634b944484bc18b2a2f02615cd7b055634da610c2b1055a39f2306c6d30c19307e3838672981b138429c45998c521662604c6bd0d4528fe46392a715a5288e511845d147d2fde51a81031e8d2fa615784a516b12f86383863497b704d45a34bd98106) (ReplayFast.packedGroup 6 0x3f1a431c45f258d0cde26091270c920a620b8c3a1066e05c2430c6830d6919b637286d70cd916ee08b91f08b73026c074456b8b7615ac2dc485f8b4a4e823b1c76323dd05f60be87ba87530ea45da485d87522f520dbc3a9036d134e1d484d287430ea41d0451d875214722fdc3a90bf5216e1d490e090b30ea45cd485787524efa42ac3a92745214e1d493d090a30ea49bf484987522122423c3a9108d20ee1d4936c905b0ea49344069875201a2402c3a921dd1dce1d4915e8ea70ea48aa474b875242aa38cc3a91fc91bd61d4910c8da30ea481a46cf87523d6a350c3a91f6506c61d481b08b0f0ea47c8458187523caa2bbc3a91e5115161d48f2c80430ea401043618752161a087c6cf1f8503ce01891948027004c07988688027004c416857702ba1c0c12b827506ca20d40f2836710da09e438c8303213e218c95b885c81e7004c416857702ba1c0c12b827506ca20d40f2835910aa056405a8397072a0e6413c871910ee0dfc1c5885f0a8a04a40e28771100a172c1f840138aee1c6443b917d02ba0d0c381837f06c2215400982f706060bfc434885703f220ec087839904e620d443688650cf6173c37a80f30716217c2a2863f0da21dcc628885b22ba160443186e51f7621641fb80c08b03057433782cb00e205421c5c64519160b2c33740f390da219437a87030b9e20d412b85850b02218434880f310be1534322844f25b61bba079c70306fe18fc3a9885c8027004c0ae887704060e546cd401390ee15dc1b0871902ba0d0c381825704ee215c0098883106a0f840f3838b0f1a1e243be876d22b6314442f80f310b50d860ae834306be0d848918359106a21b443086a110ad15de38c815d06861c0c12b885105f615dc13b827510ae004c1b688352246079c430838b0e961e3a2bbc71910a20bec43b815d0b0a081c2bb8203072a361c14182ab10aa36741ae86348e33081c10188530e3221ea444cbd707e1220e0ae801304e60dca43bc8771105221e1188ee6910b185c285869e91071c0c10982070406214c43dd03310a205741a1870304ae0bdc1ca831504ee09d442b886900261bfc1b68835071a448c3c788610e971d2c05c885c90ef1c0c10987198e32214a43ac3e1275d007e00f843490e719148f9476183aa1d82438c6f9254d21ae24f8e96909f0e244ba43a583de0e9241dc31724191e4e0b391e48d0f00d47a9431186221a1a3a4c68326111b2e01687928c5f0c4c51445e1825a4f62087c713021d148e04085228bb719049d645d186c241b2203c5db080d150e07b85e0800b001464245318752095c381905489af07a482143c98b823d6216fc6f71fe10b6e2538d6c84b70d144c0405d8192017205cc1e72661007e21d85290821004e00f83a902ba16142bb85810afa004c43190eb03ee49ec42c81a50f42135a00fc15d0686007c12d907b0171096e3818207040628d442982130f121db4628911110b5007e00f815d06861c0c42f8853042604a431f80b920f60bfc16f878c803f007c05cc27310ad007e2a8801f02ba0d0c83d878f0fde150c0f7886d25ce217200fc15d06861c0c2c28207003e00742c0820306d20f2429893b110ae218c42d81ef20f61c142e880b90f1e096c3f7821310a628d42a1901f0aba13d422a82db10b1150e1038203146a217c43185850aee16042be84cf10d50b6e05182db086d0f260ae836910f50b6e438841082bb18bc36593b10c5e20ec2c0815d003a1034295884f0e06216442d88611d1221da0aec6cb109e0f2441d862f0e060dfc10382030a661d2443990d50a86057443a882d016a07b4441808f110a216c2e8845d21ce437439981230eda1dfc17a88051ef20b6c42948858d964ec431748838c5e20ec36587091f1200742c088831f4e1042441c62f107614cc21b48758c5e1b2c384883b1f1214cc00e85812762028c208843690e33fe479346cb90ea21c442783c90e06081c10188430426362414186cb10a10f261e4883b1106216405183c9107618bc441888510b1220e41d862f110641a4431846108aa21949d8885a910b14cc8b280712129220e10382050c5e407442a88830646380a441c2051bb1220620981af035a3c7c20d90650d75030606087a890ff118c88447498c5e1c2441d8f8910c10f2638183c90e9121de834886290e720ec87588628793210c41d862f07921c2442784bd10e21c0c1098585040e15dc101914b10a20a0c15a86331b1d213e3178207040a407442a44d789ae344a41dc62f21fa20ea12dd07b1f3a096a41dc84f040e0814317901d10764bc47db8856909f218c41a81e9110221fc3818873040e080c51a885f10ee213c43a487784e6215c421822d046221dc43484cf15d9220643f8703110221ce439885291031c0c12b884f04e921fe1018daa87930f24381487d871209da40ec34505f22072435c98310d51ec63d88d9890f71c0c3a4c25704e918be3a4862f0e06095c42b886d108621541a48275040601c44264879825e0bd243bc7030406084c4c1885290eb1c0c12b82768e9321b410382050672058c41a862f0e920d5442b48738426210a3a4c207040a0ce40b191230c5e215c43088350d43141c0f386a08c5f081c10288430e920cec369862e8e931c0c43888430426081c10188550d961d2442882831b1121c6427885290df07241cf484f840e)) (q (ReplayFast.packedGroup 6 0x48cc60146198b264a3c3cd87ff0c32195c650441795a226744cb8499082e31246208bcb1872309c2468bac96c71ff416e8c9d0346041c20b829f0082486c09080f724662ffa537c7fd05ba32740ee81cf133a05340d18ad1132e126420b829f0a9a153c1e283e3242a010409080f7189231046ce8a6f091a2e72568c417053e0b7464e8c4316c6307407b89672466302a4cecad1028e308c5b184990db21b9c335899d15712d8e24c82b71931267636c84990dce19ac6c787fd15a20a7c4ce8ba31859126624c87fd05ba3274916924e8933126463887fd05ba327465093950462163c91886b1245a401c20b829f1f9e165c1ee86550c6a16dc30087f51882310c5b1871f161d12669ca8ca104622fac8038bed191212645e04bed87624e54650823117d630bc5e04beb8ffa0b7464e922d18451ff656887fd18c60acc63a47fd882e0a7c16e8c9d0ffa2fcc5f882b317da03dc4b3923317d51ff63fe8417053e0b7464e8bfb2466308c621932d18152fee1598c5e8ffb32845fd9395046a48c42c78c010b6e4f5c3fe4c01846a15242a691aa97f72fec63282b3082e312461280f7053e0b7464e923312ce30425fdc2b5082e30dc15b8c1501ee0a7c16e8c9d2466259c600499788da401c902899696df01040904ad196de315220bc2a705520a045688c2305ba32749168b6f082e0aac62b4417a4660b7464e922d0502105c16e8c9d007a068c14f86e103ae0e541b68341203201fc07180af085e0fa2568cad116de312c60a8c5f05ba32749028c5d0a92152c9199395180246440d08c590a6e122c2098147175a2fca55cc5490a9a2ae48d58a39947229025b7cb6f05ee07740e786e717f608441798c1897f74e545b7cc3b06120c1417b829f0db21b9c6198c3d01ee2fec01c8c130cde0b7464e86d90a9215340e7812103460e7c5b38b6f09962dda5fdcc3b056208dc5fd4c3b987630cc61e80f7053e0ac41568c6505ba32740d185490a9614dc0908413008206cc6394c3d85460ac46244c3b8a9a153c17b86e703ba30f41799057053e0ab461d82dd193a401c2a686b118be316c62e84b5138130f617b81dd039e306660c814e98771b6437386730c6130ce15782b11849306e01c812098330bdc16e8c9d1e4648b46194c1385623262603d05904511e9e25a8b0f0f4e45fa568cad118ca0a9c6244bef86d209fa5e5cbfb05562fc2243c48708212e562bc90a696c7492460c4b0180662c02089c03302263f341da4b0f896a3dba568c2ab056a30da4cbc54b0a9a304c7d58d951835208e2a6854b188e3eac64743bb90460eea16ec2dd132e4e544cec231194113f60ee81cf02a50b764ce82dd0a92152c27e4ac397962e8255cc5490a9a46ac5184aada52e10da4cac999132a133c4cd4a2b84222fba27ec931145a13f4515499d933a122464b4a6f987a30fc21f8c3a933b265c8038c8e932f265c27a86e10db21aca4cbc2dd14de265c4ce4a6f8a92152c5f18a6f09ee14044d64a6f8a9615245f189a90a16269a4cbc2dd0a92152c5378997133129be2a4854b2471257e5888b0f09fa257a48dc45d16a912fe01884be8dd701ac010438f81d209fa16ec38f05ba29bc28086eb09ea1b8436c854915ae246c359900718361284644438f8dd60e3c083819f240a246c9198c0694df2e54375c2dd071e152c28584f714de298455686eb15a20da45484aad8a9a152c5614a6f86d62e2a375c2dd09961c1427b838f0686152c3758acf0c2a0c1c82346eb8a96153c55686eb14de432c22d83f1159929be2a5830513850b762a58ab91c4e0b745604781899e2f4a16ec38f06860da4546854d156e0dac52e854915761c141b18a7d0cfa07bc16e8a6f03ba1b9c5b182f105021e025b1c54d156e2974382867d03de0b7453782f708ea1e343c488110efe3de418a8abf05562d8a713c54909f62aea6cecc41096a30ea20bcc1105562ffa1c7c54b071e105c5c58ba7958213ec55c4b8b8a1613dc5684417882e246e2a4854d0a962b14565846f1575105e20b84f5039e075c0d5920518fd105e1c784f503ae105c8b2854912362e545c58aba972b15242a58aca971715242808ad69237153c48d84f709f62e9c22e890e9237152c2a7890708ba4902483c9070a16246a1c7c4f50dc21b6435c42dd8c7e0be414182dd071d105e2a484171546152c20b8a9d09ee2a82509ca1b09f6284a5c2cb850a1613dc5ca4b85971613ec5c24d95856e3242609cd8f184a0aac6094d8f856e0aa462444179b1e31f420b8c869b1f152c2a78fa120fe31c42138c0e9b13134481646b7890a17fc33f86b69b0f0bcc17a830f053535c6287881e9adb18fc9774d31869240f2437c30d1ae24d0417886d310dd2cce15b8b329a27021c0a492c29797117422f8bca99f718a4310836099e706647a04cb7a27a260c7914c8b853a0a6416091fa990b0a7414c82b923f50cde19b8135098531be0b7868f23f60cf44d18f7307653016231850f20ed2f5667d82ab19e52ed634192bc973719143374aed9ed63d8a2f7c7010bdd21a62838868946b004c4214a298aee053202ac05900a91ce604a8738940b05bc347916109060cf24c0c85b035125d620785c30d71223e80f8a04911703240104883861e43fa43dc1ed083d21de0f881d1034e21b604c809f0aed21a60ad900f217a4b42432c46703da) (ReplayFast.packedGroup 6 0x14c11443e186e60f841b6409f84ae1c0c0c7809f18fd326664c8d449b3b1c1c3ac4d95861e42ca6c7c54b0451201e0f481e511610cde7b983368c9b201c32683609a7f18f45b9c2fd25712dc60f6887b0d8e45e2487c50116e1241e27b850b16e513ee48384f709f6243a689c85d0cd91a3634683609a0f07ec37a4d01870e217c7d24c8f8af2323a47dc8fb08b624225decced1779303630e8ff88d5f1abc119447d88fa14e25e9c53d181a10d24cdcbcd17a6144c4cd49af935e142c4d54cff895e12b474f4cfd894a129c2508ea8994b193c3258360865f095c3818387048e0cbc2bb81e299430e8464fc51d09e1327647a8c9c8b87170c1194c9d88c6240264cc2a91bcd325e12b87030652092467d82d099232e3c7514c8f8afe194a644c6670cd208ca4b3c1f112cd321e302863699030cbc0f14c7f870e15dc5d64c7d81060332639cc7318fa3a1c32d8e7898fb196432e8e7c98f307c40d34c759e1e39dc2558d4c98e7387c70d86571c2d001e32c858b000d31c603f91ad049d31b603e80a685cf16ac1734c499892341a635ce431a8a12847244c698c4e319e38386b498cb074c0e581aa8323066c0c881e298c711e429c4c5fa09a2c4a62ec2af1e89316e0f887a298b3387c15b8d3e9847308c7364c5790ae136262ac57710a9313e0a481410f5531360a4814103c5312e67f8cfd087e3402624c6591a15311e3d580aa9887216c0f1482181ee0082072c0e501ba078a25bc4cb104243dc25b4c4182c606a261fc1d303b2041261ec5870d6530ee2bb8f5c98730a44126802093db27b45298a570602299a61bc37725960b42619c51d09dd30be1d084ec982330448c44c2d8d323baa615c59300624802612cc251fd130a637486db0cdd309e04480850ddd30968b0921898470adc6a54c1d856e39f260cc6050531305e2e1841089d313a43b04c159daa37f46ea8e67043e3b0a609c3a109e130468438faa981f29a449f8a5714c640ac4d94c0b8a3a0ffc0464c0398560adc1548e088ceb19d41bb4c0198020abc1518d34980335041548de497ff05ac0b3c16700412ff6337864105312d8e01e813d02861eac5b180a9031216425fdcfa512392fe632a930109a2142c77d4bf593be276499e89ce97e71dcc0744bf183e6053443b81a526e12fb61c2812f03c52fae18a8647183d2f2e8fd93609763046408f8530975b07e405f81e297470c3c9af486f85120d644374b83848e47ea5b1ca350f5600f43a580a8962f14c41354b1180ae014c0f14b0d8206182c8e8454788ae151a568c6f50312078a263c4c72756420223ac2f908e92ae6065880c94df021c0f144dd8cf60d3c26e4a3983f6191c8a384bc881b07d40b1835b034d102e206840b0b8613ba518c6450ce5073e328813b25822fdc010877302d6078a02ac1cf00a9217e0e7885e933f073c689499d839e44c24cbc1cf1761259e0e78c6c90cb073c4cf4855839e327a1d4c1cf07511efe0e787be9003073c40040e1839e03822b6c1cf0ad920a60e793789047073c9e4480f839e49b23ffc1cf10a91eae0e791068c07073c301479b839e44823acc1cf279d1bd60e792828ddf073c7a846e7839e3c4a36cc1cf24e119d60e786748c0b073c30246a1839e441230ec1cf229117de0e786f48b23073c798458d839e3d7a2a7c1cf1e9115360e7880e8a97073c8024549839e20a226cc1cf0d41105e0e78f3c85bb073c79b4233839e1bba0f1c1cf03c5083651c8a3083c31bcc98640b983ce0d449e280b883bb07c493b814e83af0c2c2689228839f08cc2ca861d039e108c017854e839f0834119854d039e2ff49038c0a839f083416e8c9d0a92152c61181a10a6e104c1068c23240a08cc65083b109b2105c0f081dd039e075c0a3919b046208e49ca85f9189d15364b38232876b46dc1da420d841a32841189395194a32842c6854d0cae325a2a6c233082e16442fb8822841b105c119820d0eb61e742ca861d1706466c60784150a9a31f230ec6d91901163611984970b1a41843cf879b0e861ffc11984af0066105c16e8c9d0a92152c7a592110c391b661198417106608cc1d889970916401c63f4233992e1d643d5848d190e08cc26c86d90dce3284335865724951eae1198ca48eb308cc6528c870466136436c86e7191e48146508c230cd6195c253924a8e7f069494b46e1816e2192119c6e10e7e31346509395046631ac36c86e70ce62ae239fd0070dc2319c26c8417028e31ac60b80ef185e00c48c5873f0eb232849ca82311ee11b868038c8f192e13641ee8c7905ba32748c88c0f246600ac9ca8417161e1eac3a181108a9f105c8ce454d85ba32742a5854f2439136626c8c9689fb1d5c39187c489b32fe427e84d90a9a0b7464e86e103ba1b642a481cf0a96053408e82c50592494a2a6c41714ce15344ce4a2b82b631a22a6c4170a92153426884cd162d267620b85490a9a2c442678b0c932f30bc4cb8c73184a122c9028c90932f30bc251848d244a305a26cc655082e1b643738ca10cd648c426c8a2b004e468a4b9c4cf14cd259e20b88328ffb009c11791628c330c2c4b944998af618ca20bc7fd05ba32740ee81cf133a05340d1810715a2265c24c829f0a92152c29c85370d26104c5378b63082e03dc4b38ba3175a128c30c4bada466304230cc6190bea2fd45d68c289747))) (q (q (ReplayFast.packedGroup 6 0x111418d80bd16de213c2a98c6f207e32aa05ec07103f228d4491813f0b76046c05e86ed15a203a2669c6851ed533463418232949b29349144cc98c3e189465cc6d10be5293627a87091971168e4a48455128d01a602b827304e201a4888806725e62932033ccc90b46019a664ca5114ea084c8184cc594c60d444a84cb9a72e1ae2607c705048a48a43c787ef00d12dbe97e8ad695930d245404a4d9976406c2d1cd891072255a23ac6ff0df22b721c6ccb90476168a051c35306a2255a034c4f5068645445028cbb205a4b9c4ab4067949a2aac9c28c5080c336244df405780c2019c1c689c9052609cc4dc86ff00ae28d48b689c5270241ec27a878f0fde26fc6c48509124a26ec0518068871b2224030c06705ee09cc4dc847513920e343c4876d044201c402b80cf22da271403089c9158b13444df447586360c54033916d138a09cc4dc89b3136a11d43c4876d044207e40388057146a033c82683e700c22b144e08b4d22d20f5c07c85bb16dd2b160338ab7899626fa030ccd11cf201846d24849909208e411b8cd29093386c11d8cc48ceb364411c822d1b51188e257849b1ca50e3637f838c87930f243118ad5099a2b12311cab709962b221e4cabf07922aea1f0c11f023200820e7cc0f14cd026e1c281ce80cf01c402b827107ce247442640578136015c66489c9052609cc4dc806713660c1c37f838d0f121db411083e1136a3f9441543e184e626e418386ff071a1e3440890850c2a26fa149c1f922da271426789c100e23e4a110c2710c4626c202bc067013628d4139827103f201c48be8cb30442015c424812f0cea4ebc37291f51c8242cc58883e105264b4a33ac37706de16ec05e8854844332cc8be81f9146a09cc1388fab205604bc0a5856f0af215ec2ea864f044216ec7af86752445015e1398271044640ec02b93af06ee0dbc0b186d8905f20bc1bb4e4183f2028c0d181171d2d332604d88888cdb47d42f946238422247462892911379039e3118a9705fe29d2036ce4104763322033c66d209e19b443a8a3504e6039c06f806d00cd413e43a82731fca04bc5d19046a06329446288ab2a01f15bc3d04fab996645f411187bd001a403a7cdc85b1f5519b68b6866d013609cc138807107ce0f1448e8cb3138a26e44e489b520f618f43c687cd03f23e4c7fb89c10246133c25d466d946a026c2a5c70f0be6174c2ea8cfb0cd90cae8be854a81373e6c04d8a3504e64004827831f065640c24b9ca6312e6297a55bc4d10793133c55b432b825e28d4139836d0d0a07e438482710be63e9c1e487930656053482a8f111d2f03a474b843aa0ab149c7888121001e0104994503184e628d404d8f9b2002413c18f836d07061c2413885f31f4e1754818432b81be46941955031825e07e403883e907ce0534818902b0082073c95d504f90ea026a800c5db23d618948274f9b946a01c4491819f031616ec09f8f9b0db13f1e32392450bb61a9c31286d11b392fc68008abe924707e40a68bf110da49da0f9c5f31f4e49d204dd04d03e601c40fc8a3504e6248c1df8fc706ee48ac187814d01363eca7e3c0a31f36028c84a937120c1248e0fc8a3504e609c4376939707ce40c482a81d926e2248c7e3493987ce01640a641f3a09a1c3c03885f31fca4e5c2e9870f04e609c483789390b2e18d43008377251a07cc9219371079141b62808acaa0c31b6482a41ff83fe03a26c8cd910462386a82cd159126140fe84f85389c8f16ec94d4691a7c216f20b6c16d02d61a42688c4151a2121264249371207d332e665823b1c8d41560fc8ff7029a16ec915504d80e20fa2823c37706e6410e1448d94a07b1434285893aa06b40d44978509126140d6286934a908b281c52089f9126e1bfc4225031801a403c02a502b844e00348078b10a0331e6c316500fa5664252411c82327960d82803c239045a373a802c5d92349019e0338bec9fe30e0c0f149398cd60b1c5eb4929927224a4180892c924701fc9218c81124615e402c4805833e20141bb46ed8db61bb42f949a989ee26a202cc05902620f6a7f2c6d523d13ece9b8831f03f205347d980e89f9b0dcc1bb828906813f1e0e8886d1e553ece08c8e9780821dca402c2bf1d2d019e03388051f572ffc1b94fa18ade15ec3164f9d8822138c21d4f4b8112147420845bd9e962142050c0a10137026c2bb40798b7a01e21f9c37706e60ae4347407980f210fc1f992349f2315dc01082dd029d2dd62e28232948b0e0c1998b7493df27bc505830114893de6098865286574c9c1954f6b8e121ad26b4c2af056235a27afcca505e13d7665290b29eb707640e5814e9eb30ca414b857f24ad0eee25783ba9ea717241b04f2b86ee3cac1b94f51810e095223dd1f908f644fa7a5c03d02a1199637d86649093028404d88489e931e6c319468d86821a243464d7d99fa35f279ed15317c62f1a79bc0810b91325e64b83729e634f840574c8199021efa6cccddf1b323b42796c8570cd53cae15c8340866317141984b7583c603ec60c468f8d1e2dd2794ce090eb13c7e3898a309e271eac057433186620942761c6031ff13a5e1a0837287f70fec3d44e8980360332743c79b0c6615bc329420da35608323decb110445102e205841a8d5f18f43de46a98d521aba713d2e108fd387e65282329c131b7419682f09bab) (ReplayFast.packedGroup 6 0x23ac48d8b64847f08fc2d88765102a1992434c869147936466df82311dd12a36546881f157534a62bc900924152c1e69482311ac9087e76b8dd71d8a087c6ff4af196ae17ca4bbc275214609fa4aec97715e225741aa8b0684ef015c13b4d89894612347294b538dd21b3a4bbcd8916a60d5c4bb4d8986a245ca688c4231a21361e5608a8d06aa252a602c8ad1466280c6028a2c9afb178c95d4cd1a3be1af2604cb2125752f861e883f906c1072622e8a8a833b07440e44193833a064c0f141998a3a13ca0c7c199031e078a5bfcc091239258e22a8ab08dd303ec4b146db8dd21b6c339498f8ade15ec5f0420b8b1e434410544098b7e1022274d2870afe263a188c4e906212cfe59f8601168f03fc07d8ff1052d23de2df840e8bcb1c3466845c38bca1e6a2dfc5bf0b85234e46988f6961711e45a348f98d0a18d247acc1724ea1d6246ec4290fed234e47a88f908ba2dfa459c8b308ca115c46948b391ba116458547cf8f9e118c23088b296134b3458488d308b6236a6b4d1990b1e477220ece8f083a3b1a68bc6a71aa12c163ac8d8e96070adc8c14823960a23442338b028be317c44114385870a387a425c2891095107620e8d16972f34740ba8d7496fb24741ef464f8c9e429a257cea11aee12bc77f48f791ee2df422f8b969aa31b74369866a9a8f2a947568aa29a2b358c68a81751ccd34865e9843a991f323c11949fd93fa10ea67fc4911de127d64fa8a03069228ca511d19f1ca9218e8cf8e9e8a5f4b2451192c910c614ba50bc82d08a122a650b88a908ce285267ece7d1a9a12b473b4cc5998a0acc1538d38998b37cc1548d5095572aec461845d1555322e49f8a69069e29520e4c1c9034d30e61028c3898df14649834c57825e361a1c5c31b0715221637b88848bf705742fd47ff83e21ffa376c5110dd9027e2538cfe8133026404f4bfb8b5a2fea491c6ff210921de3008c8a8b73057443b40bb817616e2344c689124530a60f48f82981f18049304bad8dfa36225d1c03522ad2e4e22f907489c313842148571081e006c2b9848496df16ac1194555869a1552193c34f064d2d460f893a48ea74c943a94b4fa6323f325a0c6bd12392bfe4558a14897f168425f4add9bb63adc6e08edd00f23b2a54bc5151359266614986ed13312a1e15982b51a8d14ee29d8a96949b0a941d4904694333a8c69084231dc127fe71684151c6d27e624e89f8876b27fc67e8b92806700cc1da49ff9d3e3a942568d5893fb4ab421a43ed946a0fb24cfc083133d27ee187882a93f3128c6be49e39ad245ba4c5cf9d086925fe17893250b0125be7af820305d91bce379896f060e369450c496f93fe0c245a846f393aa3694578446b8de611aa4b4cc5710ba30a24b1c0ff03c5248e147833a8ee705743b9416b803605ac91e487592fe0c0c4b4476f8232053a382c76f0e0921864f889e3060227ea3c4c78910c22bec1a58b3c90c3258c1a88aea8f1325ec4b1896e8edf4d641aa834713f91c1649d8f8d12591bb628b851b179d1b664f58a4313be290428f89f88d3749cc6a682a91bdd193635d88610a6d168e57f8ae484b7096c5a044758a8a13121f6c6d11ea50a4e2a8914505250c4630e88648527157c285850d131509ce37b869b078d09c63228c1e8443193411941cf94d2364452b40df950e46fa051c0a326362a6205ec2a503f22c445d68226815f2dbc549409b8bb240ea034c3091b4a2a5a033cb11044d01861098a5280af09c413980570686019c4dc806103f202f409789cb0e12026c492834706a226dc4d9868505121ca40348311061e40cc0b7857913920a4c9798221214e270c7b586b913821dbc79a860f09ea1f1c08390bf137d026e1c28343146a026c05789b302c64cba030c06700c245b44e2406180ce015c13989b9017a272c4da834301be24941a38351136e26cc3428c6913920c0438282450f1e1fbc03040df80ce015c13989b9017a272c4da827113620d0c9d889bd0b4626cc1a282f9136e09147f78c6f0f1e26ec1f689c2817b07e41a18a3506a60d541a489b3124a26dc08e838302c621dc5a74067a2da019a057c1f9025e2fb436c80e501be391a04dc12f23c22e8a033c06704e201c4057406784e6019c549809b152e1344546409b84e6019c549809b14ae09cc02b8a35017a25141ab90011531026e18d8a8d099621cc547406985124caa033c06900ce1bb402b83430136369405e8a4d198902be1f3891d0719026e43a806680d31bb403380bd03f228d4139827100e20fa41f3891d196621d418f812f029a010409083c9002e026a033c6ed00ae09cc057892316de028c0e7847500ae14ec18581ef07261e243b6878f0fde48a41398271181e01a4888830f00cd248e376805704e609c456e89231b4b0c141858a66969f03948a14add80ae0d0c2d1ca351b5102be3768057017a2dbc05180af1b4914ee4aa835515b902be02b8343146a09cc138807107d20f9c48e84451966154c1878cab1f6600fc217928b015e14ec5a7807f0b4647ec70dc347237502f651a8057068636a4138807107ce02f448e8cb29b5307e48f0811d10ee0532376c6ed146a40026d2ca691b230d5449f4c0f83de303a491c34312462b5c5608a6924524c0c54384f5215a2e2a491c35314c6424c52e46ed80ae0d0c138807107ce4c5448e8cb3071a)) (q (ReplayFast.packedGroup 6 0x2ec0f8815302a22fe436c886d01d11b6605d880902a204745fc81cd1fae316c790860b00da1b9c0cf81a306b61b643388bd71fc21c4c2dd879b04f209ac31a8fe90b2e106c21c89f313aa284450a8a1b141e22a42aa46d98c621b645b589c88dcf02ec4048151023a2fe40e68fd718b601b425e8631041a26cc2f0cc211aad048e2869076817702ec5eb81230bc24c5430586e7220237ba373c0bb02462f5c5fc85e104ea1b040fc8b208bc3054405d86711fee04ac0fc8bf9097a0b2c78880e8824702ec7f08bd70ce2182c0e68bf900da05440838fd704fe09e40fd8f7b1f2a12f438986e721be0d0c339879b04d6190c4e289c7124a227c38084671456270c27990110b2e0fa205dc1230686182c03685e104fe09d40fc82570e0627144e389251372491c05d89ba9643153c0744691865e0db22f0c1230686182c0368151020e07ec7bd8f95146a27144e489c7124a26d44e086fd0bc2227c05d89bb08c214447dd84d7139605641ae89b68177054405d8c8f07d1178626793b508ce1fac3f4877d0e8e17844e58fb706ba26cc4db82fd2699178631e81e90a2640844db835916e626ca193ce870465048e3058bf902460c9c2f0827f16423fdc6f7812f164e11422f0c1231fae07ec1cf86d3067e1b5c7fd832702ba182c0368151020e1a447d7889f138a271c49289cb136e07b4233851320423e5c86243278246182c193827f0bc23fdc0988ab787ce415c38ecc091bdd0c9e305806d02a2041c7eb81fb1ef60e7c7fd86f10da60cfc4e289c9138e26f449289b5139626dc2a085cd03d218f428991752041048e0ae860b17f2153c55b81fb02a6048c7fd8f951ef61c740ae854f0482182c0368151020e3ebc13c89c51392271c49289b51382272c44f81ed08ce18f42678513064e4f544db83c5048e0f94647c04110a11c760ae854f0c162fe438e8ab79eda09fa38ec60b00da3e544e289c9138e26f40c38925138217340f484cf20d5153e5fc81510a9e01fc0fc85bc8c171c742348151191e04740f88057146a046c4288fd71e421c74305806d156e42344e289c9113e26d44dd89b3137e18f423182fd23ed323e38e8469191d3a7e38b8fa69d2f07ec38b839e991f323c38e85d717f201b40a88fd7101a3e9c7f293970e2e1c2413a826b164e3ab4859833f1392487c3828c729ab30db41bb824910b9323e38e8fa70e2e1c3c74b471d9112015c0e68bf900da05447eb871d1e42316c08e89c51392227c4de89bf136a27044d981ed08ba0bf430a92a4956f054408e806d17f207347eb8c5b041a3c8455b89ed93da390a55bc26f1ab21c5c85c833104a24cec647471d956e09d42ec8bf91d3e09ac0368fd70e3a3ab602b939712ee0f9c3848fcd164d1c7602b89c5113e26f4492845d00ae4e5c4bb833f0e1226dc38e89ca9d3f2adc74bc05712ee1c2413a825d1fca20ac51a806d02a20fa41f38e97138a27244dc8925136a27044e5830126893a5e0208fdd07ae03e40108121048e46241b982cf1ca7165c8c64c779eea0dd255bc1fb02a604b455b487f8bae015c9f091128c1705445fc80570a9e0734305867117ae3f8443f819f0b7635646f9487fa3e6190c3878fe117ae00f402b920f22262c14040826b0c8209d463b8d068c17054402b8a3500da182c79081f1023a067c2de8d59013a27b44dd89c5113e26e443f89be9b4b04c489393cb0451182e02b8151241e2fe42a78ab704ea1764135815117f2015c2a781cd07ce16b43058b26956f3e5438b8af107cd21b60cf815d10d9284650a8a110996283a0edc9c5156e27020e6c1cd03b6054a320c6dd0c820fb22a7c205007a01fc8c085770a9d32ee4e489b505fa26ca659c399066208ca5fcc1cb20192dae4e58bf9137d263e5b588b48b7705447eb8f2103e204740a986e7131e4b1205ec5bb04fd01b6729806d1966222413f9315220101b6659917d1fae01b405e85ad07cd01b66598e5304ea097413f8da51e4201b47eb89771fca4e5c384904710920cfc5bfc0af2036134465d460b9e4204bc0a8854f010202b41f483e71fca4e5c5bf83bd2166182c1f64da5a20232ca034cda500d2295a729c06d03f6054c096917d1ca61c4c5eb8fe1160a32ca747c24b04d5394e7ca83c89c8f0c2417d8a749c8b3fd46144dd795aa375c4644e41a0ee2a2270fd1410a5d337e2f18e1e80db01b411c8cde9c3f032c1354e1780fe09aa6f9c26b04e9305e0408c168ca708cc42f86529bdf09d413f80bf04d537b68a082789bd71ba414e4b419682415a6ebc45d15653706137891c998f38d411d8cc69b7f0ad470a4cdf846e337a6d7c80904fd36a603f8261269d360638c82788d3b062c58844c19e8e2c9c26084c30b564b1209cc69d044624741128139279535be389870f04fd356638b922e9aaf385c15a8e449a971ba414d48db88ca118446d4be3905a112a0b3c33b067a091c0b34b1d87e209fa4d4cbe30a1626a2575caeb06922c72211c4231cb109de8a0827c84eb09dc13a4d21855237aa5cfcf0f1aae12845cf44919ab235ac2488d7498eb31d472a49f993f20ed25dbcdaf04623a825b2c4951d292cf67f486bc869b2cf41a68b78803f007c69048879bda0aa46a5481b910e36f22c1c2b526d1109640d85830849246e2328bb6884b10947534815902a3bd42478d80902b12342538d6e8ecb) (ReplayFast.packedGroup 6 0x1cac8ec45b78b1e433c2db4b0b974a243422f8bd084573ddc859822a95db13e42878bc895a3216c0824171840a05c2565c35b1fd517961c085e49587030c74745c186ba2ea209ac135161509a62e082689043081c4104235846a2bb2205c413081511ee2b9847a935300f45684975810225d20b8c08702e126661c08d0692170bdc5de428fa3fa26a44cc4167851e059a283cad71596141c4a848fb92162b0c47d4cd18bc6333e1fd83d387a626ba664c513157528fe51f853fa5da14fc462408d83a207640464ac388ce2b0a661c357139533061a589b69977466c7284cad90b606b24e8c0f72562274414a4c9d9f6e09fa1d2c94512a2254c1d28892918702544614c8f812a26ea646d1b5015a436414e4c7599a2337a543cd47150e118c23088c698b711144d940ff85320a5c07f8fec98b30bbc52b426984d21eda60ec26704f52a1e462846515a5192e2bd864b026d273e4e78a8718b12f9e03786ea97bf2f7c1588c8c8cb738c432d9366875714441d54bdf9b7e323232dc65b0cba3ba25cec1ed2615273e15782ad0562355240ec81d139d2386185830311c12bbe374829491cf2bbc5ce48e5a6de239447383471139177e6a782b71d050f461e885df0895140628084450e0914066678e6d0a02368a39cc7390f1d2e7660e8d4c96d3399c73486571cd9032635e891d01912be641687a895ef123c2538e7495d32ba49358af682fb2b9457c8adf02fa2bda3fecd751df6126c77645018b261ff227dc4fb0a012d6e3248fdc9693040401049af818a11424b8cd49056e396a477c38305290fee01080c507f523a647488ee924315b40d348ed8c7a25c2474c8e911d9246614a8609067d221e44382b3054e34d22f6c6c90bd9242681e8c228a03242449085011231266e4cd89af0a1a14645f346638dfa198a5a2c21b063d2cee6c48f7e966f3ddc37a8e890241234e11d81b2868b0d1449540c9889a112c06491f488af234c64e84569237074c0e581a68d3b088c8be869d1eed240617182e5066a1d840f1488d911a0ad447fcce9045e373a446c2b5109f08ec1188cc08b4708c4656425b8b462234427825a91d3116c23388e88b47213c2d1888c9153117c5ad4457923623fc22b8900911733941178dca8f9f1f3c45440c5818a222a58cc6e910012b8e5cf8c7490f321e418f434d869a132c57b8ae906922c6255acae3166e18fc5ef493b927621324eecb9d26ad276e0cb818d03c5151615982b51ac10236046854493ab3a2c20c8d0c93a318245f2433583c60cd46a546078d06181a4e7c9cf13aa27444ed89dd09fe05f249dc2a7056a330c11d8e0e925f180c7ff486b90d6146428b8a1a90d724ec28a892e86a70d4c43549a796762da41a28b4486a73a741a984a915690d4e74e8cff1d490d364d3834d06a60d145a44c23a0b228b2575cb4d1e8e0c7a110c131098a1b5411049a795d62bea435cd3d10d63aa42458ef28bd716c42f5490f921e2de24ccc9ad0a02269a2afc9990abd2f2e51688fd1405088636e86e5044118de31b8299025605325a3cb4724b92f1672f82311b412e7615a8e04968f0ad41538e0a96872d1c14c4b2fa2822c9c66f4b1b99be2c9c22947838f062f3a55ac4931d29236e5e591889047236c4114781978a1e045e745838b06308a3c1cb2f177e2d0c3c18bc691b7236c58d4a8b964e0f7a034c069173929ee55a8a8b069229ea618c195188d274e2b785790af6488c7ae492793a2249c1a389d29843062c80b4bf586b212f24c2c3a109e51dee4c2877b14cd24a6298827490eb21d4494496b8a3224da43ac87506160bfc4b548a3916a228c17e88a09733231404a895093130a4c4c48b98973b26e44e4830713652dd65498ad5060229c2347c373057e1a3a30cc61912d129be0418a6e96e700449544b6b9976391c533830314a52ce6052809d0aed2c863d5911295ff03dc4074063936a272c4db89bf1386018c4e04ab78e1e2a6e02b897694571c3c51a8cc885b30b6467b46999c9e1a6472446418c861902510c9c511fa26e2508c951112611744a4454b946a152a4ffc8b1114e22dc69888a4923f247c4e249f3834242c24f0c8a7116230c445b47638ec60f2a44cd35d26d622624bcd18116ea495a210cea308423be24b4c45d12f1247e22e89bc92232a8c54d845d117d15a62b48afe9157021406645f98bf2388a40eca67099a276a402cf25100a2444266891e892f39f472a84971cdd16f622e85bd09a2132c5d7480589a2132c48a470b89122efa2decbbb08ba133c5ce456991562884458454f93fe38920ffc1b31c25039e0738ce6839b0b2c7e7406d80da07345fc8fb1213e07fc13f438f8656019a0e6c1cd00da3ec413a82570e063f5c0a8854f1f861b4c3858804839b01b40fe8bf91f8a07341c7909f00d907360ae806d1f8a3f5c0e681fd17f2078c09692930a9e15a42de47c3834202b22b4c1fd0ad23f0c36b93e1156d1b6613a860b8e2a428a2f8c131044217c437287c3167116ee4f08bf5114102f602086f4817727ac52082fd13bd01b630586d904fe0734036860b01763c845fc8fd718b6054408e86d9017a25a47f086710b762f5c08d81f104ea37bc360832f18fe3a3c40e836e92d308344f640bd8db202ec0f88153025a0544305815d0179207660f86250c8625a2373c9b9136a26cc40e89b68db3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x943728837224a25344a5863b03ae025c238872c83af1424184894503ae24922e1c4d1129510ce05b85cb0dca1ccc39b87b50fda110c59583c5099e44944a640c192a20304219841f12a6119c2dcc05d112510ce2ba89470852252c02e889308ce254c1f8895509a23be2060c95101821af42258893078a07b42338953079e107c4a683dd12964ebc26589570ab21fac3e690b712823dec13a441f92a2015c5088575128e107c87a85d707be0f3c492843307e22552219c94d00ae224c0f684cf271a1fcc3c887af128a1c5c578441f8bae015c1e893e1226a0fa21e8c4f50bae20d420f83f7086644541e883bd0741107e4a784f712950c2602e81fb112607b42dc89530e2e0c244ab841f073e0bdc1898941256e252a2dcc05d0b4a255c184c3090a12252a184c9251f6e24fc18485750b72210418989410c7a47dc4a545b99f6e24fc18486fd0aea017444981ed078e16e44a985b10cc218544a545b98dfa15d40f683c70fda1cdc1ca850f84de24f405a80d900be01b220fc6fd0686224c0f685750a1e0f1c3f4880b083e24fc7f386c7124a0c248bc894a883f224c0f6834306b2250c33d841f129516962d288930a1e1bdc2ba81ed078e1fb440189250bd612f44aa45a58a1e15d402e889303da0d0c85286c91c4115d6230846312a6015c4494061948e01844d9402f805e1cc4864450184ea33dc40444879212308a06acf2f01a9111611982e5133903f67fc8fff01fa053a20cc2bf0f65101601391a087b301744c943c18a6606ba199c04b019904160e9810482ff079404a817e85db14cc35d42e38daa1832147c5c504a505e61478179172d0a3e6a68d0302ee39da136c95126ea251210cc2e3010e078a0fcc9530a2e2af20e7d31f1529061e177848718b105368c78a9880e3168410c405da2fa01c402e4099968a09d202ec05d03f2061c02e81f902a205342dc9371013233da0c3c11d0236045c0e7886d030d073e0fc8a3517e5061e4d48f690ee505ee20c91a680bb45f402e417182561dba02ec07100b9037612b87031ae62b0c67d40bf85da193c85940a1862e09d202ec06d05ee07e402b83e907ce02fc01f928b01420c6c1878317164e037409f82c902320b1415d87ab1e26057421783bd0042101435d805d00aa0f5c1ec871b04ea05ec13081710c0630bc0c38445071a0a3c6554187841a2754517417b82ba0a7c0e78501030e03a61e4838c81bb0fa401f83e703f245a40a690a91fb204b460482750e3a1b0403f8c7e81430fa405f928b007e0f9c0fc80e906260c747d8826d164e05ec0ae80dd0dea45a40a68fd90256028463889190f420ce42b785730b2e24e460689870aea20744b9838c82f70e54074c0bf01d205741f4928b007e0f9c0fc827501ba1af437a9169127228a45a085a51c2d03a61f480bf007e07e413a80dd0dea05347ec812f078102fe1f481f900ae02fc7d680e9212a0c5c189831d04da0e541ce87bd0ec2170c7d889dd030e2eac49d884d02f60cca4eec9dd18b51ede3db8b8d0f7d1a463388c1f0c690f0612b8703063e0db41bb86911a2e176c38383c10c6e1c645078c8904923cb2348c3770d2234362ed86368ec342a431b80f70afe1edc48c42a180f2373a10fcdff1c660a8410f4665a05e1992207c089081e1d82684c48305a12cf659e8b2e9a0f4c049508a6899833304286850b12ad31c69218c710afe2d0a599cb331c220aa46c14bcba5d60b52517ca2f1795001e70c8df11b4e3a0c0038e7e99ff28d428e481d903a2762665c20300b60082660cad70a3225425cac9b319822492507c82f067113ae5078cca881f13ac2074a77860a0bec53544998ade1262346c2c10d19116e34192e08667116c533893f14ca291c53189b30b62417a043c087066647b46a5445b94b6298c22d8a648b87170c86b468986662bba0e7cf3b0d11028e05181ce8a3f147c4d944e784ae1c0a0bdc17b127d121e53b834b12890406080808909ce121a4b7d033172a25ba671cce31b2d1a4613a8691105d33de1ca827499d345f478946898d120d824b1cee91db23f546b240bf81d202fc13a4919923218da38ec05707ce2c9c38e45479d1a151c4b18ad299cf1b8c35a4ce3845a371a283d1510a0d3366097814c8cc31fac3f6881110064edc330410583b204140624cc799862492618c25f065d157637b855c98333e9413a4423884634225aecd191ace05d47354ad195ae48ec4654337a24e0cda474c0ad0336311a454c8e916ba119c4544a27946a008456880a691df23bc60c49df815a00f461849d78da209e2450c8a113ae11744ef49ad88ba289a4c9c31704fd22764c989ad08ba2272649c15f035507260e48a92990b22ec46288bd1196324c46449d5937226d449289cb0d5e27224dec07b0199194e64285348c07180c329451f936e272c4da851f1391137e4dd89b1136e26f426f89c2883b275420e496ba14e274c8bb4909921225ac5214b6f80d628a2070c85d10ae03824c2c105038e053a3f8cfa1231a2612069c1eb0fe2034a112c22520763f2c5b74bdf8cb62f7c533428f851e154c79e4c3f9cfa39bc24d8d4c980b072c0ec8bb1029d2db65b682d497932d2c23188e493ab34444ea4237998e08dc11c8cd8941f08dc11c8ce293eb283c4fa8c04977b09ac61f8b169343134426689a097533dc42c791a88e57) (ReplayFast.packedGroup 6 0xd0419e825f19ed0c9622c816b025a050442a81630706199c334877f18f20c941a093970ed50c9604183248eff19a4333812d08b201740a0885502c60e0c18e807b0efe0c941a086df16391dfe0b187af067111663bf812d063a050442a8cf704ce0fc48ff44559222116446284551181116622c8463155d1dfe096814110aa0c743bf8d510f6b2f943d7c25f04e91dfe0f8816b02c604b402e8ca306360c747b98aeb028221543bf89050f9630641ef477f82c60d8c59485db0356069c14c877d8a6646d2096c31b03e205ac651812d1a1a2ca2096c16b072204ac09690a9063a0c6c0f88ca302c61df4607877f06821b7c3e582291be51dfe3b5877d0cd20c7413a82610be51df618e805d23d609fa282c77d1486141450a477d89f2284a3b5c31d018105ae08b811b02d60c7409f892910a905ae08d811702c60e0c0f8805d146a17dc00a806d050605ac3238761a1da19ca0b5c38302c607c408b811b0bee1d8408e86711fc23f6c0b5476183e20e0c0b18117023617dc3b0807f0106259c03645f7946a17dc4284761823a045c0b181a3097a1dac3b0876f0ee606840d1811b023a045c0b1838303e228d42988247124221423b9c05d04f51dbe0b189d106711dae08d811702c60e0c0f8805d146a260c5f68b110a62031463e8fe117c91d863878fe1067a1d3e7918bfc8e632cfc1a0460583a2075464042818c0a0a02397c37d06f229aa396c02d046235a2395c9cf14cd1c7602b89c68e372ffc7f646c1845215ec6f546b39f420b3a34fd1cd19491a0e1b087191585108e2118e6a8cef3a5c13c466194ba1844534464f8c4e1c1c326463f9fc22f5c582460d80ba1f0a301c70f214517960ec89df188e00dc85445cf88c647da2e5c01b001e091c58b45c584fe09e47d88e1e8b870c3c80445b985521daa27ec04f040600dc0718147028205246278a271692078a202c58f047613f47b140478b1e08ec02384048b4b1cac3ad457580ba045c5b94561825e25ba2aec05d04f1156e36a871710f1151687d8633036217fc23a4541902e28da287c6bb13b63c6c673447188961ea41ee90a888a71b5474d44438a8a25c2220c045045e1012219ca350022005c8da8980883f1a1496a43ef8af215c487d8c3c87a31c6413d43a5a2f63fcc33f86b2871700b43979294864b44cc13482328613230c54e42fb8072053a177cd970472338a141c13d0ffd0a064808b4282f306bc0bc802484db350c6bd8d770ce246ba109cf7322c244ba0ebcb2718e902c60ad9040804b252c01289510162427c4a940b18162179c060c05d04fd02c64a580251f62254204bd3a700ef1ac4338402580ba224c2a8802500ee119c4a9402580ba224c0f68551012e13442658955129a1914227813103be0f144a480b7004a255c66086f70f720f1c36485cd0fd2254c40583ef23e6183c18e831b01461a7a012cb4d0c8a009441a870710b2158c3ac8233127e3dcc4a08381070625144a182ef06da0a0c61a409780ba224c0f680b112a603044ab855d0fce1db404b81d700ba224c49e8941124a084c9e3894921ea088c6db41d78162254c0eb826f1289075e04b894100ba224c0f680c112ae15743f987910ab6249204bc05d112607b406089570aba1fcc3c8855103ae0a044aa8647012e09b2140c1d7128a017444981ed0182255c2ae87f30f221ebc49241d780ba224c0f680c112ae15743f687370162254c189850e818302c44a98709004a17ca058c0b112aa017444981ed25be1fb440185eb124902c602e889303da4b7c3f987910fda1cdc3f387db0efe179c2a880b1128203044a291870749030602e889303da4b7c3f3877f0fb61fb439b87f30f2202c44a087eb0efa009425e834301823edc1ae893f128644ac4a785e50c8a25349a682fb1249030602e889303da4b7c3f3877f0fb61fb439b87f30f2202c44a087e910161fac3e68957050219144a68d6d08da075c4a1867b0181075e02e85a5128e12f41a187b511262fd449f81d70cf2253c1d983eb07ee2e4c4a4428192ae12f41a187130702017444981ed25be1f9c3bf87db0fda1cdc3f98791016225043f4880b0fd61f3401282330cee03045fa893f03af22144a540c180ba255c2d289470e2612f40fd837d0fb61c042a0894306ea0e2c4a6863f216e1d3c1e285cf0b9a24f44a4845307d60fdc4a79151192902c6380805d112607b4012812f062a414c3238281016203040fd84bd0e260d0c3ac86771c12250c1ba8325057e06f488c40c180ba224c4a28097273902c682980251b3a1a14341894b1286253c9b084f710322d344a64097928a01744498957014621c4821894280ef015c4a88025106a15d420f8a11128e0efc06090f507f62dcc1e840258dae1b9441a805d00ee025c4a985d30baa427c4a88a11004a25548f9906f12960bdc18e885d0162207c4a2402580ee017404b8953213e28444a88949004a224a04bc6d7012e3f0c4a840978bce025c03b894900ba224c22f8025816e07b4219802501ad02c627a85611981025e4a989550dbe1b5c372883500ba224c339866b05ee0c7418d8945129604544a883a508ce207c26584f509ee33044a686b9129e176c312912520920db438c80b1210d01de2eb85e31ece16e2012c5c303da10cc7c280b70dfa172c59584410fce1ed422183c5008e2cac3f587cd00ee)) (q (ReplayFast.packedGroup 6 0xed404f84a91ae92c46369870925191a0e09f81450d052c16140898695ff07ec8b449f38286051403647bf97322a8a054c0a9027e05143d5438180ba27ca19ac6dd066a0bc2128c25107021efc2bc857f025e3de23a5c06f00d61d2c61d4af79aa62bdc61f4925924a354a22bc45717bd2be636087ae95eb2a6c060443383e2017408b843295cf058c1ad81aa934f269c57a8ae706922c52578cc750ab92bbe83c8390801b003400a8b6e95db33940238eba821700c40854aeb83e201741c8806b00de274421346db98f2058436d4ac380ba427c96c4aaf946a046c09e893e85f704c40f8893f05f63e4a0dbc9e7036d2a6602e8f5694df008423c8c3292e3259c4b84a3997762f32517caab151907260e488bc944f44941e445afa1aa16bc2c34493892600ac6788d828ffb00940f381e51179124e01587fd1b06124c6b54a13a722284611682391b7520f641e822d04723732507d17d189927f68be8dea8d8345f436045f7a2fa17da0c9d17d032513668be84d893f745f462749e7a2fa309a4efd17d14dd17968be85e48c7f45f431f44fda2fa13f2222d17d088908668be8218850345f414047b7a2fa1eda193d17d064d1a268be8688810f45f404340bda2fa02f24eed17d15dd23a68be88e880cf45f40334225a2fa0892497d17d125d276e8be89da844345f411049d5a2fa2cda4e9d17d163106468be819093a345f46234907a2fa241a2f8d17d0be126a68be8ec2933f45f46a548f7a2fa23da374d17d0dd126768be8c0c831f45f40c745bfa2fa16fa204d17d0811264e8be8b04931345f480c4983a2fa3e42354d17d0d5125c68be8d8e92df45f464447bda2fa1ef24b3d17d162103968be80e480ab45f402a485fa2fa217a4abd17d133d25568be899c92a745f44b34865a2fa21923dfd17d0f7d20068be88008adb45f42b64829a2fa20a2407d17d101d1eae8be87aa8f3745f43cd46f5a2fa1bd23d1d17d0f451bbe8be86ee8c3b45f430e4591a2fa16422a6d17d0a99105e8be841685bb45f416e4233a2fa08ca0f1d17d03c5254613291a4929f0b0c3d9494d822a14e2255d19b1d4d060e28981e9218a3e5c0c144a9895612a24a5c2b11b0525261a58d52928f01748858c1e81ff03fc80e49459872431a317c0390f650e3e1c784bd12890e3e4a3898312961c4c4a4875906560e3c13290a70c5e3ddc8fa494983f61c4c0979053062a1b7c4a48ca2871f45f40fd871313060c543ac832b04ca429c610838e9297191c4a5812d17d6411a4a5c94717d60dba4a4d17d1e522bfa4a3ca391289087610e8274928b191c18a91f30181250e8be81f10f56109a0a6c0251c360532371c9fb13cd14163718505147925068be8a6f1f2124fe8be81f1188524f652e8a630a1a13dc0128f2714c124ee4868bd108ce2f3249acbe115f1128e25184a51b05109e0f885fa8013109c0bb80089267122c5ac468d8d1a0dca014c42b00511f7e80790a6895312a46c143d3a2fa1f7a198d17d04ba0cc413a839707320f4c1c74253a2fa094a325c52127990c261848024804f009c1178d688b4b0adc2d244e18852138204dc2030da21764325809a925724ac49a8933036a24da494c0c50899188e267938c892b4cdc9d742db8c46408a0d3c1f5034d00ae01582db095a1254778409f876a027c4fc84ab1df5249667e84a709423a0a150cebf1da2377c1508ee88fbf313c7b047a180ba3d02371c6e317091d0631e8a7287034cec1c0428d8af60a3411443cd8b3e474c10587f500020f322c3c5870d7113a621792ae89c313843d0800f002213a222ac54700ae115238dc2c1242d16960188c2b0b4a3d12188c3110fbd161602e80ac86231d6c01882b70e8107560ea8310803b00742c2447b8afe11ea341d17d1351150e2a18c868c0b057438d4503803a1a0a1e9c1d30c0902c628180b0803300641e946e38a122bb219ac6e3066924868be8b6287eb014c1fa47d986ba1f62488c05d2545243e2ee8ac2921307bc02e8b9c803f27f400f4387870e2d4a0b3c15d02cd1a3e34783768b7b033c2de49078b2e3d221c0c38119650c460e383108b0b0054605447b8b0a11ea1e9c00d07a51826483890e866b182419a4905a2fa2c822bec57d13a512465cf84909203017444f48c3837a1f4a129ca6f04a523060ae81f11959224e0208f32911f0094647889e90db223c51b485d804a33046648ac08e7707c44c045ef81b21cec2f740238046029c65347438e1e2bc2086c9890abd00ae16d87fc801300ac1db879f0e8600bc004810c90a301749134837a13e0f2241ac26f062645da40ec5e70b89205e01b80288f970a8c70847c38b422ea20d4c1d3039606a23dcc1d905e23752191c3231b091aee0d086ba89b3435480584d88f5f09fc13a85d904d51a6634c8e1c8eff2e2c8368ad68e630cdc24146eb83e2053c0a883831f31064e0f88a3500de01ac0a0819313011b6e0f88a3518f245345f38fd88cd31dac0b5445983e228d40d581af1fb201f40af80370dd50c9625e827e82d7017451a81f1029e0544037857702621b6c7f0867117ae328c096827f04f21c4c59e86730f36152432191c90b2e1a0a096c12d17ae0fc40f8816b194604b43388fe1029e0764192815107061034060438380ba28d401b8b3925450c960b193a90e6104b60b1812d0282215422c83251aa2) (ReplayFast.packedGroup 6 0xad46c1438585621f2a1bec77f174e2aea195c98f11c20caa014c03f00510dee6c184a31fa50de61be837906f62c7a112c7bd02ca08921a2c1ed0bdd0cae45a88f105fe238a193caaf084d0a6e1ee806c826707d457340e58652495c03f8f590afe093c14d92d3133e004409980e519e50a163d887a484f709ec29e426d9daa3b8c24d8d6284871b2412c423f863a3c7a0b6c1c71f1d04e680393871c9903c601c80e3249a4ad403d86ee805703c402781fb0622053c804812b0af600ac7db8bcb1f421c4c31f402b83f603c40a781d906223ce4804857b133a169c2d5856f03a209bc02f821116861a4412e83c90ade15ec34884991806299c13688ed02da04e40158ae116262764181823e82db3fec19c8c8b18e504e61cc86a918ee14e2078c04f01e205b41938263009e03c40b68327028e04e4195416d809e051c09e805d146a0ea41a240f1809e00e40a3813d03f628d4078811d11d20ea43a5885b12d601ec1ad81ac81e3051c09e804f070a03c405f822281e3013c01c814703f628d40788263130503c601c801b024207ec09e8147070a0ed4021804f051a28d406186ef0a3a12142608fb70a0e0a7c4ef89e704ae09941cc816d0dba15244c982d707923bec7768e071d96376c2fa80f1050a1da4121416d818642cc1198d2902d90ed67db81fb097a0e7c36a90b30d6640221c2c04f0072051c09e81fb00ba28d44a780f7104218bc20c89e713be1eac7db828d097a0e7c74b86d50da6327c2428507098a09e41e482571df63b2c73b8d1d1bb63ed4365432b809e00e40a3805d07ea098c2b7857b0b56088c2b08fff12fe279c03d832b06da106433b436d823a2b2c2be432b8af603dc0fd8d5b00ba28d41958345834619da195c53908323f7c0cc4327807228d44cc86ef1f6e1474777431183f604bc92f42f38b1608ec2d242eba0ca0104300894f058614cc4c842e595a64dd454a4299946a0fea14bc2a300910a466a08e39062238ba054c03d015109ee5048538843b1a645344219855e252a109c07f2269081e281827483af249c0ca892d069627c20cac3510689063e416833281f70af410c8b3e81731804160805d0096063c317819501724ba41cb80fb029d02e602e827f04ea02e4160805d00960db41488fa9031e176452982e900de2c5a0cac0b9072a0b9413a80c10bb2294a0c7c18f07d102e616082070d621ab40ca83ef031e180496986a7253e46141b1835d052e1804160918506524b4c3008299002e006c1098f73253e075c19384c3079e419c20584310171075e02e821d23961eba0cac62505821804103805d05d646141ae81950c020b04356818f00ba0bac14c9185002e0d7435882130516294c1ef85a91f4e10ec0eb827a85d7189435686a70c02081c3ac8fc71b01063e02e818e852f039414540b9804a2a245508a59153a0ed405c418f85160b043588601040e165c175829b052e348c008801b0c661fdc0c7843685d7165c30082c1040e0bac368859707e218ca175c60105824b4c35882eb02063d0c00b801b00220d7419485970d4e081c1798a530c661fdc0d886450b920fe45c091ff07cd0bce300835d0b2e081c1e842eb8c02165c3568207197218041ae8597040e0f44358860105820a642cb86ad0d4e081c3ac83ef07090a76200843685170a2c1ae86ad12ed0a2e30082c100962dcc14d419b8656089a0c7c6ad0d4e1d6442988f48097180402583690d4e0dac3568363243e0a6c14b801b002e04cc0cd818f043a11147ad421d84ce087460e424f84be093a0cdc04b06c6487c300836b0d620a6c0088017040e1cea025c601009618ac0cd829b02be487c0f88c790efa06aa10ec5d70199066e0b190d9009618ac2b881f120a22fb459f404b818e012c89e891b033a215406386010b221c24025819b0c66081c36886a5046649fc89e821d05160a741c28809123609d4135824b05d60084035806c85d70674037935e8517004400b8426843b0ba42d58229002e20020cdc41f243e06ba025c6010b221c24025841f0336461415e8a6c8337012c2c88709083e487c8098601040e43542c38a7f018e18cc15e821d05e5012e30082070b221b4438480c70d4a066c93f863304662c54175828b03221eac036804b006e008258ac53300da00dc9518c8c94ff031c0fa870d24fe0e7a2c8c0c724fe36ba26cc05d1939031e30f8625018e13642c849d7946a1b42460c7f7002246ca2c8c0c706d2294c7f280c089b31404141c2570e061c620cbc2612675031e09680c6832b1c64368827a818f29fc0ca8f99032a29fc0ae861f0c4a1c1c0cb805d0236031c35282330e32275a063c1f11012057438386b909b223040d686811ea2031c13a419794fe057431286dd0dca215c86a8197031a045c08d85f717b229dc4ed419594fe057458a8195031220240368591050609d258aca2b0cd129fe3338a2b128d29de09f813d00d929b608e81f106d643548098c65204a40543d589fd006e1d4c02782f294af04fc3ff4979883e25e2002c0051f151d460028750838b00140e24721800a1c82529c6ad0d4e08ca49eca7f127927e601d87f692ff20844bf48e9823624fa034c06911d20e3c53b89b905f226d2474c9b314ae01a417f838f14a517ae23385ea8297052c097803711d11aee097893e8953067c35d43b595120be4536409f93f2))) (q (q (ReplayFast.packedGroup 6 0x276c287816120160e9486a93550932241c7ee8881180e433431a419f80320c4c08e805d072a0e740f880991f120c740a3811702362b0c51a81d30a6203143de819f034212a44de900b00aa241c1f2419f818a14c40e981ad09ea14cc22a8cbf09bd026600c839d06260c741ca814714ee047408b811b020e07c4318809903a614c43de819f0ede115c28f86b319ae0a9c52a80610645067e0e9826911de1bca04cc019063a0474318839d06260e5453b8117158607c420b86a113b605948948099044a09941be845710ca2d1c77d84c112e5026620b816514ee276c0f886a1023a006418e86310626051c561837d08ae222c28f4019823a045c08d805d146a09d413f853114ae105c0cf80990f5e00642ad90a2833f09d402e827f1ade428a033c18b033e068c08e81f10d3a0db4033473187b209d2395caed1e091c66676890b1c851bfe2ec8b168df307ec34cc7a323911a261a8802481c31c1c07042998bae0a62324c23917d11796321867288f701742f2440f8b7e103a0eac1d303a90076007801c86c7192423d424f86c61a62041c083049d11ce2cb9312810f074c344401983a6021a00bc017003108d602b8472808b011411a422b8dca08aa379c7b703c51bb63e887f08d3f29144e9415d82ba1a7a2f2c1cb0bc902fe09780be8d13071c3444087838e021a371d26719a10cb64568a03145a287437f90ba85d323bc174832c8da30ccc0f1457f840615ec114857f0c023d72365c631051a18b21c2c395070a2f52364ca35090a01bc61883408d8b107c46446b39c2244a46c14681890a3f5a130c26104aa1a0411946a980ae22d4520845d144a447410646999652015c0258cd28d173b7c11c8e428a0b285450d85050a2649e401246778116085a330c6e30de5196618f81fd19b118d64dd8aa715462a7c267838c8c570e541f945f780fe4d4a2f7c27f0e1a0da486a900b035e31944bc826a8bc3038c05645df9c8612946a245c99a8a0acc70e45b7855e0ab46a94189813a30ec0f881890aea17da2afc6ed152e157a0f3c1e703d622522d4c7070d4e038631280e08b4f170479181b88b4b0ef41ef459d99222e3c6af84a71d5d16464f383e08113031401080890f51161e2b7857b0c861a422b0c0a306ee026a263c05d05061a2a24ac5970c02275a210c4211dc111f68b380898112078a239c5d90bae4bda238c6f908e61dda22bcd072555114648e903b08a111369cb8fc087b3017433b42f185c20bc215dc05d04f209d41ce8fa6854b12243d3410597c611342ff8601020906c616a85868137026c0b3c0a1097a030425e8ab681432b0c03580a1036200ec0a382d30b2e0a940b385c312a24ebc7d04167862e09d40a382d30bb24ebc8c6862d23722ef49cb816712ae0952152c3d9036102860d8830f053e00ec0ae82bb057a354c03582a515ee02847378e791cfa03bc2c58f4505e24a22050c1b100760c3c03582a507ba473c0ae820d05e2471c1ee803b00ba06c4187806b054a473c106815d057a0aec57b880505e22f1487280a1228216f451c8bbf0cae12d473840a1814206c2178c06b0292088c1318a0f090a1b02152c15d11b6040c4ab802083632b0c0a3814107ba06c42cb84c724fe0a941e4869a854b06c42cb83dd0282131c4b98e7a836301ac0a383dd00ba00ec15281b1054a2da424a82f1130e208c5848c5f077a24941e1933708e10bc63988af71bda23ea152ca67130e239c2c183370e62201457b8bcd127628e423185531a6e2e2421485de836306c47f29125054a261c4b986611cf90a965b4873115ee2aac7d38ab9073a09d20d8cb690362261c47383370e62083457b88fb0f024504309827d21ca0c4c11141b182ba208c5848c5f077a4a0457b89251e9a0f0c010842708fa2f8a04dcac30b220f740d88fe523e6449415285970c6618c430093af01361692152cc7314ce0f242f041b180d60f7402e803b02ba16742b085a708ae0ef42d490fb093218cc0d89009054a180417845a998e6240c5ef44578fee115a2d3c06b07ba017401d91410b4e1f7a2b0c6750ac2169c3fb87cf17bd169e0ae9281228200842bb827d108207ec318814f18e615f22b0c6750ac214bc7338f15066e08322c8c59117ae0fc42cec4bd23fd158633a852f0ac1164601d83dd0b221fdc2cb806b00ba05742ce85a71f623f0c87e909f03fa09f436b8b6d02e2301458b813d1281169e14f85610cea165c0ae85a50a5e4a048a083e104fa21045b645a58cea3f94892820d1cf5158633a8e691cce15846d985b68b3b00ec1ee85910b2e01ac4a8828d0c5a3edc9d791fe8b3739a411c8e148b2301ac02e815d18e619c416a857d07c2050c09e811d13ce1eac49488c9156627243628c4b0cea107c6d2828d154e3fe41e484371ce614845f8458798e619c4395457d823203dc3fc45719aa60abc9b245619c2a197473445498582180405c86348a47017449042598562196496e40058b36167400241c5838a1dc412c45159db23b7c25a8eb289db0bdc03644c3825e4a7a24dc1fb06223d6c59f448580d601bc5ff4445873a09fa20fc0950049102e484913712f5100663a825d165d0fee8eb82d114cd063e51a8719031d01266fe8eb11daa01246db43f980ba00a21f7c4ed24f2148a196c233065a203a1e8c29f160a273a1dacc451486145451643a98566) (ReplayFast.packedGroup 6 0x1a44db85271096193c07340d782ba00944e281e909ea017444f816f0a4e26ec44789bf032e061406b81bd016a4cd44d8870104de271a0c2c7350e6e1d1c3f68185175a0d0c25e89c882df00944e289cb02de26cc4df819f8c2e0b7a0cec6f7118644e20b7c9bf004a27144e590c50fd61f340ae853d02de0d647fa89b682df0c5c0fd8843097a0f644e4861109a213744db886f02de47ec5c189b504be1e8c0f189c1099215dc85b842900de0f8a0aec9010a7200944e1815b138a13d44df819d138e3df423387f30f22067c1a181a1137232a44ac8069136e1a147df8c691362039c8218289102605720d0c4f5138a00944e1815b0a7226fc0ce89c708ce3df43f98791033e0d0c3f58811097a27242688fb7108226cc17b83130c2a26d431e8778833f1c040f4908309ae065c4dc419d937e14e44e2884309ea06744dc819f20ee407c26890010d51067e4dc802506860d441a389b3136e1a1463489c909a248a417b80e704ea48fc12e85d0833b14e4384819d1f4e247a0cec0250a7226fc4e189c509ea067401289bf032e056c0f48fb7136609bc0cf913b208a1d144e487db047e02c44e0419f83f63edc1a18b95097a1a142e0909721f6436c59f932a833b065c0ad81e90d7e1b1c33e83c709ae26dc3f583430b82204430790971f6e12f45b589c909a2198a0cbc1091f6e26ca0c6c9c90ef616ec6c182b31d05062e7f28fdc823b00fc2fb8c6d0681046e02e8145027e2412089c05d146a15dc0358333127d027e1878752813b00540f88131029d01e600a845880cf2b0c549403395860c3c02e8003034a10bc7a7919105a646d46468652805300a4001811700660d940018117005200cc1af83431eb607c4006805d146a0bec61d805f09ea220c561827504fe095c2ec807904d6022c10b809d13a61bc43878066813b3d6c02e827f022e28d461d82750bb207c40068029000600cc1af807904d6022c10b890f06860bec02f888315860b4404e8a3523e618a442b409d9f420f6c2c4827f04ea176412b84f513121bc4033c09d06562dd404f883f203e42ec033409f841a16f4508409d9c8620f410640799eb6220c11486c10ade16ac16891f30d9500ce0f88171029e220c5618a35033a1bac16a82cd031221dc29a40298006045c0f8888300ba3edc1b5853304ea09fc575819d08f64a8c2ec8709028243644e9937c8007046c02e8a3503e2003408b885b0e76343c81288830006183c0c5800308b2046c02f805d146a045c0f8800d0e76023c1a1885b1062343c8128ac3029e24fc4e882f70636104c014843107ba027413a808304c600cc6ee8ee51d9a372403c8eb8806702cc13a827f12ee032c9cb86f1213a13ec06986090eca00ca04ecee71afe3af477e8f031d9e12b413a8553087e032c5d04033816609d4131897701961bc4019890d215e2d9a019c657262e0cb2014c1f1001a045c02e8a350e761eac01080eb029e046c4e88413127e216c18d80030c1e017c687888315860a7c014809f151609d404e80cb006628e432b832d1af20eec5db40339d2200cc6b3409d853e35fc1dd8eaa8007046c02e8a35022e07c4006873b10b6343c8128ac302e60a7c04e811d1b06063449f89d10f56104c01080eb0106000c014809f022609d474980cb1555000e2098d830006027c1ee827504c60a82001c41300061cf43d6843107ba3afc7688ee9087e36620c6c09d023a046c02e8a3503e2003408b885b0e76343c8128883031707640a0838315f20b4208ec459023628d408b81f1001a1cec42d8d0f1106010c163812b0706134c08e80e7058e392a08ec16b23e618a4320409d823a027209cc65d1391047602e8a35022e07c422c8043001a046c39d838303b20b1c42d88311a1e220c13f87af0a963e84114409d823628d408b81f1001a1cec42d88311a1e0a7c6c1809d004203ac2c78173021502760f8902511062b0c02e87ab013a01ec4fd808102620b4460886c1092604e44fa411b83e2220c880805d146a045c0f8800d0e7628a403f885b2152343c3d7411780de05440f88317001e220c08b9143220242a402e87af032e09547f487a90af224e208bc06f007e0fa206ac4cf229e40bc311400d946a003204cc0d50aad019e4e68b3d1401018e69382b31cad00661a689a6802b045c08d8a770032005442a853104ea0d6c1ec4015823a00640c5801506de068c561806301321c4c03386dd0dca1914497927906fa392204cc63108ae393a033c11714ee006408d81f10132078c298805d0ec1018e08e811714ee00640c5811b03e202640f18531002a0dbc033818d00ba09e45b591f3022e046c53b81f10132078c298811d002a062c1b7801900ce06345b5823f0732068c56186dd0dca24bc93c837d05de076c031418da25a20aa0c5ca7703e2045c08d809903c614c400c87308133006408d81f1146a062c42d809907b20e7c36a818d043620aa0c6c015023a062c04c84bd0c6200640c691291bd22dac10e409982ca062c0c680150032047456180df00d20df470c4015803229dc08e811702362b0c0f8805d146a202413a827f0a621ffc2ec824f0e12078c4ed801524de062c0b290f3074a435419a82610f5e013c3738849127a13aa00cc019062602640cf81630b4d067e00c8395073a07c404c8f8906260c740a38a77023a2b0c0cf84170d06)) (q (ReplayFast.packedGroup 6 0x3bdc783861d1e9a15bc1fa4125997a3c240968e4f028e360c7808a3506f62e3c708812505e23742096c2f71e121c64338812784722722053c015028604f401c805d0f56029a085c141028e05240358d8302160554757859d1e1204965d187970e46051c1188b590bd20acc63d85e724a1042e780805d07ba3b047848cbd0462042c3fa881d0bd1042e38f875f07963dbc91a8b0f23de10f42598ed31dee095c08088ab03c503ce0a38d83197a3c2451a8d251dd63c0407983dd1d820bc47088b3301da051c6c1802d041e024c08587550942123c0ba87ad02ce3c1c77b833109c237840bd8ed281e73c0475783df06f63e8c70840cf8e3202c633889c8813b0efc1b190268127163c079409181ee0054090400b82de002c55e805d118e0274563855103da132c543809115b64b9c3f387e90fe61f6c4058791016200940678a83063219ec4388acd152a14a40498343110a07da067c0b1004a2af402e88c703da027456384cb01222b6c97387e70fb61fac3e6800b0aa228fc543812d15b218ec0678acd0a524222058cabd00ba231c0f6809d158e132c0488adb25ce1fcc3c887eb0f8e002c2a88a3f150e02c48508acd152a0fdc7fa8a8309920ecc0c2821a812301740058551147e2a1c04e8091004a02c4566852707ee445c22d91e30bfe2ed2058cabd0a1a01740058551147e231c22e8463013a2b1c26581ed02b602c456c838f14e604a43dd81810f921f9c81640b182b60274563846f0a1a132c5d6863b036a12dc3f587e7078a1f343b687db228212e426d80b1149e07043938242812301740058551147e2a1c04e8ac7157a132c0f88225211e15742998acd019611bc4148eec8017017413f809d158e2af4005802515862b4c265809106ca0d6c1b48a651506155456d4091813a2b1c55e800b004a2b0c56984cb00ba231c25e8ad90c762cac3f587e70f9a1f6c0488aa5012614a456680cf0a662b6a067c46f0996142c0dd4093897a2b645618ad3002a2af404e8ac70266068c5418165036a2b32048c09d158e12f456c863b00ba231c5618ad303da005455e841303be2b6c06791792026068c0d782f72006058494e400b957a0174463809d158e05cc0058aa5034a0494569809101262b6c067898d033a060c5668343140a2a0a092c05d118e002c552817303f243f47d88adb02e62a540e787392141002e0058adb20fa024e02e88c703ca2af404e8ac715a6143426585570fd61fa44088747012207ec7db8a651f922a0c84b835d1ff6378c55a82f7043a2b62048c09d158e2b4c2658173152a0b940a5896c8017017446381e5157a027456388670a3208a456984cb218a1fac3f687cd10221cdc0cf8ad90c76184498e824f1e16070409281271cc603640498091047a002a0cfd0c50fe61e448508a95013a2b1c55e84cb097a067c10d424f813a2b1c55e8ad3131a2b3437b84cb00ba231c31d8611097612e426e83c508da2a0c8b083b308520fdc55890e3217508a655e809d158e3ec454a90a10f1e1e1c831864b159907de5328365043600920edc935142d027604e816f95862b4a04ec09d157a05bc012850d0452093c54a81db05ee098456c84d103ee0c1c8258a7314ca4d0c5414261871e158c53982f914c9093e127823f15b1093e04e8fb714ca0424114850d175a134430a87eb0f8e12c42368fdc8453143404e86390ca219145398ad9175a13443f5881103ee2a547db8a6505fa087630a866283ef0c040ed416f957a02740b78533154a03040efc05d118e3edc6fb880914ca2b6417b83130e82173a0b7c09d0aba005402e80c110120da4386831302de068c2f7815f164e1adc8e7409d95b602742858abc813b2af456d809d043a009402e88c703be2b64268822903ed077e56d809d0aa204c402e823f03be2a540e78a3f20ed07de53282f7185239143f98a830f224bcc8508a73152a08fc0fb8ad8845307b41ab86170a4908760128adb157a087454a823f15b213449918e43062e299204ec05d118e07b404e82f703b62a5418e831315b229cc95b8abc844b142c27b8adb211e2b3210ec51303b5086e5328e4506b22a0a0edd22903b62b1c2658abc83b748a40ed8ad909a22af20edc5510c8a01748608a3f103d052e54a868914ca33340e7814b05ee28d4340414b8e5229cc17f89c6819f2b6c2a8853d23b607b427a86f7019e154454383c70fd2202c0a58ad9097a4ef4096834314ca2a0c33d8884829700540f680cf03ea076c532831706ca31e40a58a73256e07de18189c683b7134400a81f50aa22a1c69f855514e62a0c189814b0819069620f8aa4821b0a4c2af810c8343215c33941979cd6399420a8e5882bb13d40ae819703420da40b79069138613e44e241a1834226fa0d1c01521f106860ae819720d213d428484ff147a0174209852b1e4e059400a81f1193606ac04085011ec2475413f8433075a1c244d44197832e05741da805d09ea07dc13f41978fc20ed20b7c1f502ca00540d5415d8826057443589310a3628ca0aec15d02de145c2b28a2c82df05742b2893682bb104c81a40d789ea27140ae80d702de26ec2938901139626fc4e2816f137600940f48467123e271c1fb8d37079e270426585590fe61e448508e9f137106162368c6e82df118c230871d113d035e0ae8025138a13d406b89b920ee207c1a383432532) (ReplayFast.packedGroup 6 0x18cc2a286ad00aa1e6a0ccc597008232dc6c58dbb059606ec17b865d0546299c7f08115002a28d40908f7701ea08d41e18199242508d66da8db909de12244af421b8aea3da2109ced9052e38020f2c0410121077e6c98e431c5e38cc6f282a51c51004e74880930486051c00940ed80fe09a2009c013008208dc50983dd009e01740a180151b4a077c04d80ed03ca165c832894f0afe093c78a826304ba260c4f38097182a18b483e83c883cb013c00a8143027a01744a8821100be19c432d857d135e00844ef8ab3004a23240f28f850e661db46288a5104c61bbc340901b1f8a086a0efc237142600540a181df03a60fd413187bd0b56093c8a3862e83bf08dc0208a13009e00540a183dd00261bbc16e851d183608dc509804f1b4a050c16582bf0ce2196c414868b03be38e411c8ee883bf084c24681df178612d46fc42139c5e08e476c41df891a2f0c1d38515047238a2076c2130375024e11a8e910486095c3818255012603b417891d703be221a076cb0705660adc154809b1b2209ac11e409384aa206c6b3803b04ae1c0c02783dd04c6283c28e8da505e20a4404980eb01da03bc2408dfa8127024c77342918076095c381804f07ba098c507851d029236944148ee1091e3b6a147c9fb252d09ae2cb854883bf05041ca803b04ae1c0c4a88263009e283c173893f090a077a12aca1304aa013c4a8825d02da017404b826b275e09fc0fd831110821c34353897084d7165c36542559426013c4f186710cb6299c1fd83dd1b4a095408180d684ab258c77082390521090e8488ee6846b08d412a824319ee284a121c24322ed095611a8cf702a108d611a825500d909a66d48275051e0e7411942359d2208d4127825583461572127c10b142508d612a8235049e4c5a12ac235049e2c1c12a910f04c30fc424a91ea84ab09d404d83dd1f620c5c19b82b312e508d650982351d2e09d2129c33d0369093e170917684870c4413a423d9c0208c46c54235a2ee0174188827c840b046c03641a5840a41440d28254836b0dc40da4229855e0a8c69d422585aa0b441ac91888447390c6a2848f094e38fa10eca350196250466f40838c6200540a180390dea12f402e81470106244c13a9051012d020e02e8015028e050c1c78f2300721bd409080f5010612f404b827481073ff4041421b80562c5a109d0df09060b3a0bac54f01024e3a0b7cb2d05fe2d7a0b3c16702ea05ba0fcc0970ab90386070899483ef2f2453c41ef83d607bc46241758eca11740ba416f82de2d520a5c27f00ef0c740b5802504f207dc560811502e612f418e871300da00ac0a584bd063a01da0a5c14b205219ba0a5c06d0c3e18942f28503029507de08a838f097a0d0c13c81f7064207e455d867b18c107e659e88fa83ef09e425e831d03f629f404b806d1fc20ca436441e3802a1b6a0d5c05d17dd057e05280cb0bc61b8c3d4815f085a06aa0efc2c714a60dc20eecd1f0f8633ba0e7c015084d070600a84188377005444941b584b6026a08dc015023506be5ff833e834b121450741a380c209d20c6cf7d0fda1cdc0f6818d047a2f720c6c45f1f0905969dc827482c300545a840a180d601bc19340538446014c228406181420054137831703f6017403080411d3e2752030c06107d1028603083e700c21c5c0fd8e9f272e217c49c406184de0e5402e8a35028e0504035806f00c224fc4a182bb0665018602e81fb063a0c4c18b839504de427c0a38141106a058403081650c62063405083dd1fca060422b8a271b8a08c477f418d887610d47dc8eef09c60ffc36841658c620bdc29e810d031a18c422b8b3480c301740b088350282051c1ca831706260c740d1805d03f61c5c137909f00d601bc9cb8fa70d6a43ec1298605004a05940d28a5d00c2298c2689036834b221c34d8aab09a204244a48a8083470174037806b0282427c13783950e2e0c5c189831d03f6299c0d1844d0a4e4e5c35a90fb04a6181453a8ad5004a2afc4648acf150a07b43c241a3863a0c5c53389c9106a01bc0358141213e09bc1ca871703f6193487d8253267e1814542834b0049068638981a0833f0af458640e381c6084a02ac05508920f6a05bc0b70b9a0d120cec01518350616215844a83070e1467a4181998e26ca099c015026505960b2895482f700540ee416b802a05aa0bacbcd061628b20b7ca1d06162e920b3c90d11d60c2c4564003802a000a0b2c295046a27720b0c9fb2269055600a839081c326844d584cb1349037659d849681af46cc684409780da01bc036838f1ade01ac31f8a351fc22f5c338879b162e09ac00d81d3180a3d6c3a592b10682038448980d701ba025c0a540d79fc201b425e91ff030e427c879867501ad03861c780e106ea12f437381870ce90376035806f071e21cc8f9826f0bb218fc321846907b603740aa81cb028609ac6ac8627192d05562bb8983029e010c0e9825f1e4620ba0a5c06f146a15dc5eb8d6f1fc228c4035838f04fe07ec4c1814f008624bc3d981d301961b241ba86b11e86002c012853f1426052a06ec0dd121e172c2d48374829726d44db89c3136626fc4038784825b0054334412584ae1c0c4a0826a821702fc8bb40f3825a393c0a38d831e0201bc0358149146a3c240928eaf1dd6042c6e880f305e227ec7088b33004203b4049848f0942)))) (q (q (q (ReplayFast.packedGroup 6 0x376473592211d91039e7f280131dc23a449cb8a350caa195c77585972322440c07393af108e153423982210419039e74891911dca440c2cb801300ae28d48c6815d07de141c59c815480333b8404f80131d223f941ee9125018638dc00c89c90cae3bac8c89103235500667f283dd224a4e5c301870f022a0c6c335826101da33dc51581470136221c19d84bd0031030e17b865d23e6272204fcfe5013e0bdc11c91f302723b8204fce37013e00d42c785e71dc2039c6de881b0bd21fec3ce83b9094a030a073c09f076228d40738b7d05e2098c27e40e787620fa2061c11b1acd027e1d8802f07d101d65c380f0805f00bc00481a2805f00242f38d19005e027c1d885950e224e3c11c80750d0d027e01780131d22104c7f291f3139227e432d402f8012179c68c802d005e004c773858f252a01d63ab87230f8a17a4078402f8b2a0edc3cf875d1dce38dc11c92368013180c2ec826f00ae346430593af0416017c04f82f703f23a449bd8009113e26e44e589c51f0235c48b58075005d002613786030c1617649d7809f05ee346410581f926f63a440a380c3160e4c5c25280091519030e137806f00d605040a38a3504c62a2c49f830f004a0ddc5ae409f9c6e082c2ec93af1fca180c1378a3500d2039c035806f025e027c821829f018624fc823814d0136166c2118cba841701b417b860b0c0609bc1f481f98762004c4e489c5158a28820ecc039129d049601c89c900ba2f5c6b7863f028604f404b825f024907161bf81c482bb057428241d781ee0ba20c7d3e12539054e7ad82fa80a301b402885ad123a2934804414b945a287422e88ac824326b452140938ae20ab41598d4480b327cc006404d92fa1e240eb8093161222a42338896801b1dac02e8a35009a00340a88f5b0076260c3388597146a09fc38981a104f218fc487404d83aa017451a8041009a19c47f0859700da01ac1ee81b7186607e451a85c72432068413b404d82420b74020816b146a19c45eb90650dea333c31382cb097a013402c86ef01361a040a6405982a601641f3404d8ce205ac02081210dea0b2c3108627146a2f5c16e9065199e3f8402681d5274e412486f92e10a0e052c14d83e68297010402e8a35027a01ac04d8941147e087a090c1d902d60174482867120ca075421b404d809a010400a894f0ce2013407b801500820c6c090404d80ba328c0a585970c02013418d8c0f167e461431b801b031e23e44b7404d82961804651805d029e05447ad804d098600ec4fe82c117ea3f841c3827c829719c465181d506363dcc249805d0295080e18e8ab683ab080c1f881d48413164c65e4053a282014a0eac76b03a9080e36b81d500ba0c744bb41d58ce2165c0ea820317ae0fc406042038ce228d425e81a105961ac448941d58ce2165c7f08bd702da05441ee803b089e0f0c1f881d509e617fc07e81fb23fd07565eb867107e205ac08a805d24260c920ccc2db1aa502c60cc88251a56254402782e707be16b41fa80b104060754507420380ba1112058c5ad07ea170c7d18073009e0b9c4a888251b82283c0ea8709162202c45d941df895e128c5bd4199842206646d882311aba129c2574199894608c425740f19d6a24746de40bd8bda09ca058c0a302c6037a022cac915ad009e7208aa2800b24dc4348a068003001400080131d221a4c73580450b2e009c31693a71dca00542434027808a3b9477086930bfe3b6c2448015090e3ec46c3400580023a440098ee11cd63b9c02080051d920f0c27085971db63bac24685f50cae0ad401340059dc239ac77380bd1bb200140588d18800b163c94a80050eaa3bac3b382eb2442380a05ecee70b1e3b84735869301e2346401680051dd6419417584131c060e2c1a791c3017a3b6a002c58f252a1d5c391802d19061a5c34a8657041600142b540f1885e01fc1c040bd85d641942cb917b21be463429484e5047e0532058c42f0c1901166168ee480033a4400980011dc2011432a80b1017a0b2c86b81bb16b502f68248041002a02f409080f50cb60fd420b40bd858a196a058c04501620b14165865a8163010400a8419008a195409080f50162415c05e80f10cb6105c22380c881e318c43568906817b415c00a8f771afa112420b822a8163011432a80b1039a4f3410640b187ce051c32d40458082011405882c5037600540a281211eee02f44e483e70b5a2f6c7d28226816301144e480410ce2165c165906503760f9c1658203002a2fe45a6899920ae076c2ed828680e30e846194045809e051c02289c90ce218fc00a81430b2e152436a80bd0b0e1ee2022c147059602c2013c58b0c360822000c0131d223b846de8ee7008a195c01380010162051c66d40459dce0004022865b00e10116022814719b901c60008ee700e2009c66e407180023b9c078872d1a35015602e84e880030b2c0dd8597196e066402a84ed07ba084c2c7865d141a1fd438f875f0436000465a82a303bd0006000802d05b201c2109c2131d65077e6fd8b0f1bf1015616581bb0b2e010402e8015146a04847bb801b01ea077c0a38145082e01541f341df853638d42c782cb037638bc2cb8cb703be38a40e684b50caa0f320ccc1991b260b2c0dd8597008201740a38015028a28d41f381211eee02f400d80f500ab015418e8b4d0e8609fa02ad1c10932) (ReplayFast.packedGroup 6 0x47c38b82bf0daa430400480411d01047e00a810c808300540fb8a05153a480c1a9403d802a00f4020811f1f72043429e8631084a1d344ae8e82857f3e9c38b87090da6175c00b801506ee0dcc08c82ff023e0afc18380c50cee0d021b3c43508fa262a0f5cb4b052a1864382413783d604da195d00b06550d8e00c84d886c30a9c699411d946a2f9a02ec05d023902ae02e80aa82a701740a9413980ba04e204fc05d013d013602e804c86af01746eb435180ba2b420a5c05d0295014651a805083df01740f74071946a01c21a7c05d257d07de02e81f682cf01740b341a1946a068203bc05d00ed0d3602e8a2e813b28d404e409780ba025a0f3c05d03cd062651a8188869728d42c8434780ba1b12082ca350209022651a8088868b017420541c980ba072219dca3509090cde02e83ee836f28d40db40a980ba02a219ac05d13790cce51a8c5480970174025432d80ba1ff2195ca350b5d0ca651a8a6e864f01743df430980ba0c22192c05d12750c8e51a868c864301744474319946a24fa0edca3503b50c1e51a8bfe804701740114303946a1cea180c05d0f5d0bfe51a83e085f701742e242f980ba0cca178c05d19090bae02e88a085d3017444e42e780ba2aaa172c05d13fd023651a808c85bf28d466742dd80ba2a1a16dca3518650b6602e8b0a818b28d406242d780ba2dca167c05d13c10b1e02e88a2857b017448242bb80ba0caa154ca3516710a9602e8898854328d42f8429b946a3d2a14bc05d0ad10a5602e88e4852701743b2429180ba22ca145ca3508e90a1e02e87ce84ff28d47cd427d946a260a13cca35182509de51a8ca084e70174636426b946a33ea134ca351451098602e913684ab0174457425180ba28fa127c05d2369090e51a8858847b28d442b4237946a20ea11ac05d22e108ae51a8580819b0174066422980ba2352113c05d1199088e02e88de84430174467421f80ba235a010ca350041086e02e8890842b0174453421380ba232a108c05d1171082e02e88bc83f3017446441af80ba22ea0d1c05d1149067e51a8360833b017448a419b80ba20120c7c05d116105d602e88d082df017444a415d80ba22da09bc05d113503ee02e88f081df017446c40db8aee139c13a40bf99aa08ec74240bb84523262056c0f9033900d666a80ad1aa600d4742809b1cb2192470e40359d0a026c02e858f1cb200d425283b90f2a1e5c3af8723017636ac99f85a10bd22d642f3829f055209e46fa8257042a3dca05dc09b1cb2067c7e98df4815b354c7428cd501363c6473980ad0b1e396401a83b90f2a1e5c3ba87231d0a026c72c858f00ba39ac05d8dab267e17a449985e70552030456182791bea0e6c29780cb01f6337a05dc09b07be3e8c59380db1be902b66a98cd501363a1473980ef1e3238742c7823918b901d61548d5280cb163c04d8cd504760344032405780c22104137805700c202e403a80bf00c201b203acfe500c21c2402b86a706ce1ac47d88019146a153411985d70baa344c0048b6b08aa10ec2398fdd0792390a02bc06110123edc0fd826f00ea01b401c80570e123e9c4ea407580c23a5c33885c100da01d47d881fb1eb6053c0b687a300de00643848a3510763e9c9d785d524aa00248e4842908a9006600c8057017602b4217920f0e123e9c85193af07d226f42ea803718da1be454d4019817614cc00c83d300510066036806100310426030831e81771c24851870900ae28d49cb86b90a023d940b7828b068600247d3815d1fca4ebc13a85d5108e086c9078b7304021f641cb8137137a066c036803709a605b43d18c9f1bae02ec1e4883e817722840a5892b139204244fb8d45208a02ea0b7c709214633da0aeca2b272e4eea0aac431182e10ea078c6110c7613348e240e78a0e14e465540db85ae16e206cc96701b502ae51a80371e8206ba014c029004e104c0738009004e104c00a909f07ba3d6c4068454805322240f88015005243fc5b540278052009c055888916d502ae037806b002a28d47ad86ba804f009c0f880150052427c02b8a3500d601bc078885b00123d6c3a58e43031222245f680a112a6006c1a18fcf09ea14cc294829912e6201424085bd04462f3c5e38bcd0f0619e4309835b232e019a013d09f00ae009c01b80ab102e01ec10b84550011009e0f88015213e03641378aa3151209143c787ef00d601bc01383430bf5009e84f8aa300ae22fc0f681f1002a28d4035806f01e2260454f84f50c46009c553846908a903660f880150052427c02b8a3500be292c55188bf14b202d40f680d908aa43d4234806f01e226042fd8aa7153e13d41a18501099e4b8c55440d980ae22fc0f680d91c761cdc54487ed1d2e0da455490c309ea05ea0a9cb6111e611745bc41398392375c5558ad1237a1e343c788110fde184441c892314e103c600a806b02a503b60b7830306162c8a073c05702ea4a749c740e58826015c2eb818f101a0f7450c4029802a00a204fcad515262dd456b8a8103de184433d846a80eb09bc0fd8250805f0e7418b831311dd00b619880e50ab500260048ee680331c2454d40018002272a004c09f0026163c2f380191a320024017802d19b648dc20280750ead00667708019013e004c7488fe50bce030c71b80e7139215ac301870f0cd609843fa80ed19ee165c7868e030ece)) (q (ReplayFast.packedGroup 6 0x42c6a2811f01fa38f425a852c81fb013c0fb859702da0f746d288c1236603f423f801b03e21d2436581d51559047e72182690ce21c642538ba482170f740278da51c56390c08586710e322ebc25a8e3d03760a347ff410b802a392c1ee8e2b0b3e419486f841303b238f408584b504ba0e8c1428dd2820b38dc1ee8e2b087e392c1f581050246047c6cd4123819e0f747158e43009e369406490df143e12d471e4105819e165c71b83dd1c5610fc7258e4307d600ec6a28f5b020a00c408f8d9b009e36940fb8a1f096a38f4241899d143a02ec0fe903925b9047e21f859f0b1e48d43b1871f04ae1fd454c85b481ef004433840c7810a283a05ac511012a047c3e940998b620262038c071018102663cc92df0d9a1992038d09f15f601c40044077802a05ec0d480a102c101c6110845d08ce2bcc0038afc80b3298c0b5821080a700446a88c66802328ac02c806d00222f5c008861f0c4a275c263404d82920032008c627013218940638707002225bc0a383150d4e1a1403883b101360f7401d87f720fa0cac9cb8053097a0132038c70700220c54313896f0d0a25540a386a7013201dc121860715c62e7c24892730842218c8cf8b6480b3199c4a34011a75e189430f80990c4e1a447f082710b0e004405a90d5017208f4038803b0fee016414e80f7023901c604c86270c3e18943488fe1016a10ec313858704e24724312861f0132189c3488fe104e2161c008823d0c8e402486a80b9080e047403580f700e22bc207bc12b1309004611e8e2723664e6c008822708061fdc8e440b58c4a08f40638037252e1e8479b40998c3e18940ca86a50d62189c38380b501321ac46a980770c4e2fac0ea86551d0a0f7c59385671ee639ec2528d9f1a4212fa05ac1d5097a0f7c1f4905d028628c42b68d010ee5026604c861f0c4a0a0c4eb855c81331ac425e86250d4a1c1c119823d0c8a1d6435880770c3e189c07b809901fe171c264939b03aa159a04cc1150c4e1a944b780f702a2017c38382330c8a02d40638ae90eb213d403b81370f12132c091895b044205f42938a79046a025404c40f783aa0fa431386a50e0e08cc32280b5018e1d644b780f70d62056c19e8ae906f2041c27a8077028615b405981150f12132c091813712b62b7c1108ae502fa04a40ac85270e4229e43a2817e824701dc31380c70246064c23393af12c902d606386890169056e0e381d103a6053c2b68fd6816b18943528707046608f432287590d6201dc30f8627018e061c07f82410b8e0924264802514921cbc105832d14d62a3c54880b50252056c3a881c50fba06fa038c4ef00e200e47eb407780ee1c1c57a42278c8a1f8c11e419593ae4eba03bc05700ed048e9ba80c711fa048c182819482470e240919375018e189c0c3419382de412c11341238c4e031c26581230486064a091c38915d2048c4b041938c4a1c1c32282a1046615342ee887c81ab1bf406a411380de044a050c1930141062605281888513005437540a9802a02a213dc01518f109a60798cea84c3018474b425986d21c347c4421786460dda07bc0f70e9d064e0a3819283ef15cc2bf41dd923e24020dec23904b1045e183894481d30054181407f82c200cc00a8aef03aa0fa2019c0c103ba00541d6831b061e0bdc561803306be0f9c59380e9158608340de4033802a045c0f8826903c60fa403f803283bb0dac060801903c5076e4e489e5042a4cf450541bd8686001c56189c9137e00240de821305ca142c0c741bd958604845b886110a82019a0c8c01515dd06161548190805b0c7c9cb8a9b04ea00b43c9853082d7119c005413784c2242409b834482cb0d1c553413b904e047e0de8e5c80a72c9c02940f9911205aa072c0df06de354a010c3d70516318c01040c58b060024428400582962724268800514850236046872507d9007e0038009052e007c7ee40899fca449402093971fca21cc6e08b271eaa04ec2628e4326c201cc5a791fb16fe3872020c02900d9001e00393b1008204c40b286c300c23d6a020c007018a01040a88e9f018a010484f800708d20fa41f390a9042e0fe46538fe50012179c13a80e5011203e2072d0a91fb207c45778bed22862cf2044c2f706ee411c14f8b270079010600380891d3e09d455c8e43019603941ee8fe50bae00a4020909f08d2047c0288fb90cc1047e13a80cb01f309ec0bc408980de001c2eb801700c205240a0808901f209d455c80cb07ba283c37480e5067609fc34d814d144503e60a0911f063103162348836807b0e340ee803d059d01069f09296807b03446704007857e3e9c38b87090e2a11a42eb8015007a001c79885d7002e3e9c38a8709000e047c02084690e2e0afc01e80150da60024086905b0ae603d40fb8307067a0cfc07b809105121b3c4d180c50f5103d668280651d09001e02084691f4e1c543848717057e00f400a86d30daa175c00b800905320ef407a811901f203dc31882e3067a076c0da825b019633540038e8500ca08ec3bd8d0a800f18c42eb8f4d030a0cdc48e850710f2001a020cfa70e2a1c2400a804110fe3ee2020c4691f4e1c543848717057e00f400a85d7023e3cc4020411f802a14f2020c4691f4e1c543848717057e00f400a86d30bae005c0048425023e0104740895d03ee0b0c183833c80833e9c38a8709084a) (ReplayFast.packedGroup 6 0x71c0e584f3003a120c01091248083006c1bb4005800a09d2013c9c900362dd443a89ef10c2134426e4005800a00a40018437077a001c301918d184a00a400286030c623e841de801b008a4704165821706e60cec80b4005804e00140148003086e006c022837702320104045811d00d90106002801b005209d4022837702320dcc1df81c1004e47ac9cb8009000e1a3c1a086ff0a0e0cec13f805b09d60102022c01b0012001c001885d06a200940e4835501e900fe0048007164a0aec22e80ec804f09d401483bf000a051c0a283e7027e000c21b8fe50012001c4cb803f0b5a16346654005956e4e5c7f2801b0012001c00282f702ce009c1ee816d0926449424182d106ee094a013c00505ee0542002c005008a009c00383e720ae4e5c7f2801b001204bc7ec82f50906124c27780e7029501161d8801b00be00ec1878560804f001401383dd224d009e0368005061e006c1bb80a310ba047a002c003004e01146538151008a00a41df93971fca006c00480030bce04240c59125053e11b459383d7007a001488d8328800b006c004800701ce0012022cfe507ba4492013c3b1004e017c01d8109008a015400d8003013602bc0bc4055800600a400d8507086e001c02a8493069901560039219272e006c0808f2a808b01ac01483bf272e006c003911b19fe0b6c0338a0f0906097c31582d2804f009c0848150808304140a54027853e006c00480030bce0f9c5938ca7007a066c10680e1175632ac02a80d1133605dc32b8cb0803700a4013806100523f9400d90eb0006010403b81d500fe0f7451340418036000c0208089008a01da044c00303c5010600181e31fca41bc13a834303e2005401482f721d6000c00480070bb2428c9d781c905ce0d441ab86f101fa07bc1c98611061e1e2c8e2836f10161b1c62084f503c1006e0208029000610ec2948435000e3f94044870f0b7e07cc629801b005a0fa2044c3e90052000c21d801501124e5c02082f7086a001c294921909ea2cc4875800900c207c4037806b028211f40e783df023a0d0c9888b8117ee04249d482e7016204ac04f4089805201040018435000e0fa402781f10142050423e82630199009e209802700d9019e17c8a0e80ab213c47f40518686014c4ae404583aa4c42014c007005100ce1a180e8805b031c08e40298012427c22a40198bbe00ea001c033006e006400380030e1e180c2f98fe50baa174c035906f23e60cd413589fb2412283c0a481410632047419d8169053633a40da894d0861000e0198003005200b4035909f000e00dc00c92970f42161403e807b0102104c0048fe5272e0114137871703f617cc33687a30baa2d5c8e485a500aa09dc2838add05de0832022d29700f601f40538081006e1e84035805f06ee0dcc1809047068201446d28a8b05820ec402a803b1822124c0b3402d800600b4130803300d600a400c93970156178494b814d0102026c218402d8066029c00c80330006427c9cb802902420f7c838806b015609847f2800909ea001c016882b16820d5c0ee81c906160222016ca8b0066000c0148019005a20f4382402d9fca00cc014909f026e00640478e85032e06c433a860f03fe21144f7886101864bd2001c03313f600b4022873f00064a5a022c02d053e4e5c004803313f60bdc003803700be0064047806b00c2051c0a0909f019205cc001811302160c6485180b304c63d843788413085e4dec0228d532642019c06982f102962c0472b406781f6019c268829281930a3c019402d803218c401989fb252e00b4019814700c20324003909f00120bac035803713f6042411593970032044c085831901ca037c1318e8525122c0c872402d806627ec01b8019072a0ddc8f3802d066503c651b8a07139203c4521405d82a64d1c174403f997e0772019d09f00da017401f806100320fa401980030b0900ce019812080bb01b403086d900da00fc0308019272e048c0948139017e0ae41b9805d07d104e6094800900da00fc187831b00c20bdc00c8137000e02bc09c412980da00fc0308032808b29ec022845d042606bc1a4820a808b0114033412380da00fc0308033000e00240a5806d007e0c3c18d806105ee00642438123025604a4521412b9392076c268901e8253048c00c848700da018401f831b13924b5c003800902960c3c04789eb126e281c35787e521d2083451e815707d24124217928b077a09e2091c06d00c2006494c410b8f6a215201fc10b23d600fa090c42f0a7900fe036806103221614102806d00c219640c88fd9021600649cb83e9077a00fc7868f4d0f4213c42838377067e096c08fcd5319aa3a14741892505e5042e00c8631040601b2082c9c9090e1cac308812102b9021604280cc81fb07bc09c40fb96ee2ee407d40e980a6028a067c1890a8d03261d48c7a815f14ec05784d11b0d00ee712806d1c6e392c1ee8e2b0b3e390c0648e2d0b1e01ac01d82690ce21c64067883d1b4a03a421484e11c7a123425a8fe3172206743ea84650b6503a67218e371c924f342a9849f179900ee71b806b07ba38ac721803b11ba39249e680fd0aa620f46d287f7085633e407481051c7a437c6a28c6b2325041625a870a81fb01ac7218e371c924f342a98a2d18d612240db8e3c819301b471b8e4307d60f74715843f020a20f40278da50192))) (q (q (ReplayFast.packedGroup 6 0x1645338a6303d2002c011850d27a61f9c3ed821114d208fc52f89b320c60634530908b14b5011602c8a6714c607a400580230a1a4f4c3f387db00a61c1c00880451736016c1ae8a6114be206452a405b80b2299c029834314c607a400580230a1a4f4c3f9879120f601c202cca6303d2002c011850d27a61fb440182110bd626ca02bc00b0046298c10880991365003e007852a808b00445da403f85ee2102018c31d000d006600c806c8047008c53381150089008e0188023043e011487e82230452195498084cd2671008e0228031007e05d40878022807f00c402290fd04461954114930121323ec40b782a500e214640f393cd0a4211c407740319586119c53140278e32006410c867100ae009c09381df10663a82013c057003219c41ee8059006200fc7d883dd004d00c67718edf1d62358c01881bc80b3015c00c82190ce2299c1ee805b00b209b202dc2d10206035c8938225000d015e00c82190ce2299c02b89c905a20b5411c8007102a0d64188918880af19c402b81270031015e02b86711aca2b0c01f402784ea4504013405780ae017c253826880af0064338805707ba0ec44e4801300b3001c0048fb122820d5a02bc031043219c45338209041e20cc3ad8fd10fae04448c584d501d612cc09380d71d31006600c805f00762e8c3cb872300ae3514725805b053e172405d82b704d2016405c8d9b23321954318405b8032017c01d8b59107a016602b805f00760ec400383111515015e01c801900be00ec02b883300b2393c15580911bcd016602f803b0032050c02b80ad1c7a2e8c3ca87c11782005401c8e4303b21bd46f3926322fe38ac2598bfb1079015e14f88328033017c00c8057053e017c01d83b100d60d2c09e814305fe1eac78e919e80af017c00c803b1c86122c0568e3c8053119c37d80b70cba42ea00bc6e11565003e00383690e1a096401482ed08a64cdc20488f7002e003c04081ce8053001c12c8369101207d401491b1201619fc02b805907f2029400a815519260b7a02cc05316620f0416490d680af0da486a900b04b21c340fa8975081e06b202ac0c513c5013618b8006805300a47db8006805300a421483e9009a00a4299842d0852149c56186ab0d620044004805515ea0094420905d0736345400f80450bc6111c140869a80ab43ec1e493b90262006c20881fb132d0136014842907bd00a635586b1009a3e242c280110d621aac561804d1f1200a468c830902ca0c9c2688ee0809b2b0c29b801500ae2b0c02a853700961aac358937d000e069c0268f9e80af0d8c02ac01121f61ac492d8f87158609ec29b404d95ea002418684008007000c067404580060162021c00300990036001800c8083000c0d5400b8006002a01fc003064900f6001812c805b000c17d402980060b72013c00305b1008e00182908043000c143401f8006094200ec00310a1006e00191fe8013000c2ae400780060302002c2a71c21000e001870900ae2a6a001c00500c201b40028fb10e2e17cc7f29005000647cc1ee8fe50012001c0ee8a27107d000e01480050e2e17cc2e980070006006c0e381d106cd006e0028029000610d438b85f30baa09bc00381fb00d6021434c40058db2006c0148003000a10ec5e98fe51fba007427a800707d20f7c8e4806b0d4615bc2bd87430c5a007c010905d01620d32010c009000e17e4721819b0b7a2aea00fcfe505ee20ac01f401d803a47ac0148003000a10ec21a8fe5003600240038bd30a72052c00f83ff07d22094037806b20ba0bfc4bf89ec803f00a40018435003610ec29c83ff07fa3f9400f820c803b00a40018005087610d400d80070a72138c00e83f10baa22241f491c9026a00b200ec0070052006c001800508762f4c7f28fa11fba4722002c01b026e00a47f28009000e0ef400284f5085214e455b801d0c1e4634376863124ca0ecc0e8802102962724382802303163654436802701aa03c2011cfe5098a0832010c029077a2adc00d80050a7210a400e86ed03a2071c8c683b30c6200845bf80430089008601483bd156e006c00285390852007437681d1038e46341d98055008a47040e6814e803b2adc00d80050a72007401091fb004601145bf8054804700a41df83bd000a10a400d8539004200f400e91fb156e0024003814b0e0a0834020809b19aa034410d818f0346412c10a4021803a008400d8029000a14e42728429076613241de83bf1fca412489283af07ae045c0114021803a008400480551d0a0194022804180aa000c00e8d0b156e001427a801b0012001c0a589c9189201044224055956e001427a801b0012001c0f58b4b052a48a44b4402180522adc00d80050a7210a4010820d09922dfc022c09b017d008600d8029000a14e41de83bf1fca008c7a3912708ee11e4010807307aa067c1268c568047006c01480050a720ef41df8fe52092062c892847700422c9c103401d956e006c01480050a720efc1bb801d004609d41b983f30492091c06d809d079100f69cb8fe5000641240464023858a0a7c00d80050a7209d417b801b0012000c2f3837307e609241238331034a008c01e40418c22017200ec01b003a0ddc1688029003600141bb8539077e1a3c00d827506e601b45d88143065d0076014801b000a14e421483bf272e3f9400181c100820ae461b8237029e) (ReplayFast.packedGroup 6 0x41f44017803a001c0048317063a0e5400783bf003600141ce90d70c6217f43cd891704ce09944cc8016803b001c1ca831d062e0094007841320ba0072012c0071f62003c4e4800b00020efc0f1802513321a6c57f83c8804b003c00581d300a60ce44db8b95138a26fc9678024803b002c0108cc511a6003200cc2a700e900460058df5056634ea006c00b0002335415982a7195d001600582b50009002e005860100320042005c019001a002c00e8019001a0794104800b0032003c00083a919aa3a146a982b70882011c6d68fa31cc100760f2803e802f006c1598016802300344c8801121ad0036004800b0002000c00c800f000e0e6c1ce800d003600740138f230a8609944464027801e0acc1d48051002d0076006800300020b8465f400d8006001c1ce8019001e4dec004800b00020c4c7b98027003a00548948543004a17041328cc301ba0032013c00706260e6c3008636803b003c0178bc10885006e00080be802f000400b4019809a000a00bc0570476168a006c00119aa21345e084411b3d002e00e800380da0006000800f0016051c006800301360acc15383a91a76165c021927e800700340058019000e000c1e9828f00f214cc90440038006002c0038001001a006400b806b00de073c00d8b9503020cec0dc401b8002003c0058147001a006400b869b00be00d200bc1470c0200c400480070622005c8c280ff0c610066006800b0006051c000800f0752110c5d98bc0801b0074005c001001e0064158800b0b6e050c00d8ffb010603ca005c00100be0064001800d004e00e4035813d002a050c004801b005a3ec4015800f13920bf4005821d206627a4163802913d500b601c81c0804f0034000801900360c445b5400d80061954006806b024a0022006c67101ee3f84000803d000e00241ba81fb09361b22000c0270762003400183dd003600b47db8000804f003409e8143002a0af401c829f000601ac004801b06962ec47db86ef19fe3bbc100843908360434255400d809a000c0138019006e0f74035816d1eb6165c14f8007005a07ec7db8fb1001a1e8c72986cb24ca083402440378032000c037806b003600247ad816d053e07ec3d1817104fa00dc4e4803b16b2035c2b3403b9d4619747554037812e166412581a08007000c003401784be021c5074003806e0a7c001801904720a8c15780170432126c69c4017806e000c00c8239045a0ab474282a300de005c0e082a31b19005e1cc829f12a2075c7064003872a000c74280370006051c1598d7e8007002418e8395028e00dc020800b0b62000c1d48bb3157d000e18e80370626002c2d8804103f60e541ce803b000608c40a381e3004a40dc031920903f2002c02f90fd15aa0f2455f93b9093a005a01dc147053e25448bb900904c612641e84037801e0c5c01b8239003100de01d8045001e0024131804f062e07ec020800300de467c13e803713ce107201dc00f062e010402f803b04723aaa022c00f062e20f2020c00707ba0ec47d88055002500de4198d7f094a3bf2010c02105663482010c3611aa5000e0018019014e0a3c1e9800707360074004815f1f620c5c03c800f0a6648240254003800e0bdc01b80410bc2148c4888ac30042009c1888009049e070c022871b16360d940018c01001d0106004803705ee06247d881fb008208b411c80a704e63d6c3d1802b0792370a020c2f7006e03e43d080408043005401040579a5a08bc658402f801e261c7b9802e80ab00248a0801e808b00fc9cc804480430084206405184c62cfa022c2cd0126003a019c11b014e01b2017c3a90331008e18b800e804300840b181c703a20af403e92971fb100860108023005e42e43698289067d00be011802100da038c0fd8fdf067d008e010806d008a008c1ac834f00f61bbc31880268043008414782d7062e07ec189811b001e00cc00e8987123236a40174033862e01140194021808a008c0fa835b0266005427a8051062e003c5618313073a03646d4805307a21a7c0c287a3141e183c34d8cbf1392008412a89c50016133c0f680bd1475014e12f800880a30c5c022835b17ca1b4c0fa86df1e2e0a040118f3f0012032c00780150c62012e00f8054808b0c7438990b900da038c020c097001100fe4e782d5001d00ce318802386ba1a1438686b50066008c420403380962ca2011c35d0d0a3f0438686b523220a3c1f4400f958629740058a63001e08447be87f30f22008c03880691951008e4d98a63042207b400580230066299c26885b10cbe015c01f8456806712f4011ca630422008c012834300820d6c5348a550cf621ec533831d01f1003e53184f70a16008c0128a69001e2982011ca630a1a00cc00581e900463ef49e9403394c607a400580230a1a4f4c3f98791006601141228070808b00cc02c8a6714c608fc18e8a5f0996390a019c05914ce298c0058701004600cc02284bd0686084405a8a58808b00cc17b807100b2299c531800b004614340b98701008a42d40288095075604ec02f810702a10116038805914ce298c0f4800b004614349e987f30f22011411190d300a501160388a6303d2002c011850d27a649643f9403385ee298c0f4800b004614349e987f30f22291c022805b00e20174038805914ce298c005850d02e600cc85a405da142088a02dc2f7008a)) (q (ReplayFast.packedGroup 2 0x34ba005c01120ba003c006801120ca02a400a800b000a001c19081828023003c003839500320042007c04d001d0036000806d000e00242098395002e00cc009801d0046002c006823b198900761ca800b062e003c0d98020802700cc1d8842b1f621af400e801f0025007600581dd062e221c0074017802e) (ReplayFast.packedGroup 1 0xc0058007063a00140008cbe800b00241328007073a0e54000801b001e0a7c00289070626))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27351 : (runProg 6 (evenMask 217) (s27351,get4 s27351 0) p27351).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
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
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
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
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6645 := (m.poolC false [39, 53] [30] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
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
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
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
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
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
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h54 h76 h82 h84 h86 h88 h100 h104 h106 h108 h116 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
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
  have good : Claims4 f s27351 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3826,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u79 Z794 79),(R Z5260 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1907,Z6060,Z1907,Z1907⟩,⟨(R u113 Z2947 113),(R (R Z7615 u104 104) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4630,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1235,(R (R Z5359 u22 22) u86 86),Z1235,Z1235⟩,⟨(R Z2131 u106 106),(R (R Z6636 u104 104) u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3152 127),(R (R Z7728 u54 54) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z450 65),Z4880,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1401,(R Z5552 u106 106),Z1401,Z1401⟩,⟨Z2354,(R Z6985 u104 104),Z2354,Z2354⟩,⟨(R u63 Z3272 63),(R (R (R Z7848 u54 54) u108 108) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z694,Z5147,Z694,Z694⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5794,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2536 113),(R Z7171 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z963,(R Z5288 u84 84),Z963,Z963⟩,⟨Z1935,(R (R Z6163 u54 54) u118 118),Z1935,Z1935⟩,⟨Z2995,Z7646,Z2995,Z2995⟩⟩,⟨⟨Z286,(R Z4770 u84 84),Z286,Z286⟩,⟨Z1289,(R (R Z5385 u22 22) u86 86),Z1289,Z1289⟩,⟨Z2149,(R (R (R Z6704 u54 54) u116 116) u118 118),Z2149,Z2149⟩,⟨(R Z3201 u54 54),(R (R Z7760 u108 108) u116 116),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨(R Z510 u106 106),Z4900,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1447,Z5599,Z1447,Z1447⟩,⟨Z2376,(R (R (R Z7029 u54 54) u108 108) u118 118),Z2376,Z2376⟩,Z3319⟩,⟨⟨Z715,Z5179,Z715,Z715⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5819 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2598 49),Z7344,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4174,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z5308 u84 84),Z1023,Z1023⟩,⟨Z2001,Z6428,Z2001,Z2001⟩,⟨(R u127 Z3045 127),(R (R Z7679 u108 108) u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4791 u22 22) u86 86),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1321,(R (R (R Z5402 u22 22) u86 86) u106 106),Z1321,Z1321⟩,⟨(R Z2236 u108 108),Z6778,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3233 63),(R (R Z7796 u54 54) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u76 Z599 76),(R (R Z5075 u22 22) u86 86),(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1499,Z5662,Z1499,Z1499⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7111 u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3418⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5202 u22 22) u84 84) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u100 Z1754 100),(R Z5840 u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u113 Z2739 113),(R Z7388 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3697⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4294 u22 22) u86 86),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u88 Z1159 88),(R (R Z5335 u22 22) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2044,(R (R Z6527 u54 54) u118 118),Z2044,Z2044⟩,⟨Z3093,Z7704,Z3093,Z3093⟩⟩,⟨⟨Z390,Z4827,Z390,Z390⟩,⟨Z1369,(R Z5514 u106 106),Z1369,Z1369⟩,⟨Z2326,(R (R (R Z6876 u54 54) u108 108) u118 118),Z2326,Z2326⟩,⟨(R u127 Z3255 127),(R (R (R (R Z7825 u54 54) u104 104) u108 108) u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z646 79),Z5109,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1533,Z5731,Z1533,Z1533⟩,⟨(R (R Z2501 u104 104) u108 108),Z7136,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,Z3500⟩,⟨⟨(R u79 Z755 79),(R Z5234 u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5861,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u127 Z2850 127),(R (R Z7488 u54 54) u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3745⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3832,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u22 22),(R Z5266 u84 84),(R (R u18 (R Z886 u17 17) 18) u22 22),(R (R u18 (R Z886 u17 17) 18) u22 22)⟩,⟨Z1918,(R Z6083 u108 108),Z1918,Z1918⟩,⟨(R u113 Z2956 113),(R Z7626 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4658 u106 106),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1262,(R (R Z5364 u22 22) u86 86),Z1262,Z1262⟩,⟨Z2137,(R Z6656 u108 108),Z2137,Z2137⟩,⟨(R u127 Z3163 127),(R (R Z7732 u54 54) u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z478,(R Z4885 u106 106),Z478,Z478⟩,⟨Z1409,Z5562,Z1409,Z1409⟩,⟨Z2359,(R (R Z6990 u54 54) u118 118),Z2359,Z2359⟩,⟨(R u127 Z3292 127),(R (R (R Z7852 u54 54) u116 116) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z702,Z5161,Z702,Z702⟩,⟨Z1606,(R Z5800 u106 106),Z1606,Z1606⟩,⟨Z2541,Z7321,Z2541,Z2541⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z967 u84 84),(R (R Z5292 u84 84) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,Z6272,Z1955,Z1955⟩,⟨Z3006,(R Z7653 u104 104),Z3006,Z3006⟩⟩,⟨⟨Z295,(R Z4775 u84 84),Z295,Z295⟩,⟨(R u18 Z1296 18),(R (R Z5389 u22 22) u86 86),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2153,Z6715,Z2153,Z2153⟩,⟨Z3213,Z7765,Z3213,Z3213⟩⟩,⟨⟨(R u15 Z531 15),(R Z5060 u84 84),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,Z5623,Z1478,Z1478⟩,⟨Z2383,(R Z7061 u104 104),Z2383,Z2383⟩,Z3352⟩,⟨⟨Z719,Z5186,Z719,Z719⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5823,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2634 113),(R Z7350 u116 116),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4226 u84 84) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1064,(R (R Z5316 u22 22) u86 86),Z1064,Z1064⟩,⟨Z2022,Z6448,Z2022,Z2022⟩,⟨(R u127 Z3056 127),(R (R Z7683 u54 54) u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4797 u22 22) u86 86),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1330,(R (R Z5406 u22 22) u86 86),Z1330,Z1330⟩,⟨Z2241,(R Z6824 u108 108),Z2241,Z2241⟩,⟨(R u63 Z3238 63),(R (R (R Z7801 u54 54) u104 104) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u76 Z608 76),(R (R Z5080 u22 22) u86 86),(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1504,Z5704,Z1504,Z1504⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7118,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3455⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5206 u22 22) u84 84) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1787 u36 36),(R Z5846 u106 106),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2750 u118 118),(R (R Z7393 u54 54) u118 118),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3716⟩⟩,⟨⟨⟨(R u100 Z174 100),(R (R Z4306 u22 22) u86 86),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1171,(R (R Z5339 u22 22) u86 86),Z1171,Z1171⟩,⟨(R Z2051 u36 36),(R Z6551 u108 108),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨Z3110,(R (R Z7715 u104 104) u116 116),Z3110,Z3110⟩⟩,⟨⟨(R Z401 u104 104),Z4851,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1382,Z5526,Z1382,Z1382⟩,⟨Z2340,(R Z6882 u116 116),Z2340,Z2340⟩,⟨(R u127 Z3259 127),(R (R Z7831 u104 104) u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z657 79),Z5116,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1542,(R Z5737 u106 106),Z1542,Z1542⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z7157 u104 104),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,Z3521⟩,⟨⟨(R u15 Z762 15),(R Z5239 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R Z5947 u54 54) u118 118),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1870 100) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2881 u24 24) u54 54),Z7577,(R (R Z2881 u24 24) u54 54),(R (R Z2881 u24 24) u54 54)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z917,(R Z5279 u84 84),Z917,Z917⟩,⟨Z1923,Z6100,Z1923,Z1923⟩,⟨Z2977,(R (R Z7632 u54 54) u118 118),Z2977,Z2977⟩⟩,⟨⟨Z249,(R Z4751 u84 84),Z249,Z249⟩,⟨Z1273,(R (R Z5368 u22 22) u86 86),Z1273,Z1273⟩,⟨Z2141,Z6672,Z2141,Z2141⟩,⟨Z3175,(R (R (R Z7752 u54 54) u104 104) u118 118),Z3175,Z3175⟩⟩,⟨⟨(R Z483 u12 12),Z4890,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1424,(R Z5568 u106 106),Z1424,Z1424⟩,⟨Z2363,(R Z7013 u116 116),Z2363,Z2363⟩,(R u127 Z3296 127)⟩,⟨⟨Z706,Z5167,Z706,Z706⟩,⟨(R Z1630 u24 24),Z5805,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2549 49),Z7332,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z4034,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z974 18),(R (R Z5296 u84 84) u106 106),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6343 u54 54) u118 118),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R Z3014 u106 106),(R (R Z7668 u104 104) u108 108),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R Z299 u86 86),(R Z4780 u84 84),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨(R u18 Z1303 18),(R (R Z5394 u22 22) u86 86),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2159,(R Z6745 u116 116),Z2159,Z2159⟩,⟨Z3222,(R (R Z7777 u104 104) u108 108),Z3222,Z3222⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z5066 u84 84) u106 106),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1482,Z5638,Z1482,Z1482⟩,⟨Z2390,Z7096,Z2390,Z2390⟩,Z3380⟩,⟨⟨Z723,(R (R (R Z5193 u22 22) u84 84) u86 86),Z723,Z723⟩,⟨Z1712,Z5827,Z1712,Z1712⟩,⟨Z2665,Z7361,Z2665,Z2665⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4258 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1071 u86 86),(R (R Z5325 u22 22) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2028 u104 104),(R Z6476 u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3063 127),(R Z7690 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z366,Z4817,Z366,Z366⟩,⟨(R Z1338 u82 82),(R (R Z5411 u22 22) u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2254,(R Z6834 u108 108),Z2254,Z2254⟩,⟨(R u63 Z3247 63),(R Z7816 u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),(R (R Z5084 u22 22) u86 86),(R (R u76 Z615 76) u108 108),(R (R u76 Z615 76) u108 108)⟩,⟨Z1512,Z5723,Z1512,Z1512⟩,⟨Z2454,(R Z7125 u116 116),Z2454,Z2454⟩,Z3462⟩,⟨⟨(R u79 Z747 79),(R Z5223 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1797 100),(R Z5850 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z2826 63),(R (R Z7397 u54 54) u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z4522,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u88 Z1218 88),(R (R Z5348 u22 22) u86 86),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2087,(R (R Z6564 u54 54) u118 118),Z2087,Z2087⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7720 u116 116),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨(R u1 Z426 1),Z4857,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1390,Z5533,Z1390,Z1390⟩,⟨Z2345,(R Z6929 u116 116),Z2345,Z2345⟩,⟨Z3264,(R Z7836 u108 108),Z3264,Z3264⟩⟩,⟨⟨Z669,Z5135,Z669,Z669⟩,⟨Z1549,Z5743,Z1549,Z1549⟩,⟨(R u113 Z2526 113),(R (R Z7161 u54 54) u118 118),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3540⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z5247 u84 84),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1893,Z5980,Z1893,Z1893⟩,⟨(R (R Z2885 u24 24) u54 54),Z7584,(R (R Z2885 u24 24) u54 54),(R (R Z2885 u24 24) u54 54)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3866,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z941 u17 17),(R Z5283 u84 84),(R Z941 u17 17),(R Z941 u17 17)⟩,⟨Z1928,Z6136,Z1928,Z1928⟩,⟨Z2986,Z7639,Z2986,Z2986⟩⟩,⟨⟨Z275,Z4757,Z275,Z275⟩,⟨Z1285,(R (R Z5372 u22 22) u86 86),Z1285,Z1285⟩,⟨Z2145,(R Z6688 u108 108),Z2145,Z2145⟩,⟨Z3196,(R Z7756 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u76 Z488 76),Z4894,(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1433,Z5576,Z1433,Z1433⟩,⟨Z2367,(R (R (R Z7020 u54 54) u104 104) u118 118),Z2367,Z2367⟩,(R u127 Z3300 127)⟩,⟨⟨Z711,(R Z5174 u106 106),Z711,Z711⟩,⟨(R u88 Z1647 88),Z5813,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R (R Z2593 u82 82) u116 116) u118 118),(R Z7340 u116 116),(R (R (R Z2593 u82 82) u116 116) u118 118),(R (R (R Z2593 u82 82) u116 116) u118 118)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4146,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u18 Z985 18),(R Z5301 u84 84),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z1975 u118 118),Z6412,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z3018,(R Z7672 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4785 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1315,(R (R (R Z5398 u22 22) u86 86) u106 106),Z1315,Z1315⟩,⟨Z2212,(R Z6774 u108 108),Z2212,Z2212⟩,⟨(R Z3227 u118 118),(R (R Z7792 u54 54) u118 118),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z556 79),(R Z5071 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1494,Z5655,Z1494,Z1494⟩,⟨(R Z2397 u106 106),(R Z7104 u116 116),(R Z2397 u106 106),(R Z2397 u106 106)⟩,Z3397⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5197 u22 22) u84 84) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1736 u36 36),Z5833,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2672 u36 36),(R Z7379 u104 104),(R Z2672 u36 36),(R Z2672 u36 36)⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4278 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R (R Z5331 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2034,Z6496,Z2034,Z2034⟩,⟨Z3086,(R (R Z7695 u54 54) u118 118),Z3086,Z3086⟩⟩,⟨⟨(R Z378 u24 24),Z4821,(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1343,(R (R Z5415 u22 22) u86 86),Z1343,Z1343⟩,⟨Z2300,(R (R Z6866 u104 104) u116 116),Z2300,Z2300⟩,⟨(R u127 Z3251 127),(R (R Z7820 u104 104) u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z621 15),Z5103,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1527,Z5727,Z1527,Z1527⟩,⟨Z2477,(R Z7132 u108 108),Z2477,Z2477⟩,Z3493⟩,⟨⟨(R u79 Z751 79),(R (R Z5228 u84 84) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u100 Z1801 100),Z5855,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z2841 127),(R (R (R Z7472 u54 54) u104 104) u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3732⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4542,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5354 u22 22) u86 86),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2122,(R (R Z6596 u54 54) u118 118),Z2122,Z2122⟩,⟨(R u63 Z3127 63),(R (R Z7724 u108 108) u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z441 65),Z4873,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1395,Z5537,Z1395,Z1395⟩,⟨Z2350,(R (R Z6980 u54 54) u118 118),Z2350,Z2350⟩,⟨(R u63 Z3268 63),(R (R (R Z7844 u54 54) u108 108) u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z690,Z5140,Z690,Z690⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5749,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R (R (R Z7165 u54 54) u108 108) u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3557⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5254 u84 84),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1900,(R (R Z6024 u54 54) u118 118),Z1900,Z1900⟩,⟨(R u49 Z2932 49),(R Z7598 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3829,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5261 u84 84) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z6064,Z1911,Z1911⟩,⟨(R u113 Z2952 113),(R (R (R Z7616 u54 54) u104 104) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4634,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1236,(R (R Z5360 u22 22) u86 86),Z1236,Z1236⟩,⟨(R Z2133 u106 106),(R (R (R Z6645 u54 54) u104 104) u118 118),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3153 127),Z7729,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z452 65),Z4881,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1403,Z5555,Z1403,Z1403⟩,⟨Z2355,(R Z6987 u108 108),Z2355,Z2355⟩,⟨(R u63 Z3273 63),(R (R (R Z7849 u54 54) u116 116) u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z695,Z5157,Z695,Z695⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5795,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2537 113),(R (R Z7172 u54 54) u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3593⟩⟩,⟨⟨⟨Z35,Z3879,Z35,Z35⟩,⟨(R Z964 u84 84),(R Z5289 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,(R (R Z6164 u54 54) u118 118),Z1937,Z1937⟩,⟨Z2998,(R Z7647 u108 108),Z2998,Z2998⟩⟩,⟨⟨Z288,(R Z4771 u84 84),Z288,Z288⟩,⟨(R u18 Z1290 18),(R (R Z5386 u22 22) u86 86),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2150,(R (R Z6711 u54 54) u118 118),Z2150,Z2150⟩,⟨(R Z3203 u54 54),(R (R (R Z7761 u54 54) u108 108) u118 118),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z512,Z4901,Z512,Z512⟩,⟨Z1452,Z5600,Z1452,Z1452⟩,⟨Z2377,(R (R Z7032 u54 54) u118 118),Z2377,Z2377⟩,Z3320⟩,⟨⟨Z716,Z5180,Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5820 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2610 49),(R Z7346 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3644⟩⟩,⟨⟨⟨Z88,(R (R (R Z4190 u22 22) u84 84) u86 86),Z88,Z88⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z5309 u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2002,(R Z6432 u108 108),Z2002,Z2002⟩,⟨(R u127 Z3049 127),(R (R (R Z7680 u54 54) u108 108) u118 118),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1324,(R (R Z5403 u22 22) u86 86),Z1324,Z1324⟩,⟨(R Z2237 u108 108),Z6817,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3234 63),(R (R Z7798 u104 104) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u76 Z602 76),(R (R Z5076 u22 22) u86 86),(R u76 Z602 76),(R u76 Z602 76)⟩,⟨Z1500,(R Z5689 u106 106),Z1500,Z1500⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7113 u108 108),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3420⟩,⟨⟨(R u15 Z739 15),(R (R (R Z5203 u22 22) u84 84) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1763 u106 106),(R Z5841 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u113 Z2743 113),(R (R Z7389 u108 108) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3699⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R (R Z4298 u22 22) u86 86),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨(R u88 Z1161 88),(R (R Z5336 u22 22) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2045,(R (R Z6528 u54 54) u118 118),Z2045,Z2045⟩,⟨Z3094,(R Z7707 u108 108),Z3094,Z3094⟩⟩,⟨⟨(R u88 Z391 88),Z4836,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1370,Z5515,Z1370,Z1370⟩,⟨Z2330,(R Z6878 u116 116),Z2330,Z2330⟩,⟨(R u127 Z3256 127),(R (R Z7826 u104 104) u108 108),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z647 79),Z5111,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1536,(R Z5732 u106 106),Z1536,Z1536⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z7153 u104 104) u108 108),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,Z3505⟩,⟨⟨(R u79 Z757 79),(R Z5235 u84 84),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R u100 Z1867 100) u104 104) u116 116),Z5865,(R (R (R u100 Z1867 100) u104 104) u116 116),(R (R (R u100 Z1867 100) u104 104) u116 116)⟩,⟨(R u127 Z2852 127),Z7567,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3847,(R (R u1 Z18 1) u17 17),(R (R u1 Z18 1) u17 17)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),(R Z5267 u84 84),(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1919,(R Z6084 u108 108),Z1919,Z1919⟩,⟨(R u113 Z2958 113),Z7629,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4694,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1264,(R (R Z5365 u22 22) u86 86),Z1264,Z1264⟩,⟨Z2138,Z6659,Z2138,Z2138⟩,⟨(R u127 Z3164 127),(R Z7745 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z480 u12 12),(R Z4886 u106 106),(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1412,Z5563,Z1412,Z1412⟩,⟨Z2360,Z6991,Z2360,Z2360⟩,(R u127 Z3293 127)⟩,⟨⟨Z703,Z5164,Z703,Z703⟩,⟨(R Z1627 u24 24),(R Z5801 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2543 49),(R Z7325 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3886,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z5293 u84 84) u106 106),Z969,Z969⟩,⟨Z1957,(R (R Z6287 u54 54) u118 118),Z1957,Z1957⟩,⟨Z3009,(R (R Z7658 u54 54) u118 118),Z3009,Z3009⟩⟩,⟨⟨(R Z296 u86 86),(R Z4776 u84 84),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u18 Z1297 18),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z2154,(R Z6728 u116 116),Z2154,Z2154⟩,⟨Z3215,(R (R (R Z7766 u54 54) u116 116) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z5061 u84 84),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1479,Z5626,Z1479,Z1479⟩,⟨Z2384,(R Z7063 u108 108),Z2384,Z2384⟩,Z3357⟩,⟨⟨Z720,Z5188,Z720,Z720⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5824,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2635 113),(R (R Z7351 u54 54) u118 118),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4238 u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1065,(R (R Z5318 u22 22) u86 86),Z1065,Z1065⟩,⟨(R Z2024 u104 104),Z6452,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3057 127),(R (R (R Z7685 u54 54) u116 116) u118 118),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4798 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1333,(R (R Z5408 u22 22) u86 86),Z1333,Z1333⟩,⟨Z2243,Z6825,Z2243,Z2243⟩,⟨(R u63 Z3239 63),(R Z7808 u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u76 Z612 76),(R (R (R Z5081 u22 22) u86 86) u106 106),(R u76 Z612 76),(R u76 Z612 76)⟩,⟨Z1506,Z5707,Z1506,Z1506⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z7121 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3456⟩,⟨⟨(R u79 Z744 79),(R (R (R Z5207 u22 22) u84 84) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1788 u36 36),(R Z5847 u106 106),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2806,Z7394,Z2806,Z2806⟩,Z3718⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),(R (R Z4308 u22 22) u86 86),(R u100 (R u76 Z176 76) 100),(R u100 (R u76 Z176 76) 100)⟩,⟨Z1181,(R (R Z5341 u22 22) u86 86),Z1181,Z1181⟩,⟨(R Z2052 u36 36),(R Z6552 u108 108),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R Z3118 u108 108) u116 116),(R (R (R Z7716 u54 54) u104 104) u118 118),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z406,(R Z4852 u106 106),Z406,Z406⟩,⟨Z1383,Z5528,Z1383,Z1383⟩,⟨Z2341,(R (R Z6883 u54 54) u118 118),Z2341,Z2341⟩,⟨(R u127 Z3260 127),(R (R (R Z7832 u54 54) u104 104) u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z658 79),Z5125,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1545,Z5738,Z1545,Z1545⟩,⟨(R u49 Z2509 49),(R Z7158 u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3524⟩,⟨⟨(R u15 Z766 15),(R Z5243 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1871,Z5956,Z1871,Z1871⟩,⟨(R (R Z2882 u24 24) u54 54),Z7578,(R (R Z2882 u24 24) u54 54),(R (R Z2882 u24 24) u54 54)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z922,(R Z5280 u84 84),Z922,Z922⟩,⟨Z1924,Z6120,Z1924,Z1924⟩,⟨Z2978,Z7633,Z2978,Z2978⟩⟩,⟨⟨Z258,(R (R Z4752 u22 22) u86 86),Z258,Z258⟩,⟨Z1274,(R (R Z5369 u22 22) u86 86),Z1274,Z1274⟩,⟨Z2142,(R Z6675 u108 108),Z2142,Z2142⟩,⟨Z3177,(R Z7753 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z484,Z4891,Z484,Z484⟩,⟨(R u76 Z1426 76),(R Z5569 u106 106),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2364,(R (R Z7014 u54 54) u118 118),Z2364,Z2364⟩,(R u127 Z3297 127)⟩,⟨⟨Z707,Z5171,Z707,Z707⟩,⟨(R Z1631 u24 24),Z5806,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z7336 u104 104),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4122 u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z979,(R (R Z5297 u84 84) u106 106),Z979,Z979⟩,⟨(R Z1972 u104 104),Z6404,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z3015 u106 106),(R Z7669 u104 104),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z300,(R Z4781 u84 84),Z300,Z300⟩,⟨(R u18 Z1305 18),(R (R Z5395 u22 22) u86 86),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2189,Z6767,Z2189,Z2189⟩,⟨(R Z3224 u118 118),(R (R Z7779 u104 104) u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z550 79),(R Z5067 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1490,Z5640,Z1490,Z1490⟩,⟨Z2394,Z7097,Z2394,Z2394⟩,Z3392⟩,⟨⟨(R u15 Z726 15),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1733 u36 36),Z5830,(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R Z2668 u36 36),(R Z7363 u104 104),(R Z2668 u36 36),(R Z2668 u36 36)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4262 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1072 u86 86),(R (R Z5327 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2029,(R (R Z6487 u54 54) u118 118),Z2029,Z2029⟩,⟨Z3068,Z7691,Z3068,Z3068⟩⟩,⟨⟨(R Z374 u24 24),Z4818,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R Z1339 u82 82),(R (R Z5412 u22 22) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R Z2263 u36 36),(R Z6836 u116 116),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3248 127),(R (R Z7817 u54 54) u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R (R Z5085 u22 22) u86 86),(R (R u76 Z616 76) u108 108),(R (R u76 Z616 76) u108 108)⟩,⟨Z1513,Z5724,Z1513,Z1513⟩,⟨Z2465,(R (R Z7126 u54 54) u118 118),Z2465,Z2465⟩,Z3464⟩,⟨⟨(R u79 Z748 79),(R Z5224 u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1798 100),(R Z5852 u106 106),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u127 Z2834 127),(R (R Z7432 u54 54) u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3727⟩⟩,⟨⟨⟨Z194,(R Z4526 u106 106),Z194,Z194⟩,⟨(R u88 Z1228 88),(R (R Z5349 u22 22) u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2104,Z6568,Z2104,Z2104⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7721 u54 54) u118 118),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z434 65),Z4858,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1392,Z5534,Z1392,Z1392⟩,⟨Z2347,Z6959,Z2347,Z2347⟩,⟨(R u63 Z3265 63),Z7839,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z671,Z5136,Z671,Z671⟩,⟨(R Z1550 u86 86),Z5746,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2527 113),Z7162,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3543⟩,⟨⟨(R u79 Z786 79),(R Z5249 u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1894,Z5988,Z1894,Z1894⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z7585 u116 116),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z960,(R Z5284 u84 84),Z960,Z960⟩,⟨Z1929,Z6148,Z1929,Z1929⟩,⟨Z2989,(R Z7640 u116 116),Z2989,Z2989⟩⟩,⟨⟨Z277,Z4764,Z277,Z277⟩,⟨Z1286,(R (R Z5382 u22 22) u86 86),Z1286,Z1286⟩,⟨Z2146,(R (R Z6695 u54 54) u118 118),Z2146,Z2146⟩,⟨(R Z3198 u54 54),(R (R Z7757 u54 54) u118 118),(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨(R u76 Z496 76),Z4897,(R u76 Z496 76),(R u76 Z496 76)⟩,⟨(R u76 Z1436 76),Z5581,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2368,(R Z7021 u104 104),Z2368,Z2368⟩,Z3316⟩,⟨⟨Z712,(R Z5176 u106 106),Z712,Z712⟩,⟨(R u88 Z1649 88),Z5816,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2595 49),(R (R Z7341 u54 54) u118 118),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4158,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u18 Z986 18),(R Z5302 u84 84),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R (R Z1976 u104 104) u118 118),Z6416,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u63 Z3024 63),(R Z7673 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4787 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1317,(R (R (R Z5399 u22 22) u86 86) u106 106),Z1317,Z1317⟩,⟨Z2214,Z6775,Z2214,Z2214⟩,⟨(R Z3228 u118 118),Z7793,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z557 79),(R Z5072 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1495,(R Z5656 u106 106),Z1495,Z1495⟩,⟨(R Z2399 u106 106),(R (R Z7105 u54 54) u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,Z3399⟩,⟨⟨(R u15 Z731 15),(R (R (R Z5199 u22 22) u84 84) u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1737,Z5835,Z1737,Z1737⟩,⟨(R Z2673 u36 36),(R (R Z7380 u104 104) u116 116),(R Z2673 u36 36),(R Z2673 u36 36)⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4282 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R (R Z5332 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2038,Z6500,Z2038,Z2038⟩,⟨Z3087,Z7696,Z3087,Z3087⟩⟩,⟨⟨(R Z379 u24 24),Z4822,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1355,(R (R Z5416 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2317,(R (R (R Z6867 u54 54) u104 104) u118 118),Z2317,Z2317⟩,⟨(R u127 Z3252 127),(R (R (R Z7821 u54 54) u104 104) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),Z5104,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1529,Z5728,Z1529,Z1529⟩,⟨Z2478,Z7133,Z2478,Z2478⟩,Z3495⟩,⟨⟨(R u79 Z752 79),(R Z5229 u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1817,Z5856,Z1817,Z1817⟩,⟨(R u127 Z2846 127),(R Z7479 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4590,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R Z5355 u22 22) u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2125,(R (R Z6623 u54 54) u118 118),Z2125,Z2125⟩,⟨(R u63 Z3128 63),(R (R (R Z7725 u54 54) u108 108) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4876 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1396,Z5538,Z1396,Z1396⟩,⟨Z2351,Z6981,Z2351,Z2351⟩,⟨(R u63 Z3269 63),(R Z7845 u108 108),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z691,Z5144,Z691,Z691⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5791,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),(R Z7166 u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3572⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5256 u84 84),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1901,Z6028,Z1901,Z1901⟩,⟨(R u113 Z2940 113),(R Z7612 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3830,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5262 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,(R Z6076 u104 104),Z1912,Z1912⟩,⟨(R u113 Z2953 113),(R Z7617 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4638,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1259 u17 17),(R (R Z5361 u22 22) u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2134 u106 106),(R (R (R Z6647 u54 54) u104 104) u118 118),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3154 127),(R (R (R Z7730 u54 54) u116 116) u118 118),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z455,(R Z4883 u106 106),Z455,Z455⟩,⟨Z1405,Z5556,Z1405,Z1405⟩,⟨Z2356,Z6988,Z2356,Z2356⟩,⟨(R u63 Z3274 63),(R Z7850 u116 116),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z696,(R Z5158 u106 106),Z696,Z696⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5797 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2538 113),Z7306,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3880,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z965 u84 84),(R Z5290 u84 84),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1939,Z6168,Z1939,Z1939⟩,⟨Z3002,(R (R Z7650 u54 54) u118 118),Z3002,Z3002⟩⟩,⟨⟨Z291,(R Z4772 u84 84),Z291,Z291⟩,⟨Z1292,(R (R Z5387 u22 22) u86 86),Z1292,Z1292⟩,⟨Z2151,(R (R Z6712 u54 54) u118 118),Z2151,Z2151⟩,⟨Z3209,(R Z7762 u108 108),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1470,Z5604,Z1470,Z1470⟩,⟨Z2378,(R (R Z7036 u54 54) u118 118),Z2378,Z2378⟩,Z3324⟩,⟨⟨Z717,Z5181,Z717,Z717⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5821 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2632 113),(R Z7348 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4206 u84 84),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z5312 u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2015,(R (R Z6443 u54 54) u118 118),Z2015,Z2015⟩,⟨(R u127 Z3050 127),(R Z7681 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4795 u22 22) u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1326,(R (R Z5404 u22 22) u86 86),Z1326,Z1326⟩,⟨(R Z2238 u108 108),Z6818,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3235 63),(R Z7799 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u76 Z603 76),(R (R Z5077 u22 22) u86 86),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1501,(R Z5692 u106 106),Z1501,Z1501⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z7116 u54 54) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3451⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5204 u22 22) u84 84) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1765,(R Z5842 u106 106),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z7391 u108 108),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3703⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),(R (R Z4302 u22 22) u86 86),(R (R Z167 u12 12) u36 36),(R (R Z167 u12 12) u36 36)⟩,⟨(R u88 Z1162 88),(R (R Z5337 u22 22) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2046,Z6532,Z2046,Z2046⟩,⟨Z3096,(R (R Z7710 u54 54) u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u88 Z393 88),Z4838,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1371,Z5521,Z1371,Z1371⟩,⟨Z2338,Z6880,Z2338,Z2338⟩,⟨(R u127 Z3257 127),(R (R (R Z7828 u54 54) u104 104) u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z648 79),Z5112,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1538,(R Z5734 u106 106),Z1538,Z1538⟩,⟨(R Z2503 u108 108),(R (R Z7155 u104 104) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3512⟩,⟨⟨(R u15 Z760 15),(R Z5236 u84 84),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u100 Z1868 100) u108 108) u116 116),Z5869,(R (R (R u100 Z1868 100) u108 108) u116 116),(R (R (R u100 Z1868 100) u108 108) u116 116)⟩,⟨Z2855,(R Z7571 u104 104),Z2855,Z2855⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3848,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u18 (R Z888 u17 17) 18),(R Z5277 u84 84),(R u18 (R Z888 u17 17) 18),(R u18 (R Z888 u17 17) 18)⟩,⟨Z1920,(R (R Z6095 u54 54) u118 118),Z1920,Z1920⟩,⟨Z2961,(R (R (R Z7630 u54 54) u116 116) u118 118),Z2961,Z2961⟩⟩,⟨⟨Z244,Z4696,Z244,Z244⟩,⟨Z1265,(R (R (R Z5366 u22 22) u86 86) u106 106),Z1265,Z1265⟩,⟨Z2139,(R (R Z6667 u54 54) u118 118),Z2139,Z2139⟩,⟨(R u127 Z3165 127),(R (R Z7746 u54 54) u118 118),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4887 u106 106),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1421,(R Z5566 u106 106),Z1421,Z1421⟩,⟨Z2361,(R Z6998 u116 116),Z2361,Z2361⟩,(R u127 Z3294 127)⟩,⟨⟨Z704,(R Z5165 u106 106),Z704,Z704⟩,⟨(R Z1628 u24 24),Z5803,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2544 49),(R Z7329 u116 116),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z3986 u22 22) u86 86),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z972 18),(R (R Z5294 u84 84) u106 106),(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1959,(R (R Z6288 u54 54) u118 118),Z1959,Z1959⟩,⟨(R Z3012 u106 106),(R (R Z7665 u54 54) u118 118),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z4777 u84 84) u106 106),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨(R u18 Z1299 18),(R (R Z5392 u22 22) u86 86),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z2155,Z6732,Z2155,Z2155⟩,⟨Z3216,(R Z7767 u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5062 u84 84),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1480,Z5630,Z1480,Z1480⟩,⟨Z2388,(R Z7065 u116 116),Z2388,Z2388⟩,Z3372⟩,⟨⟨Z721,Z5189,Z721,Z721⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5825,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2636 113),Z7352,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4246 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1069,(R (R (R Z5320 u22 22) u86 86) u106 106),Z1069,Z1069⟩,⟨(R Z2025 u104 104),Z6456,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z3061 127),(R Z7686 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z349,Z4814,Z349,Z349⟩,⟨(R Z1335 u82 82),(R (R Z5409 u22 22) u86 86),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨Z2245,(R Z6826 u116 116),Z2245,Z2245⟩,⟨(R u63 Z3241 63),(R (R Z7813 u54 54) u118 118),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R u76 Z613 76) u108 108),(R (R Z5082 u22 22) u86 86),(R (R u76 Z613 76) u108 108),(R (R u76 Z613 76) u108 108)⟩,⟨Z1507,Z5717,Z1507,Z1507⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7123 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3458⟩,⟨⟨(R u79 Z745 79),(R Z5211 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1789 u36 36),(R Z5848 u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z2814 63),(R (R (R Z7395 u54 54) u116 116) u118 118),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R Z4310 u22 22) u86 86),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u88 Z1216 88),(R (R Z5343 u22 22) u86 86),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2083,Z6555,Z2083,Z2083⟩,⟨(R Z3119 u116 116),(R Z7717 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u1 Z414 1),Z4855,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1388,Z5529,Z1388,Z1388⟩,⟨Z2342,(R Z6896 u108 108),Z2342,Z2342⟩,⟨(R u127 Z3261 127),(R Z7833 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z659 79),Z5127,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1547 u86 86),Z5740,(R Z1547 u86 86),(R Z1547 u86 86)⟩,⟨(R u49 Z2514 49),Z7159,(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3536⟩,⟨⟨(R u15 Z767 15),(R Z5245 u84 84),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1873,Z5960,Z1873,Z1873⟩,⟨(R (R Z2883 u24 24) u54 54),(R Z7581 u104 104),(R (R Z2883 u24 24) u54 54),(R (R Z2883 u24 24) u54 54)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z939 u17 17),(R Z5281 u84 84),(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1925,Z6128,Z1925,Z1925⟩,⟨Z2981,(R Z7636 u104 104),Z2981,Z2981⟩⟩,⟨⟨Z262,Z4754,Z262,Z262⟩,⟨Z1282,(R (R Z5370 u22 22) u86 86),Z1282,Z1282⟩,⟨Z2143,(R (R (R Z6683 u54 54) u108 108) u118 118),Z2143,Z2143⟩,⟨Z3184,(R Z7754 u108 108),Z3184,Z3184⟩⟩,⟨⟨(R Z485 u12 12),Z4892,(R Z485 u12 12),(R Z485 u12 12)⟩,⟨(R u76 Z1430 76),(R Z5571 u106 106),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2365,(R (R Z7017 u104 104) u108 108),Z2365,Z2365⟩,(R u127 Z3298 127)⟩,⟨⟨Z708,(R Z5172 u106 106),Z708,Z708⟩,⟨(R u88 Z1643 88),Z5810,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 (R u18 Z2551 18) 49),(R Z7338 u108 108),(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3632⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z4126 u22 22) u86 86),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z980,(R Z5298 u84 84),Z980,Z980⟩,⟨(R (R Z1973 u104 104) u118 118),Z6406,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R Z3016 u106 106),(R (R Z7670 u104 104) u116 116),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4782 u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u18 Z1306 18),(R (R Z5396 u22 22) u86 86),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2191,Z6768,Z2191,Z2191⟩,⟨(R Z3225 u118 118),(R (R (R Z7780 u54 54) u104 104) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z551 79),(R Z5068 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1492,Z5648,Z1492,Z1492⟩,⟨(R Z2395 u106 106),(R Z7100 u104 104),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3393⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5195 u22 22) u84 84) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1734 u36 36),Z5831,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R Z2670 u36 36),(R Z7377 u104 104),(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4266 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1074 u86 86),(R (R Z5328 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2032,(R (R Z6488 u54 54) u118 118),Z2032,Z2032⟩,⟨Z3071,(R Z7692 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R Z376 u24 24),(R Z4819 u106 106),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R Z1340 u82 82),(R (R Z5413 u22 22) u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R Z6837 u54 54) u118 118),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨(R u127 Z3249 127),(R (R Z7818 u104 104) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R u76 Z617 76) u108 108),(R (R Z5086 u22 22) u86 86),(R (R u76 Z617 76) u108 108),(R (R u76 Z617 76) u108 108)⟩,⟨Z1516,(R Z5725 u106 106),Z1516,Z1516⟩,⟨Z2475,Z7127,Z2475,Z2475⟩,Z3488⟩,⟨⟨(R u79 Z749 79),(R Z5226 u84 84),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1799 100),Z5853,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u127 Z2837 127),(R (R Z7469 u104 104) u108 108),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3729⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4534,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5350 u22 22) u86 86),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2107,Z6580,Z2107,Z2107⟩,⟨(R (R Z3123 u108 108) u116 116),Z7722,(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨(R u65 Z437 65),Z4868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1393,(R Z5535 u106 106),Z1393,Z1393⟩,⟨Z2348,Z6960,Z2348,Z2348⟩,⟨(R u63 Z3266 63),(R Z7841 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z688,Z5137,Z688,Z688⟩,⟨(R Z1551 u86 86),Z5747,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨(R u113 Z2528 113),(R Z7163 u108 108),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3553⟩,⟨⟨(R u79 Z787 79),(R (R Z5251 u84 84) u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1897,Z6008,Z1897,Z1897⟩,⟨(R u49 Z2920 49),(R (R Z7586 u54 54) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3873,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z961,(R (R Z5285 u84 84) u106 106),Z961,Z961⟩,⟨Z1931,(R Z6152 u108 108),Z1931,Z1931⟩,⟨Z2990,(R (R Z7641 u54 54) u118 118),Z2990,Z2990⟩⟩,⟨⟨Z282,Z4767,Z282,Z282⟩,⟨Z1287,(R (R (R Z5383 u22 22) u86 86) u106 106),Z1287,Z1287⟩,⟨Z2147,(R (R Z6696 u54 54) u118 118),Z2147,Z2147⟩,⟨(R Z3199 u54 54),Z7758,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨(R u76 Z497 76),Z4898,(R u76 Z497 76),(R u76 Z497 76)⟩,⟨(R u76 Z1439 76),Z5583,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2369,(R Z7027 u108 108),Z2369,Z2369⟩,Z3317⟩,⟨⟨Z713,(R Z5177 u106 106),Z713,Z713⟩,⟨(R u88 Z1650 88),(R Z5817 u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2596 49),Z7342,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4162 u106 106),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z990,(R Z5303 u84 84),Z990,Z990⟩,⟨Z1977,Z6420,Z1977,Z1977⟩,⟨(R u63 Z3025 63),(R (R Z7676 u54 54) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4788 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1318,(R (R (R Z5400 u22 22) u86 86) u106 106),Z1318,Z1318⟩,⟨Z2229,(R Z6776 u116 116),Z2229,Z2229⟩,⟨(R Z3229 u118 118),(R (R (R Z7794 u54 54) u116 116) u118 118),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5073 u22 22) u86 86),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1496,Z5659,Z1496,Z1496⟩,⟨(R Z2400 u106 106),Z7106,(R Z2400 u106 106),(R Z2400 u106 106)⟩,Z3412⟩,⟨⟨(R u15 Z732 15),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u100 Z1750 100),(R Z5838 u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u49 Z2719 49),(R (R (R Z7381 u54 54) u104 104) u118 118),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3690⟩⟩,⟨⟨⟨Z139,(R (R (R Z4286 u22 22) u86 86) u106 106),Z139,Z139⟩,⟨(R u88 Z1156 88),(R (R (R Z5333 u22 22) u86 86) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2039,Z6512,Z2039,Z2039⟩,⟨Z3091,(R Z7700 u108 108),Z3091,Z3091⟩⟩,⟨⟨(R u88 Z382 88),Z4823,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1364,(R (R Z5417 u22 22) u86 86),Z1364,Z1364⟩,⟨Z2318,(R Z6868 u104 104),Z2318,Z2318⟩,⟨(R u127 Z3253 127),(R (R Z7823 u104 104) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),Z5106,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1530,Z5729,Z1530,Z1530⟩,⟨Z2479,(R Z7134 u116 116),Z2479,Z2479⟩,Z3496⟩,⟨⟨(R u79 Z753 79),(R Z5230 u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),Z5857,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z2847 127),(R (R Z7484 u54 54) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4606,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2128,(R (R Z6624 u54 54) u118 118),Z2128,Z2128⟩,⟨(R u63 Z3140 63),(R Z7726 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4877,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1398,Z5539,Z1398,Z1398⟩,⟨Z2352,Z6983,Z2352,Z2352⟩,⟨(R u63 Z3270 63),(R (R (R (R Z7846 u54 54) u108 108) u116 116) u118 118),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z692,Z5145,Z692,Z692⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5792,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2533 113),Z7169,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3575⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z5257 u84 84),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1905,Z6032,Z1905,Z1905⟩,⟨(R u113 Z2943 113),(R (R Z7613 u104 104) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3831,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5264 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1913,Z6080,Z1913,Z1913⟩,⟨(R u113 Z2955 113),(R Z7623 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4654 u106 106),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1260 u17 17),(R (R Z5362 u22 22) u86 86),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2135,(R (R (R Z6648 u54 54) u104 104) u118 118),Z2135,Z2135⟩,⟨(R u127 Z3162 127),(R Z7731 u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z459,(R Z4884 u106 106),Z459,Z459⟩,⟨Z1407,Z5558,Z1407,Z1407⟩,⟨Z2358,(R Z6989 u116 116),Z2358,Z2358⟩,⟨(R u127 Z3291 127),(R (R Z7851 u54 54) u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z697,Z5159,Z697,Z697⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5798 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2540 113),Z7320,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3613⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3881,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R Z966 u84 84),(R Z5291 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1942,Z6244,Z1942,Z1942⟩,⟨Z3004,Z7651,Z3004,Z3004⟩⟩,⟨⟨(R Z294 u86 86),(R Z4773 u84 84),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u18 Z1293 18),(R (R Z5388 u22 22) u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2152,Z6713,Z2152,Z2152⟩,⟨Z3210,(R (R Z7764 u54 54) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z530 15),(R Z5059 u84 84),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1471,Z5606,Z1471,Z1471⟩,⟨Z2382,Z7058,Z2382,Z2382⟩,Z3326⟩,⟨⟨Z718,Z5183,Z718,Z718⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5822 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2633 113),Z7349,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4210 u84 84),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1063,(R (R Z5313 u22 22) u86 86),Z1063,Z1063⟩,⟨Z2016,(R (R Z6444 u54 54) u118 118),Z2016,Z2016⟩,⟨(R u127 Z3051 127),(R Z7682 u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4796 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1327,(R (R Z5405 u22 22) u86 86),Z1327,Z1327⟩,⟨(R Z2240 u108 108),(R Z6822 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3237 63),(R (R Z7800 u104 104) u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u76 Z605 76),(R (R Z5079 u22 22) u86 86),(R u76 Z605 76),(R u76 Z605 76)⟩,⟨Z1503,Z5693,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7117,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3452⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5205 u22 22) u84 84) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1786 u36 36),(R Z5843 u106 106),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2745 113),(R Z7392 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3710⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R Z4303 u22 22) u86 86),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R u88 Z1165 88),(R (R Z5338 u22 22) u86 86),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2050,Z6548,Z2050,Z2050⟩,⟨Z3101,(R (R Z7713 u104 104) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u88 Z396 88),Z4848,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1376,(R Z5525 u106 106),Z1376,Z1376⟩,⟨Z2339,(R (R (R Z6881 u54 54) u116 116) u118 118),Z2339,Z2339⟩,⟨(R u127 Z3258 127),(R (R (R (R Z7830 u54 54) u104 104) u116 116) u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z656 79),Z5114,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1539,(R Z5736 u106 106),Z1539,Z1539⟩,⟨(R Z2504 u104 104),(R (R (R Z7156 u54 54) u104 104) u118 118),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3517⟩,⟨⟨(R u15 Z761 15),(R Z5238 u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),Z5871,(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1869 100) u104 104) u108 108) u116 116)⟩,⟨Z2859,(R (R Z7576 u54 54) u118 118),Z2859,Z2859⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R Z5278 u84 84) u106 106),(R (R u18 (R Z889 u17 17) 18) u22 22),(R (R u18 (R Z889 u17 17) 18) u22 22)⟩,⟨Z1922,(R (R Z6096 u54 54) u118 118),Z1922,Z1922⟩,⟨Z2965,(R Z7631 u116 116),Z2965,Z2965⟩⟩,⟨⟨Z247,Z4710,Z247,Z247⟩,⟨Z1268,(R (R Z5367 u22 22) u86 86),Z1268,Z1268⟩,⟨Z2140,(R (R Z6668 u54 54) u118 118),Z2140,Z2140⟩,⟨(R u127 Z3166 127),(R (R Z7751 u104 104) u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z482 u12 12),(R Z4888 u106 106),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R u76 Z1423 76),(R Z5567 u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2362,(R (R Z6999 u54 54) u118 118),Z2362,Z2362⟩,(R u127 Z3295 127)⟩,⟨⟨Z705,Z5166,Z705,Z705⟩,⟨Z1629,Z5804,Z1629,Z1629⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7331,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4018,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z973 18),(R (R Z5295 u84 84) u106 106),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1968,Z6292,Z1968,Z1968⟩,⟨Z3013,(R Z7667 u104 104),Z3013,Z3013⟩⟩,⟨⟨(R Z298 u86 86),(R Z4778 u84 84),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨(R u18 Z1302 18),(R (R Z5393 u22 22) u86 86),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2156,Z6735,Z2156,Z2156⟩,⟨Z3219,(R (R Z7768 u54 54) u118 118),Z3219,Z3219⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z5064 u84 84),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1481,(R Z5634 u106 106),Z1481,Z1481⟩,⟨Z2389,Z7067,Z2389,Z2389⟩,Z3378⟩,⟨⟨Z722,Z5192,Z722,Z722⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5826,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2645 u116 116),(R Z7357 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4254 u22 22) u86 86),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1070 u86 86),(R (R Z5324 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2027 u104 104),(R Z6474 u108 108),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3062 127),(R (R Z7687 u54 54) u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z353,Z4815,Z353,Z353⟩,⟨(R Z1336 u82 82),(R (R Z5410 u22 22) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2248,(R Z6832 u104 104),Z2248,Z2248⟩,⟨(R u63 Z3244 63),(R (R (R Z7815 u54 54) u116 116) u118 118),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R (R Z5083 u22 22) u86 86),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨Z1510,Z5719,Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),Z7124,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3460⟩,⟨⟨(R u79 Z746 79),(R Z5222 u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1796 100),(R Z5849 u106 106),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z2815 63),(R Z7396 u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z4378,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u88 Z1217 88),(R (R (R Z5345 u22 22) u86 86) u106 106),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2084,(R (R Z6563 u54 54) u118 118),Z2084,Z2084⟩,⟨(R Z3120 u108 108),(R Z7718 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u1 Z415 1),Z4856,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1389,Z5531,Z1389,Z1389⟩,⟨Z2344,(R Z6927 u108 108),Z2344,Z2344⟩,⟨(R u127 Z3263 127),(R (R (R Z7835 u54 54) u108 108) u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z660 79),Z5134,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1548 u86 86),Z5741,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u113 Z2525 113),(R Z7160 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3539⟩,⟨⟨(R u15 Z768 15),(R Z5246 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1892,Z5968,Z1892,Z1892⟩,⟨(R Z2884 u24 24),(R Z7583 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3864,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z940 u17 17),(R Z5282 u84 84),(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1926,Z6132,Z1926,Z1926⟩,⟨Z2984,(R Z7638 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R Z272 u22 22),Z4756,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1283,(R (R Z5371 u22 22) u86 86),Z1283,Z1283⟩,⟨Z2144,(R (R (R Z6684 u54 54) u108 108) u118 118),Z2144,Z2144⟩,⟨Z3190,Z7755,Z3190,Z3190⟩⟩,⟨⟨(R u76 Z486 76),Z4893,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨(R u76 Z1432 76),Z5573,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨Z2366,(R (R Z7019 u104 104) u116 116),Z2366,Z2366⟩,(R u127 Z3299 127)⟩,⟨⟨Z710,(R Z5173 u106 106),Z710,Z710⟩,⟨(R u88 Z1646 88),Z5811,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2575 113),Z7339,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4127 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u18 Z984 18),(R Z5299 u84 84),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨(R (R Z1974 u104 104) u118 118),Z6408,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R Z3017 u106 106),(R (R (R Z7671 u54 54) u104 104) u118 118),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4783 u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u18 Z1308 18),(R (R (R Z5397 u22 22) u86 86) u106 106),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2210,(R Z6772 u104 104),Z2210,Z2210⟩,⟨Z3226,(R Z7787 u108 108),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z555 79),(R Z5069 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1493,Z5650,Z1493,Z1493⟩,⟨(R Z2396 u106 106),(R Z7102 u108 108),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3395⟩,⟨⟨(R u15 Z728 15),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1735 u36 36),Z5832,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2671 u36 36),(R (R Z7378 u104 104) u108 108),(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4270 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1129,(R (R Z5329 u22 22) u86 86),Z1129,Z1129⟩,⟨Z2033,Z6492,Z2033,Z2033⟩,⟨Z3085,(R Z7694 u116 116),Z3085,Z3085⟩⟩,⟨⟨(R Z377 u24 24),Z4820,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1341,(R (R Z5414 u22 22) u86 86),Z1341,Z1341⟩,⟨(R (R Z2267 u12 12) u36 36),Z6838,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨(R u127 Z3250 127),(R Z7819 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z618,(R (R Z5087 u22 22) u86 86),Z618,Z618⟩,⟨Z1519,Z5726,Z1519,Z1519⟩,⟨Z2476,Z7131,Z2476,Z2476⟩,Z3489⟩,⟨⟨(R u79 Z750 79),(R Z5227 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1800 100),Z5854,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u127 Z2840 127),(R Z7470 u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4538,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R (R Z5352 u22 22) u86 86),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2121,(R (R Z6595 u54 54) u118 118),Z2121,Z2121⟩,⟨Z3124,(R Z7723 u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z440 65),Z4872,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1394,Z5536,Z1394,Z1394⟩,⟨Z2349,(R Z6964 u104 104),Z2349,Z2349⟩,⟨(R u63 Z3267 63),(R (R Z7842 u54 54) u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z689,Z5139,Z689,Z689⟩,⟨(R Z1552 u86 86),Z5748,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨(R u113 Z2529 113),(R (R Z7164 u108 108) u116 116),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3555⟩,⟨⟨(R u79 Z788 79),(R Z5253 u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1899,(R (R Z6023 u54 54) u118 118),Z1899,Z1899⟩,⟨(R u49 Z2921 49),Z7587,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z962,(R Z5286 u84 84),Z962,Z962⟩,⟨Z1933,Z6155,Z1933,Z1933⟩,⟨Z2992,Z7642,Z2992,Z2992⟩⟩,⟨⟨Z284,(R (R (R Z4768 u22 22) u84 84) u86 86),Z284,Z284⟩,⟨Z1288,(R (R Z5384 u22 22) u86 86),Z1288,Z1288⟩,⟨Z2148,(R (R (R Z6703 u54 54) u116 116) u118 118),Z2148,Z2148⟩,⟨Z3200,(R Z7759 u108 108),Z3200,Z3200⟩⟩,⟨⟨(R u76 Z499 76),Z4899,(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1442 u84 84),Z5587,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2370,(R (R Z7028 u108 108) u116 116),Z2370,Z2370⟩,Z3318⟩,⟨⟨Z714,Z5178,Z714,Z714⟩,⟨Z1655,(R Z5818 u106 106),Z1655,Z1655⟩,⟨(R u49 Z2597 49),Z7343,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4170,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z995 u24 24),(R Z5307 u84 84),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨Z1978,(R Z6424 u104 104),Z1978,Z1978⟩,⟨(R u63 Z3037 63),Z7677,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4790 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1320,(R (R (R Z5401 u22 22) u86 86) u106 106),Z1320,Z1320⟩,⟨Z2230,(R (R Z6777 u54 54) u118 118),Z2230,Z2230⟩,⟨(R u63 Z3232 63),(R Z7795 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5074 u22 22) u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1497,Z5660,Z1497,Z1497⟩,⟨Z2401,Z7107,Z2401,Z2401⟩,Z3417⟩,⟨⟨(R u15 Z734 15),(R (R (R (R Z5201 u22 22) u84 84) u86 86) u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u100 Z1751 100),(R Z5839 u106 106),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u113 Z2738 113),(R Z7382 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3691⟩⟩,⟨⟨⟨Z141,(R (R Z4290 u22 22) u86 86),Z141,Z141⟩,⟨(R u88 Z1158 88),(R (R Z5334 u22 22) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2040,(R Z6516 u108 108),Z2040,Z2040⟩,⟨Z3092,(R Z7702 u116 116),Z3092,Z3092⟩⟩,⟨⟨(R u88 Z385 88),Z4825,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1366,Z5510,Z1366,Z1366⟩,⟨Z2319,(R (R Z6875 u108 108) u116 116),Z2319,Z2319⟩,⟨(R u127 Z3254 127),(R (R (R Z7824 u104 104) u108 108) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z5108 u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1532,Z5730,Z1532,Z1532⟩,⟨Z2496,(R (R Z7135 u54 54) u118 118),Z2496,Z2496⟩,Z3498⟩,⟨⟨(R u79 Z754 79),(R Z5231 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),Z5860,(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116),(R (R (R (R u100 Z1865 100) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2849 127),(R Z7487 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4610,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R (R Z5358 u22 22) u86 86),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R Z2130 u106 106),(R Z6632 u104 104),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3151 127),(R Z7727 u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4879,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1399,Z5541,Z1399,Z1399⟩,⟨Z2353,Z6984,Z2353,Z2353⟩,⟨(R u63 Z3271 63),(R (R Z7847 u108 108) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z693,Z5146,Z693,Z693⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5793,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2534 113),(R (R (R Z7170 u54 54) u116 116) u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589⟩,⟨⟨(R u79 Z793 79),(R Z5259 u84 84),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1906,Z6052,Z1906,Z1906⟩,⟨(R u113 Z2946 113),(R Z7614 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27351 ok27351)
