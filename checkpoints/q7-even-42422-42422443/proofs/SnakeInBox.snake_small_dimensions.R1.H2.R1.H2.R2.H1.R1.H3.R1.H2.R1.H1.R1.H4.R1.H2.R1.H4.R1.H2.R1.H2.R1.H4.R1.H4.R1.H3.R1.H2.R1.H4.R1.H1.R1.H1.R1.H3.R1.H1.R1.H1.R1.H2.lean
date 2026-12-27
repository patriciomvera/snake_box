import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s20105 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 10469212184) (lf 57349) (lf 57349)) (node (lf 10773348927599102173218) (lf 122608834805830) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 14161584277) (lf 15570763880) (lf 14161584277) (lf 14161584277)) (lf 9445859000902036996286)) (node (node (lf 9740061023700435124228) (lf 786472) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1089971177395601554) (lf 101164197314568) (lf 1089971177395601554) (lf 1089971177395601554)) (lf 1990887) (lf 3244331)) (node (node (lf 9731956877) (lf 983136) (lf 9731956877) (lf 9731956877)) (node (lf 35738221977629) (lf 1044936278552674324) (lf 35738221977629) (lf 35738221977629)) (lf 13429788193594314408012) (lf 3162467)) (node (node (lf 33537319477269) (lf 122606955348004) (lf 33537319477269) (lf 33537319477269)) (node (lf 13356277897) (lf 97867675353126) (lf 13356277897) (lf 13356277897)) (lf 7986896951) (lf 1597492))) (node (node (node (lf 1335431) (lf 112155286732824) (lf 1335431) (lf 1335431)) (node (lf 22542605918217) (lf 1826924) (lf 22542605918217) (lf 22542605918217)) (node (lf 138003407790235) (lf 9002956967253887303740) (lf 138003407790235) (lf 138003407790235)) (lf 3162371)) (node (node (lf 11476787339) (lf 119853210615848) (lf 11476787339) (lf 11476787339)) (node (lf 11437512784544503480342) (lf 1044909887589253128) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 7852564549) (lf 3440961)) (node (node (lf 14161191059) (lf 138546787385396) (lf 14161191059) (lf 14161191059)) (node (lf 516155) (lf 91265639432228) (lf 516155) (lf 516155)) (lf 16040943791) (lf 3457393)) (node (node (lf 720662262378037388) (lf 122607895887910) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291233316286277107722) (lf 115459861659686) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 8255332443) (lf 14631329882))) (node (node (node (lf 4630683653) (lf 131951865233436) (lf 4630683653) (lf 4630683653)) (node (lf 1433647) (lf 828743704423596040) (lf 1433647) (lf 1433647)) (node (lf 12839492374438441861196) (lf 127556905664586) (lf 12839492374438441861196) (lf 12839492374438441861196)) (lf 3326221)) (node (node (lf 112709673787525) (lf 704564) (lf 112709673787525) (lf 112709673787525)) (node (lf 12886417590) (lf 103363488743436) (lf 12886417590) (lf 12886417590)) (lf 16040911047) (lf 3162443)) (node (node (lf 85771907383428) (lf 1004396184519131144) (lf 85771907383428) (lf 85771907383428)) (node (lf 12953526433) (lf 12348784676) (lf 12953526433) (lf 12953526433)) (lf 8255348851) (lf 3391869)) (node (node (lf 1269903) (lf 14966669354) (lf 1269903) (lf 1269903)) (node (lf 59928551710733) (lf 111062083518506) (lf 59928551710733) (lf 59928551710733)) (lf 68727329366109) (lf 1135019264605519907))) (node (node (node (lf 10134560903) (lf 85768350122012) (lf 10134560903) (lf 10134560903)) (node (lf 12886327440) (lf 828753600028393480) (lf 12886327440) (lf 12886327440)) (lf 1585337444088922144) (lf 3359007)) (node (node (lf 9731956871) (lf 138551351017536) (lf 9731956871) (lf 9731956871)) (node (lf 138001394393259) (lf 6567788569145960087572) (lf 138001394393259) (lf 138001394393259)) (lf 1925227) (lf 3539287)) (node (node (lf 6107144219) (lf 14966423564) (lf 6107144219) (lf 6107144219)) (node (lf 11953940561512599404548) (lf 111056849027108) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 68727597867109) (lf 10939449368)) (node (node (lf 4362346513) (lf 1004411581171810364) (lf 4362346513) (lf 4362346513)) (node (lf 999912930287337614) (lf 127555295051826) (lf 999912930287337614) (lf 999912930287337614)) (lf 1007735) (lf 918813493921382416)))) (node (node (node (node (lf 548871) (lf 85768349646872) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 14966931530) (lf 1368103) (lf 1368103)) (node (lf 2007189) (lf 12348915804) (lf 2007189) (lf 2007189)) (lf 8658067553)) (node (node (lf 9731907719) (lf 819750793317302312) (lf 9731907719) (lf 9731907719)) (node (lf 33538661834773) (lf 9002857859474782650376) (lf 33538661834773) (lf 33538661834773)) (lf 1925315) (lf 3506479)) (node (node (lf 10805715085) (lf 16912449656) (lf 10805715085) (lf 10805715085)) (node (lf 11658900736126696767540) (lf 9002857866071852417044) (lf 11658900736126696767540) (lf 11658900736126696767540)) (lf 7584211051) (lf 3211625)) (node (node (lf 51131384569869) (lf 122608700391460) (lf 51131384569869) (lf 51131384569869)) (node (lf 1908933) (lf 101166210580518) (lf 1908933) (lf 1908933)) (lf 16577781943) (lf 12885426211))) (node (node (node (lf 1597579) (lf 8053850136) (lf 1597579) (lf 1597579)) (node (lf 1333122667058085924) (lf 1099000918718709842) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 1126021967331803290) (lf 115461874925636) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3285391)) (node (node (lf 1155085) (lf 138546787385384) (lf 1155085) (lf 1155085)) (node (lf 101717107859607) (lf 101164465291276) (lf 101717107859607) (lf 101717107859607)) (lf 16443547845) (lf 3547567)) (node (node (lf 14161436819) (lf 981896875395989580) (lf 14161436819) (lf 14161436819)) (node (lf 1564859) (lf 909820588183601188) (lf 1564859) (lf 1564859)) (lf 1974385) (lf 3178869)) (node (node (lf 846764701413179532) (lf 1004413778718703654) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 120410282221707) (lf 1044926379995136038) (lf 120410282221707) (lf 120410282221707)) (lf 16980599003) (lf 1335416))) (node (node (node (lf 10000375941) (lf 85767678754844) (lf 10000375941) (lf 10000375941)) (node (lf 11142328850567594819598) (lf 8559955857719852957704) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12839492374438441746460) (lf 14093615186) (lf 12839492374438441746460) (lf 12839492374438441746460)) (lf 3522833)) (node (node (lf 7526974222789667537028) (lf 983092) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 12886417590) (lf 9395994636) (lf 12886417590) (lf 12886417590)) (lf 15503777959) (lf 3408207)) (node (node (lf 5838659603) (lf 1004406080123928584) (lf 5838659603) (lf 5838659603)) (node (lf 581699) (lf 909830483788398628) (lf 581699) (lf 581699)) (lf 7718199347) (lf 3383707)) (node (node (lf 1826967) (lf 1004413779524010034) (lf 1826967) (lf 1826967)) (node (lf 59929625468941) (lf 134151828045866) (lf 59929625468941) (lf 59929625468941)) (lf 114852675792889672658288700) (lf 119857706958938))) (node (node (node (lf 13355835527) (lf 1134992876326617116) (lf 13355835527) (lf 13355835527)) (node (lf 131954281660560) (lf 747672312182259720) (lf 131954281660560) (lf 131954281660560)) (lf 876647) (lf 3522847)) (node (node (lf 13892706443) (lf 13690994764) (lf 13892706443) (lf 13892706443)) (node (lf 7010609527555859234970) (lf 9002758786880050085908) (lf 7010609527555859234970) (lf 7010609527555859234970)) (lf 7181262891) (lf 3244381)) (node (node (lf 10537361547) (lf 1004400583371014164) (lf 10537361547) (lf 10537361547)) (node (lf 13758931077) (lf 15570108452) (lf 13758931077) (lf 13758931077)) (lf 13724936103172250681396) (lf 864780749122306076)) (node (node (lf 12953329821) (lf 1099000917242314812) (lf 12953329821) (lf 12953329821)) (node (lf 50033618214931) (lf 12617973820) (lf 50033618214931) (lf 50033618214931)) (lf 2105591) (lf 9664102416)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12482723864) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 14093639762) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12618104422856248573974) (lf 107764756545596) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 8658034753)) (node (node (lf 5033271307) (lf 6442876968) (lf 5033271307) (lf 5033271307)) (node (lf 64324987412501) (lf 882780301003620360) (lf 64324987412501) (lf 64324987412501)) (lf 8929278100447367282850) (lf 3424567)) (node (node (lf 1543675923) (lf 1135019264605519924) (lf 1543675923) (lf 1543675923)) (node (lf 139100906021021) (lf 127553281785876) (lf 139100906021021) (lf 139100906021021)) (lf 7449960495) (lf 3178861)) (node (node (lf 86322065875085) (lf 778276) (lf 86322065875085) (lf 86322065875085)) (node (lf 127556637982856) (lf 103365233573926) (lf 127556637982856) (lf 127556637982856)) (lf 1693423836756623476) (lf 13690830883))) (node (node (node (lf 872488965) (lf 981870486713860124) (lf 872488965) (lf 872488965)) (node (lf 10994736874783047434250) (lf 6124949611188743929864) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 53332555816989) (lf 134153572876356) (lf 53332555816989) (lf 53332555816989)) (lf 3350935)) (node (node (lf 9887797105876965343236) (lf 112161863598126) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 135801968418983) (lf 828753600296828940) (lf 135801968418983) (lf 135801968418983)) (lf 7986815079) (lf 3260741)) (node (node (lf 83417800140907063963435012) (lf 1135026961187078234) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1441187619047702560) (lf 846774590507466788) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 1657395039200723052) (lf 3252619)) (node (node (lf 188431) (lf 1004418176765280294) (lf 188431) (lf 188431)) (node (lf 8634058123378647646346) (lf 97867943788586) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 16846250203) (lf 13087014964))) (node (node (node (lf 1105927) (lf 918820091662532636) (lf 1105927) (lf 1105927)) (node (lf 11745419407) (lf 101164196855816) (lf 11745419407) (lf 11745419407)) (node (lf 778327) (lf 884828) (lf 778327) (lf 778327)) (lf 3326229)) (node (node (lf 918820095555379332) (lf 112162668904506) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 33539064422427) (lf 747678904554389524) (lf 33539064422427) (lf 33539064422427)) (lf 62129454243881) (lf 3195219)) (node (node (lf 100065692762246) (lf 14966390792) (lf 100065692762246) (lf 100065692762246)) (node (lf 1630403) (lf 1098981670956531748) (lf 1630403) (lf 1630403)) (lf 16577880275) (lf 1335363)) (node (node (lf 1318945) (lf 122607492759602) (lf 1318945) (lf 1318945)) (node (lf 112713499443340) (lf 1044936280565940274) (lf 112713499443340) (lf 112713499443340)) (lf 140754468946164) (lf 702640708586242064))) (node (node (node (lf 7305658333200028598407) (lf 426024) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 32439150206995) (lf 93467615510536) (lf 32439150206995) (lf 32439150206995)) (lf 942187) (lf 3260709)) (node (node (lf 7600842263877932630150) (lf 13825212494) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9224227823600260169882) (lf 6936777493816350752788) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 16846250155) (lf 3318163)) (node (node (lf 14698111123) (lf 1004413777510744084) (lf 14698111123) (lf 14698111123)) (node (lf 12027736550504854511682) (lf 7248511012) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16980549875) (lf 1335336)) (node (node (lf 352291) (lf 13154115652) (lf 352291) (lf 352291)) (node (lf 12470512453668770955282) (lf 1098981675520393276) (lf 12470512453668770955282) (lf 12470512453668770955282)) (lf 2056439) (lf 113259361976336)))) (node (node (node (node (lf 1335429) (lf 786456) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652258) (lf 1826908) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 51133398278171) (lf 12617220156) (lf 51133398278171) (lf 51133398278171)) (lf 17249050865)) (node (node (lf 9597722763) (lf 918839882200645672) (lf 9597722763) (lf 9597722763)) (node (lf 64324987297813) (lf 127552476479496) (lf 64324987297813) (lf 64324987297813)) (lf 7047258149) (lf 3277117)) (node (node (lf 5570453523) (lf 138546787303476) (lf 5570453523) (lf 5570453523)) (node (lf 1135012671898730652) (lf 801731996492808228) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 16175194343) (lf 3309933)) (node (node (lf 103914654638229) (lf 14966161444) (lf 103914654638229) (lf 103914654638229)) (node (lf 50033081278475) (lf 9002857875967457067046) (lf 50033081278475) (lf 50033081278475)) (lf 2056315) (lf 13825761358))) (node (node (node (lf 1409392645) (lf 105563585773596) (lf 1409392645) (lf 1409392645)) (node (lf 1053944579064422562) (lf 8559919828922833928200) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 68725987057741) (lf 13288439878) (lf 68725987057741) (lf 68725987057741)) (lf 3326217)) (node (node (lf 86321394720907) (lf 12482723892) (lf 86321394720907) (lf 86321394720907)) (node (lf 9076653869361651925158) (lf 97865930522636) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 16040927463) (lf 3211591)) (node (node (lf 10182836931262867980292) (lf 122608834625599) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1441222253865320480) (lf 103366441533476) (lf 1441222253865320480) (lf 1441222253865320480)) (lf 17248952553) (lf 3506553)) (node (node (lf 1319055) (lf 1004400584847409194) (lf 1319055) (lf 1319055)) (node (lf 59928551710789) (lf 103365502009386) (lf 59928551710789) (lf 59928551710789)) (lf 2072701) (lf 1080969474624847936))) (node (node (node (lf 4764803079) (lf 918820093944234012) (lf 4764803079) (lf 4764803079)) (node (lf 12953444497) (lf 74772964999176) (lf 12953444497) (lf 12953444497)) (node (lf 1585337444088922204) (lf 16375513196) (lf 1585337444088922204) (lf 1585337444088922204)) (lf 3490073)) (node (node (lf 5301723147) (lf 12885606464) (lf 5301723147) (lf 5301723147)) (node (lf 103916399648939) (lf 882786895388770324) (lf 103916399648939) (lf 103916399648939)) (lf 13282196222757368004648) (lf 3342675)) (node (node (lf 1261025489527685128) (lf 1004393985764278284) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1459221259950268482) (lf 1044942872669356068) (lf 1459221259950268482) (lf 1459221259950268482)) (lf 16309182643) (lf 1335320)) (node (node (lf 6509830173) (lf 1827000) (lf 6509830173) (lf 6509830173)) (node (lf 12322920488879339945998) (lf 9002857882564526833714) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 139105000128700) (lf 85771570872336))) (node (node (node (lf 13745036271621) (lf 13690830888) (lf 13745036271621) (lf 13745036271621)) (node (lf 102816619585683) (lf 9002812823478508863496) (lf 102816619585683) (lf 102816619585683)) (lf 1990885) (lf 3309863)) (node (node (lf 1224988445433233416) (lf 131956025983066) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 68723839311931) (lf 9002812830075578630164) (lf 68723839311931) (lf 68723839311931)) (lf 68727060930637) (lf 3473761)) (node (node (lf 8043618171440365453450) (lf 122605479362580) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 13893165191) (lf 93469628776486) (lf 13893165191) (lf 13893165191)) (lf 8121147507) (lf 11678277678)) (node (node (lf 1466531) (lf 1099000917779185732) (lf 1466531) (lf 1466531)) (node (lf 1728709) (lf 13289062470) (lf 1728709) (lf 1728709)) (lf 2023663) (lf 9664659472))))) (node (node (node (node (node (lf 90117) (lf 85765396856856) (lf 90117) (lf 90117)) (node (lf 10773348921001831055364) (lf 122608834936902) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 16443400341) (lf 1507436) (lf 16443400341) (lf 16443400341)) (lf 2105473)) (node (node (lf 9740061028098481635332) (lf 16107044904) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1089973376418857106) (lf 1098979473275912200) (lf 1089973376418857106) (lf 1089973376418857106)) (lf 1892547) (lf 3309867)) (node (node (lf 9731956873) (lf 16912449632) (lf 9731956873) (lf 9731956873)) (node (lf 68723839311925) (lf 1098979474081218580) (lf 68723839311925) (lf 68723839311925)) (lf 13429788191944845590604) (lf 3309923)) (node (node (lf 33537050976269) (lf 122607492284452) (lf 33537050976269) (lf 33537050976269)) (node (lf 1908935) (lf 9002812839971183280166) (lf 1908935) (lf 1908935)) (lf 7986798647) (lf 12215148598))) (node (node (node (lf 1597575) (lf 131948911951896) (lf 1597575) (lf 1597575)) (node (lf 57727112241189) (lf 16375513183) (lf 57727112241189) (lf 57727112241189)) (node (lf 1126021967331868874) (lf 1098981670956793916) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3187075)) (node (node (lf 11476885643) (lf 1135026961187029032) (lf 11476885643) (lf 11476885643)) (node (lf 101717107957927) (lf 9003056017858387312648) (lf 101717107957927) (lf 101717107957927)) (lf 7852564517) (lf 3473729)) (node (node (lf 12013723795) (lf 8043708269816829296716) (lf 12013723795) (lf 12013723795)) (node (lf 516151) (lf 91266713174052) (lf 516151) (lf 516151)) (lf 16040911055) (lf 3482023)) (node (node (lf 846764701413228692) (lf 1004406082137194534) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 120410416455883) (lf 11140825126) (lf 120410416455883) (lf 120410416455883)) (lf 8255135803) (lf 1335392))) (node (node (node (lf 4630814725) (lf 10469965852) (lf 4630814725) (lf 4630814725)) (node (lf 25841409253391) (lf 7231790284410349322248) (lf 25841409253391) (lf 25841409253391)) (node (lf 12839366271999406604316) (lf 13556875338) (lf 12839366271999406604316) (lf 12839366271999406604316)) (lf 3375377)) (node (node (lf 112710479126669) (lf 14630469684) (lf 112710479126669) (lf 112710479126669)) (node (lf 12886417590) (lf 107761535320076) (lf 12886417590) (lf 12886417590)) (lf 16040911015) (lf 3260747)) (node (node (lf 1237015) (lf 1004400582565707784) (lf 1237015) (lf 1237015)) (node (lf 17248559289) (lf 127555697704996) (lf 17248559289) (lf 17248559289)) (lf 7852679251) (lf 3416479)) (node (node (lf 1564827) (lf 1004406082942500914) (lf 1564827) (lf 1564827)) (node (lf 59929625468997) (lf 11409260586) (lf 59929625468997) (lf 59929625468997)) (lf 68727329366077) (lf 113262784593998))) (node (node (node (lf 11208302727) (lf 1134992876326535196) (lf 11208302727) (lf 11208302727)) (node (lf 16107700398) (lf 6936723444023752441864) (lf 16107700398) (lf 16107700398)) (lf 843877) (lf 3440927)) (node (node (lf 11745239183) (lf 113263388508236) (lf 11745239183) (lf 11745239183)) (node (lf 102816351084699) (lf 6936723450620822208532) (lf 102816351084699) (lf 102816351084699)) (lf 7449976939) (lf 3359067)) (node (node (lf 3959644179) (lf 122605478903828) (lf 3959644179) (lf 3959644179)) (node (lf 1679557) (lf 111057922768932) (lf 1679557) (lf 1679557)) (lf 68727597867061) (lf 13086933016)) (node (node (lf 6509830161) (lf 12617244732) (lf 6509830161) (lf 6509830161)) (node (lf 1071978770998050958) (lf 11946262578) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 974959) (lf 79171279978512)))) (node (node (node (node (lf 155659) (lf 327704) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 1004418179181199434) (lf 30239724216359) (lf 30239724216359)) (node (lf 16443285653) (lf 134152767570012) (lf 16443285653) (lf 16443285653)) (lf 8658067521)) (node (node (lf 79174032212100) (lf 927837185984806952) (lf 79174032212100) (lf 79174032212100)) (node (lf 64325524299827) (lf 7453367386077380771848) (lf 64325524299827) (lf 64325524299827)) (lf 1925283) (lf 3162419)) (node (node (lf 10805715081) (lf 112155958018100) (lf 10805715081) (lf 10805715081)) (node (lf 11658900734477227950108) (lf 107762072190996) (lf 11658900734477227950108) (lf 11658900734477227950108)) (lf 7584211047) (lf 3228009)) (node (node (lf 85835946946058649289785356) (lf 122608834625572) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1613961) (lf 1044936279760633894) (lf 1613961) (lf 1613961)) (lf 135805928259766) (lf 12886237248))) (node (node (node (lf 1335443) (lf 10469310492) (lf 1335443) (lf 1335443)) (node (lf 32438747488267) (lf 134155384815708) (lf 32438747488267) (lf 32438747488267)) (node (lf 9224371956382669815962) (lf 13154091076) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3293443)) (node (node (lf 42333143965709) (lf 131949449314344) (lf 42333143965709) (lf 42333143965709)) (node (lf 135802102669479) (lf 846753699786424332) (lf 135802102669479) (lf 135802102669479)) (lf 134155989721284) (lf 3178821)) (node (node (lf 1220629) (lf 981896877006602316) (lf 1220629) (lf 1220629)) (node (lf 1564855) (lf 11408850980) (lf 1564855) (lf 1564855)) (lf 62129856946281) (lf 3277173)) (node (node (lf 270359) (lf 11140587558) (lf 270359) (lf 270359)) (node (lf 8634058124478226456770) (lf 1044926380263669798) (lf 8634058124478226456770) (lf 8634058124478226456770)) (lf 16980598971) (lf 1597560))) (node (node (node (lf 13221601413) (lf 981870486713958428) (lf 13221601413) (lf 13221601413)) (node (lf 11745452199) (lf 9002677715489687502856) (lf 11745452199) (lf 11745452199)) (node (lf 1826911) (lf 14093746258) (lf 1826911) (lf 1826911)) (lf 3178773)) (node (node (lf 918813498284261508) (lf 16912449588) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1573049) (lf 127552744914956) (lf 1573049) (lf 1573049)) (lf 9076870068535266164902) (lf 3440975)) (node (node (lf 5838921751) (lf 1004410478170505224) (lf 5838921751) (lf 5838921751)) (node (lf 614467) (lf 12616957988) (lf 614467) (lf 614467)) (lf 16577896691) (lf 3441023)) (node (node (lf 1564815) (lf 11946156082) (lf 1564815) (lf 1564815)) (node (lf 112713566560397) (lf 846777896961278002) (lf 112713566560397) (lf 112713566560397)) (lf 114852675792889672121417788) (lf 1080983768276009050))) (node (node (node (lf 11208417415) (lf 9298239962830412316700) (lf 11208417415) (lf 11208417415)) (node (lf 16107700368) (lf 9002758780282980319240) (lf 16107700368) (lf 16107700368)) (lf 942183) (lf 3178789)) (node (node (lf 11745222791) (lf 131955086458956) (lf 11745222791) (lf 11745222791)) (node (lf 9224227824150620029098) (lf 6936741465019331723284) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 16040943819) (lf 3277149)) (node (node (lf 12550643867) (lf 1004406080929234964) (lf 12550643867) (lf 12550643867)) (node (lf 1630279) (lf 884772) (lf 1630279) (lf 1630279)) (lf 13724918087124272316468) (lf 89620667432988)) (node (node (lf 12953329809) (lf 1004411581708681284) (lf 12953329809) (lf 12953329809)) (node (lf 12470512453668972421186) (lf 103366441795644) (lf 12470512453668972421186) (lf 12470512453668972421186)) (lf 2105583) (lf 102264245534736)))) (node (node (node (node (lf 1106053) (lf 12885426200) (lf 1106053) (lf 1106053)) (node (lf 100617059360903) (lf 14966997074) (lf 100617059360903) (lf 100617059360903)) (node (lf 1794139) (lf 882808887232200764) (lf 1794139) (lf 1794139)) (lf 8657969249)) (node (node (lf 2885804043) (lf 837769590141796392) (lf 2885804043) (lf 2885804043)) (node (lf 33538661720085) (lf 111059801817096) (lf 33538661720085) (lf 33538661720085)) (lf 7315726437) (lf 3506487)) (node (node (lf 1812111379) (lf 113256140750900) (lf 1812111379) (lf 1812111379)) (node (lf 139101174472861) (lf 9932996628) (lf 139101174472861) (lf 139101174472861)) (lf 7449927727) (lf 3195245)) (node (node (lf 103914386186389) (lf 1826852) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 846767995585265702) (lf 1663051) (lf 1663051)) (lf 1693419988264583272) (lf 13691543628))) (node (node (node (lf 1409359877) (lf 85768349745180) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380117200906) (lf 828739306377019400) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 68725718605901) (lf 1044942872938086468) (lf 68725718605901) (lf 68725718605901)) (lf 3178761)) (node (node (lf 9887797112474236461066) (lf 113261375242286) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 135801968418967) (lf 6936723446222775697420) (lf 135801968418967) (lf 135801968418967)) (lf 7047274567) (lf 3293509)) (node (node (lf 10182728842672787832836) (lf 1135039055815114848) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1441222253865320508) (lf 11945787428) (lf 1441222253865320508) (lf 1441222253865320508)) (lf 1657395039200723048) (lf 3375481)) (node (node (lf 86441664369572614215221262) (lf 122606687322150) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 8634058124478159274122) (lf 12349423658) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16846250171) (lf 918839888039215168))) (node (node (node (lf 1006706695) (lf 8043699236229295472668) (lf 1006706695) (lf 1006706695)) (node (lf 16040452263) (lf 846751500763168776) (lf 16040452263) (lf 16040452263)) (node (lf 778319) (lf 16375513180) (lf 778319) (lf 778319)) (lf 3375385)) (node (node (lf 1171471) (lf 12483231802) (lf 1171471) (lf 1171471)) (node (lf 67623924949035) (lf 801722100888141844) (lf 67623924949035) (lf 67623924949035)) (lf 66527500754985) (lf 3227987)) (node (node (lf 13745439023113) (lf 122604674187272) (lf 13745439023113) (lf 13745439023113)) (node (lf 1663171) (lf 909834881834975268) (lf 1663171) (lf 1663171)) (lf 16577880243) (lf 10939924496)) (node (node (lf 2214830105) (lf 1099000916571226162) (lf 2214830105) (lf 2214830105)) (node (lf 13758972044) (lf 1098979476094484530) (lf 13758972044) (lf 13758972044)) (lf 1153060609606975676) (lf 9663873040))) (node (node (node (lf 1122313) (lf 12214255656) (lf 1122313) (lf 1122313)) (node (lf 63225878454323) (lf 8560054936911655288840) (lf 63225878454323) (lf 63225878454323)) (lf 106994141370981130044981282) (lf 3309861)) (node (node (lf 1187857) (lf 786518) (lf 1187857) (lf 1187857)) (node (lf 1548349) (lf 97866467393556) (lf 1548349) (lf 1548349)) (lf 15772246187) (lf 3375457)) (node (node (lf 12550627467) (lf 9932890132) (lf 12550627467) (lf 12550627467)) (node (lf 12027664488512300269574) (lf 127550597431332) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 16980549861) (lf 548904)) (node (node (lf 417827) (lf 14966882372) (lf 417827) (lf 417827)) (node (lf 16309248211) (lf 13154844740) (lf 16309248211) (lf 16309248211)) (lf 2056431) (lf 9664380944)))) (node (node (node (node (lf 1597573) (lf 16107044888) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 15570108511) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 67626072694811) (lf 127555966140476) (lf 67626072694811) (lf 67626072694811)) (lf 17249050817)) (node (node (lf 10403029131) (lf 927853678659469352) (lf 10403029131) (lf 10403029131)) (node (lf 11363716799950764785684) (lf 9127690248) (lf 11363716799950764785684) (lf 11363716799950764785684)) (lf 7852630117) (lf 3350935)) (node (node (lf 10134659219) (lf 119853210615860) (lf 10134659219) (lf 10134659219)) (node (lf 138551150198940) (lf 846767993437601828) (lf 138551150198940) (lf 138551150198940)) (lf 16175194319) (lf 3342701)) (node (node (lf 103914654638221) (lf 134155384815652) (lf 103914654638221) (lf 103914654638221)) (node (lf 58829979607051) (lf 107763280150566) (lf 58829979607051) (lf 58829979607051)) (lf 8389615731) (lf 1335382))) (node (node (node (lf 2483134469) (lf 112160655638556) (lf 2483134469) (lf 2483134469)) (node (lf 1053937981793255562) (lf 666607514057605128) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 53332555702301) (lf 134153707094086) (lf 53332555702301) (lf 53332555702301)) (lf 3178765)) (node (node (lf 112709673787531) (lf 12885426228) (lf 112709673787531) (lf 112709673787531)) (node (lf 9076653869361651925142) (lf 12349177868) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 16577798375) (lf 3260743)) (node (node (lf 10182836931263069331460) (lf 666607518017028104) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 12953559225) (lf 107764488110116) (lf 12953559225) (lf 12953559225)) (lf 140753663541480) (lf 3539321)) (node (node (lf 1564833) (lf 1004410480452206634) (lf 1564833) (lf 1564833)) (node (lf 42336231399437) (lf 8560136020396645777450) (lf 42336231399437) (lf 42336231399437)) (lf 68727732084845) (lf 927853684363739212))) (node (node (node (lf 2617368583) (lf 9298077833243826683932) (lf 2617368583) (lf 2617368583)) (node (lf 16174817455) (lf 74774038741000) (lf 16174817455) (lf 16174817455)) (lf 1585320401457348640) (lf 3391773)) (node (node (lf 5301723143) (lf 12885688384) (lf 5301723143) (lf 5301723143)) (node (lf 103916399648923) (lf 9932406804) (lf 103916399648923) (lf 103916399648923)) (lf 16175145191) (lf 3359063)) (node (node (lf 1269787) (lf 1004410478438940684) (lf 1269787) (lf 1269787)) (node (lf 1459208065340948484) (lf 107759387836452) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 9224480056519836713138) (lf 548888)) (node (node (lf 2214797329) (lf 127556168122472) (lf 2214797329) (lf 2214797329)) (node (lf 12322920488879339913230) (lf 107764085456946) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 140754468896956) (lf 7084252365015470014480))) (node (node (node (lf 22541666164741) (lf 13825065000) (lf 22541666164741) (lf 22541666164741)) (node (lf 133603213631667) (lf 846777894142705672) (lf 133603213631667) (lf 133603213631667)) (lf 1876163) (lf 3326247)) (node (node (lf 1224996691971784716) (lf 14630715482) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 33539064504349) (lf 846777894948012052) (lf 33539064504349) (lf 33539064504349)) (lf 110016824881924623630630988) (lf 3490145)) (node (node (lf 1286173) (lf 122605479493652) (lf 1286173) (lf 1286173)) (node (lf 1035941177349128326) (lf 8560054953404329705510) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 8121147495) (lf 426019)) (node (node (lf 29139809902597) (lf 1004413780866187334) (lf 29139809902597) (lf 29139809902597)) (node (lf 2007251) (lf 13557497930) (lf 2007251) (lf 2007251)) (lf 2023647) (lf 138548129792016))))) (node (node (node (node (node (lf 155653) (lf 864776894657298456) (lf 155653) (lf 155653)) (node (lf 88255274414891845003001860) (lf 1099000917913403462) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 2007237) (lf 16376070260) (lf 2007237) (lf 2007237)) (lf 8658067577)) (node (node (lf 9740061028098951421958) (lf 983080) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 8929061901273685835922) (lf 103363220307976) (lf 8929061901273685835922) (lf 8929061901273685835922)) (lf 1892515) (lf 3359023)) (node (node (lf 88520417976457) (lf 16107110512) (lf 88520417976457) (lf 88520417976457)) (node (lf 68723839311901) (lf 103364025614356) (lf 68723839311901) (lf 68723839311901)) (lf 13429788193594314358860) (lf 3342691)) (node (node (lf 51129237020685) (lf 12819300388) (lf 51129237020685) (lf 51129237020685)) (node (lf 1630345) (lf 882806693175001126) (lf 1630345) (lf 1630345)) (lf 7986667575) (lf 12483584058))) (node (node (node (lf 1204363) (lf 105559559241752) (lf 1204363) (lf 1204363)) (node (lf 57727112241161) (lf 16376389748) (lf 57727112241161) (lf 57727112241161)) (node (lf 999919527894007962) (lf 108864805060676) (lf 999919527894007962) (lf 999919527894007962)) (lf 3195139)) (node (node (lf 13624369291) (lf 131948912312360) (lf 13624369291) (lf 13624369291)) (node (lf 101717107957911) (lf 81373255860236) (lf 101717107957911) (lf 101717107957911)) (lf 6778560549) (lf 3506497)) (node (node (lf 12013756563) (lf 927853679867445324) (lf 12013756563) (lf 12013756563)) (node (lf 516143) (lf 1098969576328445988) (lf 516143) (lf 516143)) (lf 16040911023) (lf 3506545)) (node (node (lf 846764701413228684) (lf 1004410480183771174) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 113813212455051) (lf 127554489745446) (lf 113813212455051) (lf 113813212455051)) (lf 16980599027) (lf 1597536))) (node (node (node (lf 9463472261) (lf 138548935098396) (lf 9463472261) (lf 9463472261)) (node (lf 61026049810471) (lf 81372987424776) (lf 61026049810471) (lf 61026049810471)) (node (lf 12839492374438441861148) (lf 134153975529546) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3457297)) (node (node (lf 112710479093893) (lf 786484) (lf 112710479093893) (lf 112710479093893)) (node (lf 12886417590) (lf 111060070252556) (lf 12886417590) (lf 12886417590)) (lf 16577781959) (lf 3293515)) (node (node (lf 3691192343) (lf 105015709597704) (lf 3691192343) (lf 3691192343)) (node (lf 9445602264933595545760) (lf 12348915748) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 7852679219) (lf 3506557)) (node (node (lf 1826971) (lf 1004410480989077554) (lf 1826971) (lf 1826971)) (node (lf 51132458639373) (lf 127554758180906) (lf 51132458639373) (lf 51132458639373)) (lf 68727329235005) (lf 119859854393430))) (node (node (node (lf 13355786375) (lf 981870487116922908) (lf 13355786375) (lf 13355786375)) (node (lf 16107552912) (lf 91268592222216) (lf 16107552912) (lf 16107552912)) (lf 876645) (lf 3473695)) (node (node (lf 13892722831) (lf 13690912844) (lf 13892722831) (lf 13892722831)) (node (lf 138001260109979) (lf 91269397528596) (lf 138001260109979) (lf 138001260109979)) (lf 7315742795) (lf 3391835)) (node (node (lf 6107389979) (lf 1004393986301149204) (lf 6107389979) (lf 6107389979)) (node (lf 1876165) (lf 14093533220) (lf 1876165) (lf 1876165)) (lf 66528306044981) (lf 10940022812)) (node (node (lf 6510092321) (lf 14966816828) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998018190) (lf 134152364916786) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 115457138689183988937637950) (lf 1134986279256391696)))) (node (node (node (node (lf 548875) (lf 100059182333976) (lf 548875) (lf 548875)) (node (lf 56628003282983) (lf 122609103372362) (lf 56628003282983) (lf 56628003282983)) (node (lf 134154513055892) (lf 134152767570028) (lf 134154513055892) (lf 134154513055892)) (lf 8658034801)) (node (node (lf 1138699) (lf 105557411659816) (lf 1138699) (lf 1138699)) (node (lf 29140480991253) (lf 107761266884616) (lf 29140480991253) (lf 29140480991253)) (lf 1990851) (lf 3309875)) (node (node (lf 720655664502898824) (lf 981896874993221684) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 106115557187741) (lf 111060607123476) (lf 106115557187741) (lf 106115557187741)) (lf 7584211023) (lf 3309929)) (node (node (lf 85837127663781805736280084) (lf 122609103093796) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15637979273) (lf 1098979475289178150) (lf 15637979273) (lf 15637979273)) (lf 66528440393833) (lf 12885450816))) (node (node (node (lf 1597587) (lf 819740897712603164) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 134155384815724) (lf 58827831894059) (lf 58827831894059)) (node (lf 53332555817037) (lf 127556503011396) (lf 53332555817037) (lf 53332555817037)) (lf 3318163)) (node (node (lf 9887580933094851559428) (lf 11677368366) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 135802102669463) (lf 9395535884) (lf 135802102669463) (lf 135802102669463)) (lf 1892455) (lf 3195205)) (node (node (lf 29139004497941) (lf 9298140910026889052236) (lf 29139004497941) (lf 29139004497941)) (node (lf 1564847) (lf 1044928579017981988) (lf 1564847) (lf 1564847)) (lf 70926084186217) (lf 3309941)) (node (node (lf 270351) (lf 12819152934) (lf 270351) (lf 270351)) (node (lf 8043708269824413548682) (lf 9003056034351061729318) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16846315739) (lf 16912769148))) (node (node (node (lf 13221666949) (lf 864776896805077020) (lf 13221666949) (lf 13221666949)) (node (lf 11745452175) (lf 765686706262540296) (lf 11745452175) (lf 11745452175)) (node (lf 794719) (lf 134154512400466) (lf 794719) (lf 794719)) (lf 3277077)) (node (node (lf 918820095555379338) (lf 138550679928886) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 1531963) (lf 9396125708) (lf 1531963) (lf 1531963)) (lf 1908841) (lf 3457359)) (node (node (lf 12282159251) (lf 1004411577682149384) (lf 12282159251) (lf 12282159251)) (node (lf 680003) (lf 103360267517988) (lf 680003) (lf 680003)) (lf 16846332147) (lf 3473791)) (node (node (lf 1826959) (lf 14966734898) (lf 1826959) (lf 1826959)) (node (lf 13758972100) (lf 882806693980307506) (lf 13758972100) (lf 13758972100)) (lf 139105067245757) (lf 131952334995552))) (node (node (node (lf 13355901063) (lf 1134992876326813724) (lf 13355901063) (lf 13355901063)) (node (lf 1466419) (lf 828755799051681800) (lf 1466419) (lf 1466419)) (lf 843843) (lf 3195173)) (node (node (lf 13892706439) (lf 13691191372) (lf 13892706439) (lf 13892706439)) (node (lf 9224227824150620029082) (lf 93468420816916) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 16040943787) (lf 3293533)) (node (node (lf 14698127515) (lf 1004410478975811604) (lf 14698127515) (lf 14698127515)) (node (lf 56630687948871) (lf 16375513124) (lf 56630687948871) (lf 56630687948871)) (lf 13724936101522781798452) (lf 1080953531236483100)) (node (node (lf 303139) (lf 1004413780731969604) (lf 303139) (lf 303139)) (node (lf 12470404365078690807826) (lf 1044938479991849020) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 2105567) (lf 105562780467216)))) (node (node (node (node (lf 1138821) (lf 13690830872) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 753727) (lf 127005875364007) (lf 127005875364007)) (node (lf 51133398278219) (lf 909830484996472892) (lf 51133398278219) (lf 51133398278219)) (lf 8657969217)) (node (node (lf 2885902347) (lf 927841584031383592) (lf 2885902347) (lf 2885902347)) (node (lf 64325524299813) (lf 909801898767892488) (lf 64325524299813) (lf 64325524299813)) (lf 7852597349) (lf 3359035)) (node (node (lf 3422724115) (lf 6443155508) (lf 3422724115) (lf 3422724115)) (node (lf 105565801365660) (lf 134150351650836) (lf 105565801365660) (lf 105565801365660)) (lf 7449731119) (lf 3244397)) (node (node (lf 103914386186381) (lf 122609640030244) (lf 103914386186381) (lf 103914386186381)) (node (lf 50033081294923) (lf 8560136018197622521894) (lf 50033081294923) (lf 50033081294923)) (lf 1693423836756623464) (lf 13690830915))) (node (node (node (lf 2483101701) (lf 1134992876326158364) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 7231754255613330292744) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133398229021) (lf 111063962566726) (lf 51133398229021) (lf 51133398229021)) (lf 3211529)) (node (node (lf 9887797112474035109892) (lf 11677728814) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135801968320663) (lf 8560036924712169029644) (lf 135801968320663) (lf 135801968320663)) (lf 7047274535) (lf 3342661)) (node (node (lf 10182836931263069331474) (lf 14965792804) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 11806492703664705601568) (lf 1044932977064558628) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 1657395039200706664) (lf 3424633)) (node (node (lf 1319067) (lf 122606687453222) (lf 1319067) (lf 1319067)) (node (lf 1679437) (lf 1044936280029069354) (lf 1679437) (lf 1679437)) (lf 16846119099) (lf 981890282822516800))) (node (node (node (lf 1543577607) (lf 918820092333621276) (lf 1543577607) (lf 1543577607)) (node (lf 131403384971407) (lf 882780298319003656) (lf 131403384971407) (lf 131403384971407)) (node (lf 1827035) (lf 15570141288) (lf 1827035) (lf 1827035)) (lf 3408153)) (node (node (lf 3154255887) (lf 138550948364346) (lf 3154255887) (lf 3154255887)) (node (lf 94905178124558541550665754) (lf 101165002162196) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66528037642281) (lf 3277139)) (node (node (lf 18143619751945) (lf 1099000913752653832) (lf 18143619751945) (lf 18143619751945)) (node (lf 1728707) (lf 13153894436) (lf 1728707) (lf 1728707)) (lf 16846315731) (lf 107212048089104)) (node (node (lf 2214830097) (lf 122608835559494) (lf 2214830097) (lf 2214830097)) (node (lf 112713499443340) (lf 103366038880306) (lf 112713499443340) (lf 112713499443340)) (lf 1153060609606975676) (lf 79168327057424))) (node (node (node (lf 22541129293831) (lf 12482723880) (lf 22541129293831) (lf 22541129293831)) (node (lf 92487031301390908245950482) (lf 828760197098258440) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1892581) (lf 3326245)) (node (node (lf 9346855575561) (lf 16107044950) (lf 9346855575561) (lf 9346855575561)) (node (lf 35738222026805) (lf 801722103706828820) (lf 35738222026805) (lf 35738222026805)) (lf 1126030764498567338) (lf 3408225)) (node (node (lf 14698111115) (lf 14966489108) (lf 14698111115) (lf 14698111115)) (node (lf 12027736546106338197510) (lf 1099005860212703268) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 138554908754148) (lf 10939170856)) (node (node (lf 1368227) (lf 1004418178778546244) (lf 1368227) (lf 1368227)) (node (lf 14698569875) (lf 107764488306756) (lf 14698569875) (lf 14698569875)) (lf 2056415) (lf 119856431841296)))) (node (node (node (node (lf 1138823) (lf 983064) (lf 1138823) (lf 1138823)) (node (lf 1035927981061849222) (lf 15571083368) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 104576584825608357357895706) (lf 12617351228) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 17248952513)) (node (node (lf 11476770955) (lf 112156629106728) (lf 11476770955) (lf 11476770955)) (node (lf 1499191) (lf 134149546344456) (lf 1499191) (lf 1499191)) (lf 7315693637) (lf 3375425)) (node (node (lf 10403094675) (lf 1135026961187029044) (lf 10403094675) (lf 10403094675)) (node (lf 138551351550108) (lf 882796790993436708) (lf 138551351550108) (lf 138551351550108)) (lf 16175194287) (lf 3285391)) (node (node (lf 103914386137229) (lf 1004396186532397094) (lf 103914386137229) (lf 103914386137229)) (node (lf 99739700883462732043010058) (lf 108862791794726) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8389615707) (lf 1597526))) (node (node (node (lf 4630618117) (lf 119857237147676) (lf 4630618117) (lf 4630618117)) (node (lf 1053944578863022218) (lf 6124985639985762959368) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 68725987057693) (lf 115462277578826) (lf 68725987057693) (lf 68725987057693)) (lf 3244301)) (node (node (lf 112710479093899) (lf 13690830900) (lf 112710479093899) (lf 112710479093899)) (node (lf 9076653869361651826838) (lf 1044936278015803404) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 15638257863) (lf 3293511)) (node (node (lf 10537312403) (lf 1004384089891045384) (lf 10537312403) (lf 10537312403)) (node (lf 12953559201) (lf 111063023042596) (lf 12953559201) (lf 12953559201)) (lf 1990771) (lf 3187075)) (node (node (lf 1826977) (lf 1004411579963850794) (lf 1826977) (lf 1826977)) (node (lf 59929625469003) (lf 9002857878166480322602) (lf 59929625469003) (lf 59929625469003)) (lf 68727732084797) (lf 112163272966220))) (node (node (node (lf 4765048839) (lf 9298086840443081441308) (lf 4765048839) (lf 4765048839)) (node (lf 16174669969) (lf 1098953083654012936) (lf 16174669969) (lf 16174669969)) (lf 12987084341976450695200) (lf 3490077)) (node (node (lf 5301985295) (lf 131954281152576) (lf 5301985295) (lf 5301985295)) (node (lf 138001394393267) (lf 1044916484390027284) (lf 138001394393267) (lf 138001394393267)) (lf 16175145189) (lf 3424599)) (node (node (lf 1946378251) (lf 1004411577950584844) (lf 1946378251) (lf 1946378251)) (node (lf 11953940561512599404548) (lf 13288128548) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 2007157) (lf 1597464)) (node (node (lf 4362346521) (lf 134152767569983) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717255) (lf 108863597101106) (lf 131405532717255) (lf 131405532717255)) (lf 1056887) (lf 7526974222785304559632))) (node (node (node (lf 22541666230281) (lf 704552) (lf 22541666230281) (lf 22541666230281)) (node (lf 837769598262853778) (lf 891813890416492552) (lf 837769598262853778) (lf 837769598262853778)) (lf 1876131) (lf 3522857)) (node (node (lf 1224996691971784712) (lf 138553095848026) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 68723570860085) (lf 12349243412) (lf 68723570860085) (lf 68723570860085)) (lf 13429788193594314408036) (lf 3514795)) (node (node (lf 15944730714125) (lf 1099000914557960212) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630405) (lf 828760199111524390) (lf 1630405) (lf 1630405)) (lf 8121147479) (lf 1335348)) (node (node (lf 55528894308389) (lf 13288333382) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728661) (lf 14094368850) (lf 1728661) (lf 1728661)) (lf 1958111) (lf 79170608988176))))) (node (node (node (node (node (lf 90119) (lf 918820090991050776) (lf 90119) (lf 90119)) (node (lf 10773348927598900822020) (lf 13556768842) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1613973) (lf 127555697705052) (lf 1613973) (lf 1613973)) (lf 8658067569)) (node (node (lf 9740061028098951421956) (lf 16912449576) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 33538661834789) (lf 8560136001704948105224) (lf 33538661834789) (lf 33538661834789)) (lf 1990891) (lf 3457327)) (node (node (lf 9731940489) (lf 138554572243056) (lf 9731940489) (lf 9731940489)) (node (lf 68723570810909) (lf 8560136008302017871892) (lf 68723570810909) (lf 68723570810909)) (lf 1957999) (lf 3178857)) (node (node (lf 51131384569877) (lf 122608163455012) (lf 51131384569877) (lf 51131384569877)) (node (lf 15637995657) (lf 12349390886) (lf 15637995657) (lf 15637995657)) (lf 16577880247) (lf 13087752250))) (node (node (node (lf 1335435) (lf 981896874993221656) (lf 1335435) (lf 1335435)) (node (lf 57727112224777) (lf 122609640243282) (lf 57727112224777) (lf 57727112224777)) (node (lf 1126021967331868826) (lf 111063828348996) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3219847)) (node (node (lf 13624500363) (lf 8053850152) (lf 13624500363) (lf 13624500363)) (node (lf 135802102669491) (lf 747674506507878412) (lf 135802102669491) (lf 135802102669491)) (lf 16443580645) (lf 3522881)) (node (node (lf 14161240211) (lf 981896874993303628) (lf 14161240211) (lf 14161240211)) (node (lf 1581247) (lf 846770192460890148) (lf 1581247) (lf 1581247)) (lf 16040714415) (lf 3539313)) (node (node (lf 846763051944411276) (lf 1004411579695415334) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 129207314784459) (lf 11140956198) (lf 129207314784459) (lf 129207314784459)) (lf 16980599019) (lf 16107462768))) (node (node (node (lf 10000343173) (lf 918820090991247388) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567594852366) (lf 666607517815701512) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12839492372788972978204) (lf 1044946171472969802) (lf 12839492372788972978204) (lf 12839492372788972978204)) (lf 3490065)) (node (node (lf 702640716170477700) (lf 16107044916) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1515702) (lf 115458116829196) (lf 1515702) (lf 1515702)) (lf 16577781927) (lf 3359055)) (node (node (lf 5838675991) (lf 122607895642120) (lf 5838675991) (lf 5838675991)) (node (lf 565315) (lf 134152767569956) (lf 565315) (lf 565315)) (lf 8255332403) (lf 3359103)) (node (node (lf 1237135) (lf 1004411580500721714) (lf 1237135) (lf 1237135)) (node (lf 59928551661581) (lf 11409391658) (lf 59928551661581) (lf 59928551661581)) (lf 68726792364093) (lf 131954482479190))) (node (node (node (lf 11208351879) (lf 9298140883638609985564) (lf 11208351879) (lf 11208351879)) (node (lf 131954281660560) (lf 747672311108517896) (lf 131954281660560) (lf 131954281660560)) (lf 942181) (lf 3490079)) (node (node (lf 11745222795) (lf 119860458373196) (lf 11745222795) (lf 11745222795)) (node (lf 138001260044443) (lf 8560036929110215540756) (lf 138001260044443) (lf 138001260044443)) (lf 7315742763) (lf 3490139)) (node (node (lf 10537361555) (lf 1004396185324437524) (lf 10537361555) (lf 10537361555)) (node (lf 1613957) (lf 753700) (lf 1613957) (lf 1613957)) (lf 13724936103172250681444) (lf 13087506460)) (node (node (lf 10805813393) (lf 1004418178241675324) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 882808893406216252) (lf 1728595) (lf 1728595)) (lf 2105595) (lf 95667175669776)))) (node (node (node (node (lf 286739) (lf 426008) (lf 286739) (lf 286739)) (node (lf 88859811084653856798556166) (lf 1099000918181838922) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12618104422856248672278) (lf 7453367414664683094076) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8658034785)) (node (node (lf 2885787659) (lf 119852807651368) (lf 2885787659) (lf 2885787659)) (node (lf 64324987412517) (lf 882780299929878536) (lf 64324987412517) (lf 64324987412517)) (lf 1990819) (lf 3391797)) (node (node (lf 1204243) (lf 112156629106740) (lf 1204243) (lf 1204243)) (node (lf 139101174472891) (lf 9932865556) (lf 139101174472891) (lf 139101174472891)) (lf 7584210991) (lf 3342697)) (node (node (lf 85837127663781805736280076) (lf 516132) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1908873) (lf 7453331373773036159014) (lf 1908873) (lf 1908873)) (lf 70926621122665) (lf 13087801408))) (node (node (node (lf 7158066364012550996100) (lf 85767678656540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10994736881380318601250) (lf 630578717038575624) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 68725987057755) (lf 13154222148) (lf 68725987057755) (lf 68725987057755)) (lf 3326211)) (node (node (lf 81000833945388945089052676) (lf 105564793733166) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617327796375) (lf 1044912086343516172) (lf 100617327796375) (lf 100617327796375)) (lf 7449944167) (lf 3227973)) (node (node (lf 29138736029701) (lf 1135019264605683788) (lf 29138736029701) (lf 29138736029701)) (node (lf 1581121) (lf 101167015542820) (lf 1581121) (lf 1581121)) (lf 1657386792662171752) (lf 3342709)) (node (node (lf 516129) (lf 14966636582) (lf 516129) (lf 516129)) (node (lf 8634004080183119200394) (lf 6936777505910978658346) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16846315707) (lf 16913031292))) (node (node (node (lf 882786900221427845) (lf 7600977378459460927516) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 16040452267) (lf 801715503818375176) (lf 16040452267) (lf 16040452267)) (node (lf 778331) (lf 15570108508) (lf 778331) (lf 778331)) (lf 3293461)) (node (node (lf 918820095354028164) (lf 105565599039546) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 33539064487979) (lf 134149814779916) (lf 33539064487979) (lf 33539064487979)) (lf 66528037642343) (lf 3162451)) (node (node (lf 12282159239) (lf 9127583752) (lf 12282159239) (lf 12282159239)) (node (lf 1614019) (lf 1044938474622779428) (lf 1614019) (lf 1614019)) (lf 16443662515) (lf 3506559)) (node (node (lf 8191210140627507527822) (lf 1004418177570586674) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 112713499443340) (lf 12349489202) (lf 112713499443340) (lf 112713499443340)) (lf 141304224719037) (lf 138549404860512))) (node (node (node (lf 13356032135) (lf 11677319208) (lf 13356032135) (lf 13356032135)) (node (lf 32439284441139) (lf 6936741458422261956616) (lf 32439284441139) (lf 32439284441139)) (lf 843811) (lf 3227941)) (node (node (lf 13892968591) (lf 138552156323916) (lf 13892968591) (lf 13892968591)) (node (lf 9224227824150619963546) (lf 828760197903564820) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 16846250187) (lf 3342685)) (node (node (lf 12550627475) (lf 1004411578487455764) (lf 12550627475) (lf 12550627475)) (node (lf 47834057990151) (lf 127550328897572) (lf 47834057990151) (lf 47834057990151)) (lf 13724936103172250566708) (lf 327715)) (node (node (lf 319523) (lf 13153894463) (lf 319523) (lf 319523)) (node (lf 12470512451469747699730) (lf 103366441926716) (lf 12470512451469747699730) (lf 12470512451469747699730)) (lf 2105535) (lf 112159850332176)))) (node (node (node (node (lf 1204357) (lf 14630469656) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 778332) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 67626206978131) (lf 9002920938456868274236) (lf 67626206978131) (lf 67626206978131)) (lf 8657838145)) (node (node (lf 5033517067) (lf 918836583665713192) (lf 5033517067) (lf 5033517067)) (node (lf 64325524299797) (lf 9127559176) (lf 64325524299797) (lf 64325524299797)) (lf 7047258181) (lf 3244349)) (node (node (lf 5570207763) (lf 131948912230452) (lf 5570207763) (lf 5570207763)) (node (lf 138551351550138) (lf 765703198936973348) (lf 138551351550138) (lf 138551351550138)) (lf 16175194347) (lf 3260781)) (node (node (lf 88521223348365) (lf 14966030372) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829979639883) (lf 846767996659007526) (lf 58829979639883) (lf 58829979639883)) (lf 1693423836756607080) (lf 13691805772))) (node (node (node (lf 4630585349) (lf 10469408796) (lf 4630585349) (lf 4630585349)) (node (lf 837765199679471754) (lf 76974940848136) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 68725718605853) (lf 13288308806) (lf 68725718605853) (lf 68725718605853)) (lf 3293449)) (node (node (lf 9887797112474236461060) (lf 138550143057966) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 7010591510958326464662) (lf 828760197366693900) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 6912794663) (lf 3162439)) (node (node (lf 10182836929063844724740) (lf 122606687084582) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11806492703664705601568) (lf 1098976173398310948) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16175194345) (lf 3449251)) (node (node (lf 1319063) (lf 1099000915765919782) (lf 1319063) (lf 1319063)) (node (lf 51132458688581) (lf 1098979475557613610) (lf 51132458688581) (lf 51132458688581)) (lf 9298289549712696230074) (lf 105564055797824))) (node (node (node (lf 2617319431) (lf 8855355975473992138780) (lf 2617319431) (lf 2617319431)) (node (lf 8781505959233624260750) (lf 9127100424) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1827023) (lf 134155988795496) (lf 1827023) (lf 1827023)) (lf 3424537)) (node (node (lf 5301739535) (lf 112163071557696) (lf 5301739535) (lf 5301739535)) (node (lf 94905178124558541550600218) (lf 846758097832935444) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13282160193960349040680) (lf 3293523)) (node (node (lf 1261025489527685140) (lf 122604942032908) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1613893) (lf 107758314094628) (lf 1613893) (lf 1613893)) (lf 16846315699) (lf 286744)) (node (node (lf 4362346525) (lf 1507423) (lf 4362346525) (lf 4362346525)) (node (lf 13758922892) (lf 8560136024794692288562) (lf 13758922892) (lf 13758922892)) (lf 140754468946108) (lf 864770297587499024))) (node (node (node (lf 22541666164743) (lf 12885426216) (lf 22541666164743) (lf 22541666164743)) (node (lf 92487031319405306755432466) (lf 97865662087176) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 1925349) (lf 3162407)) (node (node (lf 18143082815497) (lf 14630518874) (lf 18143082815497) (lf 18143082815497)) (node (lf 35738222026781) (lf 8560090972305744085012) (lf 35738222026781) (lf 35738222026781)) (lf 68727060930667) (lf 3440993)) (node (node (lf 14698373275) (lf 1004418175557320724) (lf 14698373275) (lf 14698373275)) (node (lf 12027736550504384708614) (lf 6936741474914936373286) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 2023543) (lf 112161125400616)) (node (node (lf 1400995) (lf 122608700719172) (lf 1400995) (lf 1400995)) (node (lf 1089990970752647314) (lf 1098986073566904388) (lf 1089990970752647314) (lf 1089990970752647314)) (lf 2056383) (lf 9664462864)))) (node (node (node (node (lf 1204359) (lf 16912449560) (lf 1204359) (lf 1204359)) (node (lf 8486322024707295297670) (lf 884831) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 120410684874907) (lf 134153036005436) (lf 120410684874907) (lf 120410684874907)) (lf 141304157569216)) (node (node (lf 13624254603) (lf 1135019264605519912) (lf 13624254603) (lf 13624254603)) (node (lf 11437512784544503578646) (lf 1044909887320719368) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 7315693605) (lf 3408193)) (node (node (lf 12013707411) (lf 131948912312372) (lf 12013707411) (lf 12013707411)) (node (lf 532543) (lf 11140382756) (lf 532543) (lf 532543)) (lf 16040943823) (lf 3375473)) (node (node (lf 6936696433977169445004) (lf 1004400584578973734) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99740291179273090748661770) (lf 111061815083046) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 8389615675) (lf 14631067738))) (node (node (node (lf 2483200005) (lf 10469769244) (lf 2483200005) (lf 2483200005)) (node (lf 8633913991695749628042) (lf 6567707497755597504520) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 68725718491165) (lf 13556744266) (lf 68725718491165) (lf 68725718491165)) (lf 3293453)) (node (node (lf 86321394720901) (lf 13825065012) (lf 86321394720901) (lf 86321394720901)) (node (lf 9076653868811560468630) (lf 1098979473544347660) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 15638257831) (lf 3342663)) (node (node (lf 10537312389) (lf 1004393985495842824) (lf 10537312389) (lf 10537312389)) (node (lf 17248559293) (lf 1507364) (lf 17248559293) (lf 17248559293)) (lf 7986913395) (lf 3219847)) (node (node (lf 1269911) (lf 11409285162) (lf 1269911) (lf 1269911)) (node (lf 51132458688525) (lf 107763548586026) (lf 51132458688525) (lf 51132458688525)) (lf 70926889558109) (lf 1080976071694614604))) (node (node (node (lf 9597689991) (lf 981870486714236956) (lf 9597689991) (lf 9597689991)) (node (lf 16174817425) (lf 6272640657369000624136) (lf 16174817425) (lf 16174817425)) (lf 12987084341976450695200) (lf 3522845)) (node (node (lf 9731956875) (lf 12885884992) (lf 9731956875) (lf 9731956875)) (node (lf 103916399583387) (lf 1098959680723779604) (lf 103916399583387) (lf 103916399583387)) (lf 131957033582820) (lf 3490135)) (node (node (lf 3959660571) (lf 9396019212) (lf 3959660571) (lf 3959660571)) (node (lf 1459221259480481796) (lf 13556596772) (lf 1459221259480481796) (lf 1459221259480481796)) (lf 68727597867123) (lf 13086654488)) (node (node (lf 6509830169) (lf 1004410481660166204) (lf 6509830169) (lf 6509830169)) (node (lf 1071978770998051014) (lf 11946131506) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 1056879) (lf 9664004112))) (node (node (node (lf 79790579942186610048679940) (lf 14630469672) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1089973376620322978) (lf 12349145096) (lf 1089973376620322978) (lf 1089973376620322978)) (lf 1925351) (lf 3162411)) (node (node (lf 1224996691971768328) (lf 16107044960) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 68723570860061) (lf 101165002620948) (lf 68723570860061) (lf 68723570860061)) (lf 13429734148749317144652) (lf 3539297)) (node (node (lf 18143888187405) (lf 122606686879780) (lf 18143888187405) (lf 18143888187405)) (node (lf 15637995717) (lf 6936777503711955402790) (lf 15637995717) (lf 15637995717)) (lf 8121147447) (lf 548916)) (node (node (lf 10773132748219717271556) (lf 1004418178912763974) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 16443400389) (lf 1507420) (lf 16443400389) (lf 16443400389)) (lf 1958079) (lf 79171280076816))))))
set_option maxRecDepth 524288 in
private def p20105 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1884008445f83b2113422f86f50e86196c0af818d0e82167c2e486f30e921a5414882d4994707b424d8ca285ab0c8416a42d786420b5a207c451081d1046228841087b7114c1ed439d86960e721d0c34b07410fc61a683f088bb113422e4459889a116222dc44d08b535260fb8d489a830ca46a04c8388aa320a693c3271a4d34b62f98d2c9a5707d46954d6383c6342a667c617199d344e2748d128d0b0d4c3424cf186a633c267ac55919e933761a98cdc9ac3127c6564c9183f23242670c35319c133161a48cc499b7115466d4257865a095a11bc1f7046d08ee0fb823a847307dc11c442388aa108a1d9c35307650eb61a983ac87570d4c1d54c6383f2318a1f0c45707c10f7e22b83de87cb115c1f242b986560ae215ec32b05790afe19582be85e30ca417842eb86520baa174c32905d108760fa821c843307d410c421f83ea087a11ec1f7047909f60fc827c850307e414043f786aa0fda10bc1f5042d0ade19582b685770cac15d428583f20a1213fc1f904fd0a0e0fc8282847f07dc11f437b86a20dea1d7c353075d0ec61a983b0868b0c9c1a24c658a363192215c4550855109e22a8426884b1154212442988aa10a262ec35318b903ae1a880ea9a3b07dc68e41a983f206a2280c1f50a01357e0238d2f0281357625385749ab7055c6acc6f70caf1cdc32b4d5780820d7a6aac1391aa7343c1af4d51894e137c6a7c4810ae91b7e37e86de8d231cdc3484d4d8ad6352e1af86b30e59352612680a10475351e327872c81d701bc264837a81cf03ac073802e86bf0d1c1af4d458906008c10d46ff8b52175232fc1d90dfe0634354865e9a8707946684d418b560baa230c44d08c134fe28c8517092134f637b87358e6e1cd269dc4bf09bd34e60318d37808e022a69ac5e90be21742699c347008204dc687835e99a3113430b845d19a20cda698c04918fd0bb619482ec9a5f007c0454d2d8bd6175a695c063043934a626384c30c0109d60f98274999b18646664d278c360d12692c0830e1b1c3431bc6f10c6d348e0fa84bf0431348606a824885df0ca41774d1f82d6069268ec4f3014e08f268dc6050ac61722292c5250a42124268cc1f1011e08ca68bc49706bd345601e83609a2707c404b823286c312741b04623878e1274273834703e2023c01e86228d671bc4359464f8de2193a688c5390a6e1802649c347078a06146498cc91a1f1ad4328c69b0ca116de23f84810b6d319e2648c669a1b186c2eb43358c160cd2685c44d0c26117a684c49b006a3292683c49b0b86140a682c49f09ce07c40478cad0462340e63a866a9a030d4422b837a99ff025c118468b8e7a1a2a67ec8e909f2240a67dc0e502192e165c28221167533e667b8c2f0942316267bc49b093a30c267ac12907ed0a7e191829e99e718d43564ccf863e333a1aec03706b933c604f83ac8d0b05b40b483ac83971d2434241bb8376072c0864cef8dea33b63a1865a8b4b169c2d2849081a310c447340cd819a0054068421b83ea086a670c09f075d319e0fa8c6687770eec6178ce1184d0eee67683bb07722b32676cc43078e2b12675c22116d533a65468a9b07722a4a673c4a709bd33962d485d699c7058420e4ce187820ee45614cdf8a1e14ca1f1c45701de0f8a66ec09f0761336e2d683f3084d33665468a9b078e28da66bccd7185e0f145664cd787860f245614cd5959231441e38c2a99a711340f28ccf08be334635286fb8dfa1bea667c1e5067116ce19485b3199b145c3004ccb88aa0ca42da8600835315640948280834f069c0da81a8996311cc658850299930a4408a8138998f12641024cc5896e01741bb4cc3844233061018cbf81021cfe33686358e7e18d265ec5ab0c0132ee30c85d099731c543374cb7844e080a65ac5c10792140a659c6b70d550d661a3835899631c4439e8700995f17042b64cad83da00ec1034cab89ca13fa654c045020e032a653c17b027132960f68ca3852a081a650c34706c1327e27384fe993b031c0c88197039d326e1ae850319331abc38ac7310e2904160cd8105018d325e14a8c958b8615b233fcc950cfd18a6314872b0ad9188e119867f0c461aac1b046c18d82325639e86aa9927128402083609923155c2da8282991f045c09c4c8d89460a641034c8b869a150c08b83f08c9b04e4338871d0c993226360873d0c75321e0a3857d02b21654642c6590dfa1ce2641c5a9084d31fe04e80c68a0b0d4c63f4501897e0aa4035821c88cb14142328500990313941de850298ff13cc05383ae98fb0274125823a98ef0504012811b0212031a08dc11d0236073a33bc68b0e7a1ca22edcc770ced0f8e29383e28bb317642f385da98bf07e462f467b88ae0f8a318c6310cf51af637886bc8d8b1b1433f4c7b8bca14cc3a387490e3d31e639e86c08d6f188c35b4c778e7a1c1a63ac73d0cfd31ce19d82ca8dab18a436a470989660dd2313c6270e111ae631386b898e318b434146c58e7a1c42316c62d0d8931be39e86768d031cc43404c6d8df21916391864498d7053c0a6802e98d316a40b6842698cf01bc10e4c6588aa0e8c1f14337863e0cda631c11f050131861e18a9698bf047c2a7828098bb05a40b683b098b706e40e081a4840707b41014bd398b62f4c1458295165d2f4e5a3828717a5316e59c8bcb051e2fc21adc34706b5) (ReplayFast.packedGroup 6 0x1cfc1014e3188a603740d94e2f86560cb46914e2d893e081c65c8c809c5719cc31f80b486e312cc1b84e29812e13a41d04e27812202d2706c32d064e3832712c1290ab20a12711c71509f9388670c80b09c2f0ca41968e169c3f153c13f4e1d811e02d270dc2cf1a33139c68c4e198c7a19ba70bc09d046d38562598e1380b20dda708c56b1c1f1c143384e0d8a76098a705c3210b3e19a2704c04306b2168c10145538aae154a703cafd180a0a6459f41ff807e07fa292c5710ae614926d8c0dd1b6137860f180d71bc2118232cc0c303ce0692329c57d028e183c0ef81570ca6196436d8739082216541b584cd072138160bb85b5084d380e06f80e1005d38066be83389bff10b41ca8c3e9b7f078c6df4dfd86c610326fdc1e308c137e60a3857d081d33f667e88fe99df07640b0843119dd37de2be8df30e721bec36f84610356103a47ec83d11fa10c4422483d885e10f441e4d1589aa34526fac1df02b137ce2be85909be310e421d842d10cd37be3078da183be368219ac1dd06060cd26f6c32902d6073a6f5c16b05dd0da6062836907ad33b66768ddf005d161629380ef07c9052e0a585849aeb07946ba4d9f875205dc6cf82ee8dcb1b9407d4d6783c6359c07e4de9808a031a669c44d028e334c2304de39bc605c413e4de780ae08426f1c1a91bc609fa6f2c4f10479378e2ab84269bc30f6436686f89bbf059c09e81a09bbb047c13e4ddb86aa0d4c2124dd9836203f22c2c585053d0ea61d481750851375e00f81408cab375c0ac418b8caa062a6ebc6570cb5375602480c688bf10f422f4dd38162374632086b49b9f189c3564dc181863702044c1a718b606940868047011236e22c1c583067137360238ccd005d372e666808a9b931a8419c431f8c2e0c7a6e3c40b0bb1367e11d823709e6367a6e2c6dd0ded169e2d3823c9b8718642eb4a659532295c1118a649b83069c2ec840b07ad197619b818f831e19743524dbf81ae03ea6dec5a306bd36ee36d86f308c136e60b38169005d36de0b681a48dcb191433146c98dca1b226dac167027a068a37fc5e90be2175a201c6ff0806068a6d9c3951b6314541ec45538aa618026d7c515048d36b626c8dab8c4e19b26d4c03d016932760ea8c9d031b0bfc0c64da78c1211722e5c3370b96369638e869e9b471c0436e84109b4311846ac815899db031409f81a099a3189c3894c93840a168e33a86b4883b168c1ca841c8d2b0cdc2c1cd2102b1144e63582bc885703741ed42d783ae10f466842d58b6a10aa0c6c59f02be0c8421e860903b2113437986f50d2a33b438e82d705aa06340c785cb0b92324c04784e70a8a045405584ff0e2231d43458473046209d42c185130cd135c62868d709b3f05dc2144cdb99b633726cec5710ba1366e25f8d9887470e8c1e64d9980c6086a6cbc51d0a75365625f821a9b27051c0ac4d9182da10a26c7c50d07b136360e0810c9b17167420e4d89844e2a6a6c3c49f1b0b35846c1ccb90a0535961d183e28a6b3594298452f8a6a177c2974d818c2a0cda6bfc36307ad35f632386a49af707946bcc617066e35de35286fb08c135d630b83369ae70e0c29d4d7181ae0f626b7c64501f935b639085329ad7027c0674cef831e33bc22e4d698d4e1c9a32acced0ca9359e32286f908c1359667f84609a4319643524d1781a603f268ac50d0a6533fe37d872499c71b1c32142498a2a0922324c0fd0c9214ca66ac6d50d61334e31786f2999b017c03081ce999318ac33246498c921c9a663c51b07c9330e02280c7196b00740454caf8a3614ea652c0d701f932763048c9b887a117264bc1290ab20a0a649c5c90936172a63bc04918ed32360248c9c98fb0d1c64d474f806a330a3a6c49b195d1d2e2518c968e93126c65a431f863e334a3a3ccd719a91d0e1e38d148e8300dc68b473d8b4e333239bc3251a410cd618f833486c30d1c1b0435d868e0d72398c04119251cae2748cfe8e47113c671470986921c2237ec03f19191bc62518ca48dcf07b46634105808a0412354c04119910e7e0fb8c7c83ff07b40ff4339863e0ce2123c325048d08be0f8822e846707c4119423183e208c21b8c34906e10dde1a4837685430c8c150421183de0842107c1ef041d0926192824884ef0d2c1cf420583da0812100c1ed0401081e0f6820683e707cc13b4333863e0cca198c31f06610fbe1a683ee86e70d241b9437586920dd21f5c34d07d50fb61a683ec883b113c20e43d988a60f62330c6a90cc11a9e35486a68cfb1aa433e46498d5219220d9c6fd0365197637e865c8d371bf437346478dfa191a32cc6fd0cb1004634d80108ceb1a6c33a46418d36190231cc69b0c7118ae378862a8ddb1bc4376463f8de218fa36bc6f10dad1c8639187208d9b1c8c36646878e461a1a36ec7370db91c763a187408dcb1d0c372468f8e861a3a334c7490cd118be3a4862e8dc71d2437146db8e921b6a363c7490d8d1a563a486948e0b1c7439546eb8e3a1baa34cc71d0d311ba639886e88d2f1cc434b463d8e6218f2239c73d08e5188639e86208d9f1cf436745e58e9a1792381c74f0bc91c063a585e48cd31d1c2f244738e0211ca333c70508e5199638184728367199c0d946638cca06ca330c6690365196e33181b28c5f19840d940118c5e0042315c62b0021189631280108c43)) (q (ReplayFast.packedGroup 6 0x24fe22b894d01d624fa4bcc04908ae03ac4d1819d0281259e22b89d501d626824acc45712b125466378632879f115c1e74947813a08ea4a0c19d1d1d20f6083808a8e9f0a8c13f471b88aa115c04f83b28c4707c42498e2e888728b451585c713d10c6e0ab8d21066d003e221800f1d46259c38d8a1d12f20f2405481bd038a068427380af09261d3c4be840512da00f43118c7d059a16e42e3831b12d51d3e1e484e703e21cfc2e0896d07f225dc1a6874e88871c6c221800f143a3a8c4c08997107a101c4c4483d8792139c0478493068e00f439f899b07fa26543a186230d561ad435782cd0d9e190438a8eb5016a140c4c184371cc9209e4de80eb13391f062048a008e9f150c658473f868e1d2464c87428e37110c4cc47198a8615aa221c44314411b0e01281408bfb015c3a7444392ea1b0c00784430bf91ace35a8641016117f622a8457075611fc1d68025003a00547518a1d0bfa17b429d86b307922862359c03b09321c64339863f0d66387465087c113e6209c4f2471989ce00ec24c82030ace088c38d87190c7e38740bd81408e3702a42fa81bd038a140c4a889d9135e16e410d8e71028234e412c82f1062e0692221c6c30076287424c83b5088605ec70e86410d6a328431dc36313e5110e1da86c309ce003c01d8a1d09321cfc2218e1d0c76190463a871b1a32140c16685b913ca0c644ec4443801e110c361482789ce023c01d8a19107a1c4438c8c750c7e209a41ec74908162892413c2310162090407989d9067609a2221c73f143a27941da84e70932110c28188271431110e273808f007612642fa81c90bda17ec388871b18ea19d468c82310406159c166824104460c5418d833b0ba226844a38eb500c6110a413c455086e20f447b473f876a3a8c2fa81c505e60bbc047803b0f8238ac39f8a251d6a27323e0c18914311b0e0078ea313811b0608f81408d5b04640f945bf9b9e0d7a107c4b500ae08941074567893232da26cc4990405110e15d8216879f12d4259897f01d6262a1dfcdd119410dbe19d826a801f003c4ba40af88ae12d4259896501d625ba007c40714320efc0548a1d0bea17b41fe800f068e125c01e83c5015e0dbc5058a0f0a863284355839d08e617441ea8a0d0b821f021cec457096a12cc4d480eb13f50dbe50e849706de0f1401e89ad0d8232821b7c3fd142502be1fe80af1416139451340af815e28220a4c3e906de1882057c3bf09ca28b423883bf1432003c1e2803d143a125c65086ab0d9e10541f883eb0292043c63c8091073a393c27486ad0c4e1ac437587050d6a190427084690152264c22183cf0ace171426c89431292250405782d9002a08f226cc497044e13621e7c3cf08aa24a4329882688870244054845500e6011c05783cf125237bc41340af8ace16fc0a0817b015e110c332c0d71acd003e1fe8a1d13da27e44fa84950a8626947438415069626b4361862d0daa199400783f0934b115c25a84b3134a03ac4f54eb986d60e42743c4e513ed280622b89b701d628124d9c4551d0d25c622b84b5096626cc0758a00877f10244bc8971077e25ea75bc4991959393e20a8e64877f02441df8a1d0926139475b897707fe25b401e8ca10d561ad43578c790c821c5472783a09d6f13941a589ad18f21aac3a1840512d93ad62a7811f0505393e0488e4e9d670a8c62f4d2f802e34ba758ce1d1ba20d82757c7350e013ab602e84b706e9351e2a18d47191d3aae307845d1d5334f42ca465b8dba196a753c0651a0139a631486b0908f243c423843112190c6619d83188b4732842d18e689d4b121c1fb4ea388aa115c05384f307653a862a782829d3f007406340db81b2036c3104e9d8e6a165274dc45519e93a662fa85ed0ba13a5e21888269d2b17d42f685d69d27047c748c2bf058d351e6a3856c9b5f03746d74e8f86760c72746cd0f026535b66b683389d1733fc2994e898bfa17b429d4d6d9ada1a8a6d2cda50b913a1e09083f699eb0d5467a495d853208124acc95d01d62562742c5b502ee0bba2e5c60b0b3a172a728c49d1ca13a0e21c85911a7a117265ec61919793a066e784d69b1b06d46c64e7f897e39c273ec24b043526b604883bf135939ee73d828f052228ea73dca3f0532293a36bc48704791a3636b868c9cf317e429d4e2b89460a5471582069cef16a42114e7589e60ec2739c4b300b20dd2738c2a30439379e25a8de69cdf12cc26c469785460a02185c20706161a5c3374a35807600d451a4e6d83e61aa417f856c9cd71294734c043040d399e72f85908cbb075c32e4e65823215241f84e63801607ca730c2f91175397e353873a9cbb0cac19382c09cb710541f846318c621ad272cc17b019d395e637820e9cab005c01280ca9ca700740654e519942326427f4e0d802e00940674c958a86325265cc329065637723a4c4e70e9126b620a83a08bff32e427f45ef8bfe17bc4d68e0c9c9f02d421b8c809c9b020438684d69c9712cc26b473f9c361a0c31f8e1c83ff1cfc0ff4e2d8b8e38b2724c2050b463282723c19d019d391635e86649c87051c6f98e41990a055a71fc4870ae938f60218e3c843f0ca4195832d043d38f66de8204843f09fc13e8481003e087a058c08f016138ee31384d69c7336f41014e379b56135a717c4e708e526b671789ac9c6b12646d686e69c67) (q (ReplayFast.packedGroup 6 0x1eae18388388f4b0fcc4d2471d8eb21d7424845dd8f521eac24845978f461e9424845938b2e17742c944598c12116237ac0f1039d116621c84588bc31bdc37a87350e3a16442f08d1a8d93028411d441d883a1b244ff4695828e1a52753c0731d71390672085909ab7183c230445b9ab6116a32fc65f08b91f8e0ef81db0fc522ae30788aa9c5f259c5b68adb05222cca525ca4b1c5d062e0a3818a9d3f0c3c1414e8f8256103231ac1bf057d189604086350c49062e096818a9d0f15f42084e818c2611820c5c1d30316055a386c0590e1a392a73ec6171b41321664281589cf7171c2e18c0a9ce30c046a14e65806a159c02c8cbe9caf183c0ac8c850b21388e72b866a9b670c442eb4ae99c4619ba570cae1051e2ba253cc1251b65292e73d8a4b051a29e272fc03f0405353614c85a288bf182422f4b718c2633ba34ac1dd0d292d8e04d8d4c816702cc5b18b5b076e2dc272dc06f043538e602b8cf29c6312d410785db8bb6135a717ce7b14b938ae0ee8e0f866e397c2ca4de787ce37f26ddc5631be536ce16d8282853f077c2bf81450c1e118437b86570d221cd414f8157052216426d1c60f03be11826cfc0131d3d35ae1488b189a9b06540634b5780922d5a35ecc9906c119e633c86bd1989351e04d8195019d34ce0198a549a57356c2304b6182360502386c70d01012d5e0ce8141004a031a5a9c6db118102de7548460816702cc5ab83bd16a502ce1dc83c316c1000e05b8003016533ce01b808119e60d72680cd3d08c123567578594919f233c18182f511a9233e46782fd11c1334e04e80ca998f23bc17e88d0997b048c140495192a2020265bc045019532560a38da099273a0465046e1822a1b82399c7330b2131f600e823a98d3028c11d407f806a01fa60ac1df19a5304e24e8c7c981f0a5c64a4a358b6a367a22fc2fd08bd1d8e0ec8762854312641504a2b8076080a507c4971aad28361948cbc94030c9471849ff81ba36ca20ec165083927ee25289e08acf00d42b349f5844a379a4f6c04314691d0e1a387428e830d1c3a0472b83e21caa37ec1ed0df927a60728cc693cb115463449e1808632824edc4b3096a2e724e7c49706b9273602583cb1ad5168e25285a28463023c27382308113079c04449c1897212ec30049a7897e39f214fc57f053d26960b68426934317e42f9855b1a7d26760df81b70341265e27583b280d301a40e7497983ce03840e7497194e228dc54d8d0514ad259e4b3828d05322f924b3cb15051e2bca4acc5ef0446276a03fc2211c6601fa4a6c553050524fe22b80e5039d1d8e218845c8ec31d843b184909273075c0f081dd0fa124de37486d2924f249c1e183b91829249e60983bd181d244e5878b670532314a430c51f0921168e02185a290bf027411e48518bd617cc2e8482983d20d12413c60f1be51f0601f82991a8d1b862a282748db7183c0ef8dbb1bf11a4e14c82911305198622a843b0862249a32dc45510a2217c21688608c9b045c72d4639822e04544e7459d8a9e15d22c7c03f0c9a08122b5c19d1a6112c60218e38895f37cc237c6db0e6511b623984e10e35118e3078cee8833265c0c3898687df0fbc4c1829313850fbe1468289130d04ce19d81328127011404943cf804a005c063439d83da1bf4681872a82ab0cec1614137852e244a099c2a3058503660ce8dd48127018c41e4053895a12d425980d900a624fc753813312ea0f3c09b8093051e1f0209bc4ad096a12cc029893f12ce3a9c4e64133896a12cc029893f01b212b44d383cf051a024c4e08966815f0a8c140801f1ce1014e06c84b3096a13340298a01015e003c4ba8959079e012414782950126047c0a0819d12f22782057c4b3096a014c09b8a008127115c4d04053896612d425789a5006e24dc258846308d611b4237844b08ae102405783fb06be25c44a686ab022e1b3c1f783f1082a10641ce8ea3026605540a984110dc2198402986210126209a099c4b509660fec4a6897108d610240578117095e269401b846306be1aac36783f108320fbc35a86390ca224dc258844b026610c42b584d3105115ae043808303aa0154029865b082112be25784b3096a04dc2028a00826f036414c83ce81b312cc25a80d9134a0e2c49f8137095f101c4ba4137896612d43498a0101b2269449b84b1095e118c235844b00660f3c150866b0ce619c4367864f0e0a04dc1fc894c826f045c1f7813707e215ac2b681470b1e16746d14913830e17146a3469381b210144d242a1844e081206cc9e9008212cc25a89370962118c235846d08de12b42258457127228041af86ab0d6a1b3c328869301d634041c28051127e0a844cf8e9b129a045c1f883ef1a6604e43108161028e10440aa891301b2196a349c9e90082118c4ce84b3096a24e4500835f0d561a2c258846b095a269c4f28d2b127e0a844e3854f0502007c10e42a180820d7c35586cf0d160454699827502a60a8434983fb0dbe253420883ee93cb0a7415189c7022a09d249cc9e9008227941e7493788ae24e4075893693cb118c23589e493d312cc25a846308d625d41e78409008628044f2cd4d06be134c64949d59c1e08124e6c9a71383018c73849bd807e04da4d6c6af13531c5427d49a1938e03ac4cf499d896a12cc4b3494d88ae26c407589fe9227115c489843112e1) (ReplayFast.packedGroup 6 0x3cf628d83de9bb705b46ed4f3b9d42325c0928c82966f0ed42d14adf8b462fca569cad3052a2be2569cb3715be0a2c5694b3785120a5c59b465f83b210c432f488f885a223a37ac09b0de912c625284b09c7f11dc71f4ef38d8e10aa5adc3b917f52d667798ef516b6124c5ac4e3b8cda11a471d4f39847608dc27882ec9e6f189c7894f35833a3ae2799cadd05122cd2798c04119413cbe07280df075d3cb624b84b51925398e1678e63046538f62528e3c9e1f146c76a4d5b81ca3c3a6a9c1e31ab52f666a98004814f029c279823a96130f245ef4af1851e0a5414c8af095f32be4146829317b12be6584828715f135f66be80f89ccb089c7324e1b9c360a1c63a866b1ac13cae1378bca82e305c41fa8424835b094410d40ff83ce068a07cc0f9035a03fa500c60d0d421a8c39a87211402165232ec60b02c210dc32e4f298b0e3c9e16582bc9b9f373c3a04f25844a1652791c5ab1a193b2611b80a11d913a2e3098e8b1ae53c867908ace924f249c60e4275823209d2790cc31078e316278fc3c716d5386601d82071c3202b278ec47f08ee137a78dc48308f6137a78cc48508fa137a77bc1f71ded3c5e6dc819e9e2b127c2ff8eee9e2712d426b450389ce140a310c1f1011e188251cc1ef1471374e6e9835c93ab128c4ea8ef09cdf0f2c02580c89b57126411385671b5639ba711ce2304051b9606a86e492b30cec2e9417582ea2562783c0451e0d3c460bb85b505d925660b8802e8b63256424842d582ee0b522d6c5ad0b621242787c51b0cf53c3607283e486df14a41b74f0b813e032a784c24104c90fae2a1844f08a20faa49bc44f08a2150c220893707d51106227844d08813c1e04f802e88831704220437188a611441b84cd599aa0fb62278451022e0fb270ac6b71c29058e63a80950466058c31042758a9209d2782c4e5074137167408dc5082113f62e1849b09f93c0e0ed807d190d39d60538e749e03006401380ca9a07340c1034de585c237922aac55304fd15462aa85510c01153625f821c8a9715342a586009dff16ac1784efd827a04fc073424981ba092209ac617026914c628685309c0307847004efb8afa1652743c1e100fa380670080fc9cfb01f473e4dfb828e3a1a6b9c6131bf528062f1853288371454192844f0d421a9434e86dd140219a420d840e92b3009c1d8408793d2146c30c8d72810b25644c24001810e00040424eb1878e3ac277cc4c50c013bde0fa82569cc30d4c1a783cc9aef22e473088ca915317cc2f3853a8277136c26e85a4826b07946bb40058276001409a4833915210dc41947c189461f02607c49b181d3bd62528ef48fb7076c3ed442b8a2a10aa150c03505413bbe24f8a2a8f4b16b43d24eeb8b52364272dc4c91cb505261a481489d0718147414ee38a4e146c1314e499dd63a026c0cc01170e088c59f4d6998062aec1e38bf288bb183c22e4d4b89f632641ac46b38d663282690c16d0cb133ae5c88b4b0446306a0acc1591a420cc2031c0631ddd2eae052841f02f12ea62528b7380863922591c04100862b6a590cb55156b2e6c1118c2c954312840208d4b0add296652c8b21044e08845d444c38986086254fc49900b232fa534cba719d62a6a52dca5b17562dcc1108aa094b72a7c52d822314d12a7e1138b2288b7077c22d4a679b0235a47714a5994ce29641118a9e955f2abc1108ab496df08845c6495180ae254251cc05d199128c6518822314712a9e5578225154d2c865b78225164136f673584a5008636f2591cb23044a2dca77ac49d092e2dca779c499093e12946194eef8986086a58ec2211ddd29ce2a2856c94ab2d6458e822514a9297e539822314bd3bc62a1856c950f3bc45438a530446298a778cef1169e089458d4ef18442089c5ca4eed84423bb2412c2f710492dee5c38b3f044229fa596cc01170e089453f4a659de2299258bcb2d044a089c58b4b2d965a08845bd4ef19de208941138b1e9de32da41108ba49ddf015c65f4eed80ae127c65fc035197e0812521c03f14852e7624f82049013016402b8b9c8d3f202434f4eeb8c263a2a412c15f0cb91a7e34f88249dd315f470747cb8032009c067476d9a861db421887ca9dcf185419c4ee5894a3822771c6150a6135de6bb8cce8a6b184c29a4ee1817603046354edf836e071c08648098d3e07740eb88089a03183c68088269dbb01741084c85828e32146f94c9b8c0a326a76dc29316291f6e0ee81d30fb502de307857d016d38ce71980828d5b15143564d9d8be617ac6ce4ed997ca0a1c5b64ed796962f541478c1e9dab13041bd4ed38a9e0a02768c0e507c1383e3088e0e9c5703840384cc1806a3302426c6111c551a7e0f281d903be2012347c68f0d3d209641281d3109910fe21f843712513afe2b98850831f075c180818f1d7d3b3e27583ae8137026c04c81ce9d9b049416d827c9d9713b411d4ec98146073a763c013003a033a762c60508721172761c143057d243621c842f121917862b1860f0bc13b061c583cc9d7f075c1808336916703544594ebd917e0e544614ebb82be2802733c2bb0572053c10d4c6985d631a41764335866a158c73348618c0a07644304d599ab2117275cc04902813aa60fa81f90571346e276894693ff17cc2f585d290c30c1c21e85630bc3178422e44b98972137a291c52310c1)))) (q (q (ReplayFast.packedGroup 6 0x18261468aea85eb0bd479545dd83ea2e445a582230442306c542838d183a0ee46084387877a2a3a1b6c36d0c12034c12081f50f161eb43b887850f46182c17c8d750d3a18d41308b910396034c0fb85dd164e1d7c6d7822314de1e645dd838713d11776069879b0f461134247847d091612141228e0b0afa177232ec5771d8518d6069824104c50db63d681f903ee0ba40b587650c120db4182878a86db034c31a836d0b97082c3b8436d83ea2c6c0fc8b7f03ee2ddc174816b05d616641a882cd0c121e2c3cf8765086e075c32e836d0b9600ec14784a31a063462304c0d303f200ac0fa81f700321c043b887ad0416182401487650e3a1df4183812d0ef3050457147018c1218d631a87828c13034c304850f064a1dc43d687850f36181c2cf84510f5215f438087351d3d1dae23e81f5090a07dc5bb8b270446137c5dd46098c12097c3d3463583f207d40fb82eb05d217c431a476983d236da304c7a3004200643b487710f5a1d4c38e860903c6022c3b5848f08fa122c242879b0bba1db60a386090afa395c6fa85c51ab11dae0fa8a6314a6088c3d48f030f351da63a9877100fa1c723afc1f503ee2ddc1108b2685af1df43c282fb0ec9034e3b887a30ebe1de416b876903ea07dc28e825701a6185c743871d891e11f424584850e391da63bc82d704b61e2a3afc77905ae09743a9475d9dfe0c52246c6190a750b5e3bc82d7091a1da43d182f309161d7401383af03ea12143b5825901c63bdc283876d020e29943c08ce710a21d7a3b6c7a70f16350c0f2876d14cd1dae245875d004e0ebc0fa8f0104d60eec19d8b7b071a1daa3b6c3bd07922b123b4c2d70f2512363bc848b0eba009c16b83af03ea1da42468a65020e1e4c1c583ba891b0b5c24587790eba009c1d7876901c63bdc2f985eb04b212142668ce70ba61db43c08cfd0ebe1eec24687be8f0307d4534476d820e0e341dd87928ed707d46c0448d891a1eca16bc2d70ed33c6401081f50032022c53242d78ed21dac3bc82590eda1e043c587650f5a0b5c3d14781818635fa3b6c2f31a421e023b5c76906a21de40718ef70be617ac12c83630bae0f5c06183148ed31de412c802709161de43ae83b307a61de40718ef70152030c3c087690ed61db43e6476b8f0e1e3c6bd876a8f1f1854013848b0ef21d741d981d70f1e35e43e4478f99de1f3c1e6840510a11da63dc87690f6a2dc43db47878eca19743cf478185e61e043c582f78eca0bdc3c2478183f207dc17482eb038217cc77b4767954e28c4517476183ea2ac4554822114651d7e3d384f90f591d7607785271ded1d56045807d14a5179e78c84d5169d16d65cc8b5104422a221a8c17706a1148629082568b2f184470045918036363405f8db88b070c4c68642ed85da0ba42788946891b0794286834e88df3bec2378dfa8913092c131448388d226b223dc041022e3a341af436d8c1636941994355806e304a1a9cac118320614582435183f207dc2da82f0869f18546b6434589420d7a19bc6450d460cc219ac1dd1dcd055e1b683e91991006e00d8f4e8047077c695401b869e0d440ab801b1e360e4200dc01b1cc21ef4039801b02ae1f1c2cb8489090611ec246876103be008c73b87c506a20d4c6d186f90c8a0cd43e18ed107c2345c3aa43359b461bcc36383951b1e06c46f741578b2e006c0118e770f8a0d4c7308af90f7a37fc3e1402d828e160a00dc01b0ebe1ec40a3834f06aa183c0ef8d011a561574747401b955e051c2be801b0f1e18440ee802d1b92195c39a8157052e1642016c1dd0c220d3c1aa833706361a84095873505fa164200dc023091a00b400d81e906260d140d18f3f02d60a0c1898f4b065e1e5c37f8334868b008c00d83131ea10cd66a28e9080370cd42be8147003600b40a08597069e0d5430781df05fa390219ac12d0ecd0bf62ae840c8047008c3d74029861a36fa011c0230f1e182c246847b0912120c3c0875d0bba1e7419a4023891a11ec2ba802d069e006c1aa802302821032011c02909120cbc3cb823b08f612342ba802d03d2008c17e83450bce37ac1418bd30f010bf6011847b005212241978797047605ec24685750f0e123423d8489069e120c3c085dd0ac62fdc5db8c0d05fa2afa011c33b00451e1e1a783551e85008e6ed8023091a11ec2ba848909060d4c1aa87810bba1e842b18c21182e105461146f583be3b1217ec03d1d61008e3c08f5f0f1e0c9c01484890f2e08ec179848d005a008c18382fd0ece1e1c0f4816b1bd6069417485e70bea0a0441482a51bda04047ad86f49ebf0c0c3c04e9f89aa3bea3cec57d0f39349e74f8d269ebb07143004dbf82d60ba26b9cdbf1ae53d6e57c82649eb300d424f85ff0405160e0ee86110b053d5e25282029eab127427f8c9906b93b7625b8edc9ea710b420e4f3d83c603ea57cc35106a63cf23cbc79704b21e3a578caf115f12abe246847b0912120c38e46498c1a035c28684d50c912a9e5538227155d165e246847b0912120c2cb4f51881217627a7c48d08f6122424185dc9e9b296c52c85c7150d1e5e014801b0f2e39840654f4b83d20c4c6934f49877230fa7a3c64701f93d1630684d51e0539de1a983551ced14d628685348f2f0d3c1a983d507761e5a7a1c19d081936fe37c86451b7d3d0632286f91ae53cfe0df81b70345) (ReplayFast.packedGroup 6 0x10bc477476194520a644ca46938d2625f44b1828f12d11a4e34989d3051a266a3afc66108aa115c49189250862213a3acc11513891d560098e528ea7125424c899a8cc3198451083bd1411198622a845719e228841e489608cb7198432d475188720c7a391c01519691c760228dca8aa30c9c30e85508e03066c63f46a58a8a126c2e184e70ada1ca463a868b1cc51a6e25083c30b8239a41b04689894e167233cc90d121e10cc48d465d95522afc1478ab68cab0a6457742c58ace19ac63789f5053a0b1218dc1470635182e00c8776898305140a384c0839b00643b8406d83920734038406980da01a2304c46f034116b61d884ef0bad16965a882911661100e0f4861b062605b420189e48a4b03b40174523893e1abc38a85030b7238fa289ce4506e90fc608b83f0898319e476e449189823be200dc01b1e0d123e00d85ac82eb006c0ba448580363c5a23ec01b1df911be00d8db886a3006c289413b803604ea139c01b1dc109c600d852284df006c4d0408980360222116c01b0a4908ae00d8e02841b006c676420b803637320fec01b1a7d07ee00d85a482cb006c635402f803600ba015c01b092100a60fc81f500522c941468b82805307e40fa82991ad5009e0fc81f515c22b4200cc07f05e6034c120801904c609843c58165062a1d941a881d70f3e0cc435286fb0f46185c3b1401980321df4013807f03f207d40fb833b16fa09bc3c2835100520c3c3cf87650f5a10dc5c44019804e00840fa80190f06182c304875903f600ac3a9808b00fa29820fdc7a9004e034c120807f03ea1e9c1318f1909aa0cec5c5415f84463152013c02701a6082c10681f9004207d40fb80190ea21e0c3be860b0c121d643c281fb0056022c3a98b2d0ec201f41c4838314da29d45288a7d045a023c139827113da057a015c165005507ee069820b0f0618243c281f90f521d643cd8751041a07dc3d38f1909aa18345da8bd1157a2d0c237822d011e07ea0afc1fd147100ae3ac87a90efa01fc015801902820c543b2825f025a1e9c78c84d51601009e069820b0f06182c03f877d03f2034c120848f004211f401384850032399c3ac85770456022c3a980c716ae01f40af8575149508ae03f87a905e611f40fa8485020e2cb426684df109a08aa304c0d3048207e40fa848503ee182231acb1714be2932305cc7300fd05660ee81588c130adc73381bf0be20bc22f3c1c31eb9177e1798ad28bbb16a42e845cb80863d5a2d8c03b0de10db604f8e6e81cf006c12080d301cd0cbe0ef8e8285ef183c6fb42d3844e2a7a168c1d31935090e5bc822114e105963d1815f00fe0bcc0b2824303ca35d435286fb0f5a1e146d38351085e1e7a121c1f903ee1e14014878a82cb0594115c25f0f150596166815f065e0c5c03f415f80fe0bcc189878b1af61e8a043c49d09f501fe3b8801b06da08ac0b287930c3201fc247847d0916121467285b10bba0db4115815f0f46021c3a981e300fe07d45a48689171d057e1b6815f0916059401383af1dd60bdc06987930f321e7c7a987a282cb090c0b2422b8f4e0bdc03f80d303f207d478c82d1045a08ac3b887510f361ea43ac877d0c1a13545ca8b4f17ae11bc10681fb83fa07ec139827114710b460fc807f03ee2ebc593876b0eea0b4c14784091779090e0af8dc106d901fe0b2815f06da37043c985df03f207dc1b68d410f0a059407980d3064a009c0fa87a30c26172c16882cf17022f8c5998243093e2c2455c8ca914ee015c03f8c150f35172e3c9848b02be05940f3836d0b9607dc59581f516f2009c6548a7104421dc22efc15f06da05942ef80c303f207dc6a080d3004e122c3c287a70f261e8c04383af0f323bac7a9879e8bbf177c0b2836d004e122c3d38619010e1e4c1e98ce50765177e0af836d02ca079c24585cb876a069c0d28c5d1b8e0eea16bc0e50cf505963a9877106da177c30c8ce505ee034c06a83250f3e113c0b2879b05ae1d6217bc1f903ee0db46a0878485af051c0ed807d0ca90b4e0fc81f7175e1824593415f82be07e40fb836d1a820b5a0afc7a30eca07640fc81f706da35043c2815f05ee182c16987a70ee2179c3d442d383f207dc1b68d410f0a2cc416980d303ea2c6c1218245004200642e587830c6a1e2c12f87530ee21d543ac4635889a034c19281f903ea185c6ba86a50d3a06cc32e86688b97172c069460b8f461d940ec81f903ee0db46a0878505ee07d4305871d16fe0b4c31a8b9306da10c4380879e8c6b1d9406981f50f1635d4352869d0d36072c124879901ca18d46ad83930e461e7c632879308762e4a391c4310e451c763cd871d0f4e184c3b887590f5208841118c868e3b097c3c5877104463ba43d4460b8f461d940ec81f903ee0db46a0878505ee034c116860b0d131e6c3b887590f520884111860f190d182e00c8027018e1d4c3b281f906da16e401581f516fe2acc0558b97093e361414687788bbf3c2406942f785ee0db4069860b04be1e8c3b8875301aa1c7434482470bbe141c246879b0eb21ea42668f028e3b1dc412f87530e3a034c06a876503b23d1a38ec1f903ee0db46a082d70ebd182e30587708e0316a4686460b83f207dc1b68d4105ae1daa17bc1f903ee0db46a080d304821e2c3d1877104c2098c17b861706661d7c34e8a6f039636bc1c289e90f31)) (q (ReplayFast.packedGroup 6 0x27022d9c00f1a2116860078a0c8aa7003c2a9420b801e082a2b6c00f199914f60078c8c896f003c39e4457801e34a222ac00f0b65046e007811a8897003c63b4443801e18020e7c00f039d1066022883c882f003c0c88b6087df37c43b843e9830638621adcd61007638821acc8bb1a86231218dc1df0afa3aaa18cc66d05df189c72541f38a9207ca0b0c1610cbd09d623c84de839300d471a41bd844e38f20a4c6b703de3ab41cc8148835f0f1c772406d8b86304a029c0131bad003e50c89d9001e01b402982c705460722029c053035e0fec0de8c73082d06be0d7836313e6014c1fd806d001e0b1c1518639053a00fc0d783b506b61aac35a868b0ca2072409c818718e6279c13a89c2839331cc1f7406d801e06f44b1806d058e0a8c4b4828718e625aa036c1bd035e0d8c59b896c80a706f402981af06c6115c00780eb076a11546fe83e71d360e4425f83cd07ae072404f871b0436087403684871e3a0a741fb825d002e043c063817b05de258c2d1896c85df06bc1b183b5063227e44c489c50e621b8433b841a8393115422b801d003e071675283b2837b003c2048053035e0d8c22b80eb0bea17b40e28455072217441e683d712823a8c04f83b305de138478e8529037a0a8c6ee41bd835e0d8c0de89f9131227144ef89f71376072435241bd835e0ed40de8a2d133207242d141bd835e0d8c1da8cf706b21abc38a84fb0b82110a029c00f035e0d8c04983d7035d003e1f489af143a003c1118992801f0fa425b8c73135e07bc00781bd038a068c4ba8a1d00a606bc1b1855d0bea17b42eb8e8916b20c6c20c89df13ee0a4c2e388ca883306bc1da8ee4863717d42f685d7035e0ed4225845508ae24d44c48987083226641a383590b8e0c6c355886910c62174433886d10d611cc30988270afa14342d08eae896f1024007448b885e20c2236c04117b10fa6639800f07f610241f489630916105a1f4c38f001e1024266855d096e0fa4236896b09170fbc74a868888db0a4c4ba43e9835e0ed44fd86b50ca2010c0de81c5034611544648e3d0b2611b42458739030e1b7c401884b109204e41f48df8896f18ec0d7448b934608844a4446d92ca088449e4417835e0d8c1da89631312265420c81170633010409c8d0f06b507261478295138501b622a869319ea1d844bb400f801e07240368383140901b60e48319001e01b420b837f080e25ba20bc38313d501b60e4800f00da17041c18a0280db06bc1da841709462784358870506ae072418c800f083611b4206838300d911b60d78e9b138e25a429e89b30ea60f5a20dc4a3051e29ca0e4c4170632003c0d783b506d60d2420d846d0eb2128c036896d12ca10344f084b707ce3a6c2b6854512d101b60d781c90bf60e3c03683d7079a012404f871b09163a4c017456d894607b435586b108e61c142b6828f0c521394273865b1d4626e23acc00f082e106c4db89f9035e0ed41c7895504423b92236c319083617b42fa85d1035e11b44be844312820f5a236c4170632106c39884a5035e0ed40218ca10d560d240f685c1136a25ec25b83fd144e150c1eb846d07991cc64fc85c113ed105e18c800f12fe105c4b1453d8e6206ba20bc99b1332170429e849b035e0ed420b838313151d4e243871a882f0c6c0f787528633003c0d783b50632266c4bf8999093607bc2e0831b082e0e0c4c58753869212dc65844178a86151420b89948e630dfc1e6431b89ca139c4c68ea313010c6618c849f094628b218cca25025606bc6f38299007e17b42fa85d1063626c44da8e9b133e04542a2874d0e521cb4397868b0c9e19d40f9813919460b340bd831913450c6e14c803f0256003c0d783631bfa0c6c74d838f0442254c4a589430a8a1a6a32dc455139233d4505400f943a26bc3a989930446003c095803f08360c6a314c45513a233d4513431b835e0ed42068e9b0d262dcc10289f913ee271433885c10a8a18a2007ca1d0ea626bc007899304460c6c4ba85f50bda17444a0865b080e277a18dc97505e60c6c20381af076a1cc470489f88e6306bc1da829516e627dc10086710cde1c1438a856d08e2341a29ec53d0a8626cc4ca466189c2217a007c00f08370d8c0d7400f943a1d4c20d82230cc227e44ad800f030a04ac14c840d0b1e3a6c3ac4661883628743a9865b835e0ed4704441b933626244ab800f02561cc420684179d36260a18dc5c508850bde0ee831a835f198447486610bea17b422a81af0ef2196c17b84170ba215743c1892a882f19840d7843110750bde74b8806835f06bc33088ec835f06bc3308878835f115433081af05ee1d920d7c661035e105c0f2860f08aa115c47288e311ce20542be81471cfa1fbc12e88b10836333a20bc66111ad06be3308455035e1d9447441af835e102474c42f78bea160a0d7c6610bea17b40de81c50ed606843af87790f021df442b850d0c26174422a866110a6196c225855d10b215f417b8d011be6105c0d78eae8f07077c680477d8ed61df44ba478192ea07140de876b0342198442a877d830a25823bcc66108aa1dc44978929086e21523b8c77710b610bc429476b8ed61dc43bc8cfd14411de63b5877108aa19843b24777886210f449647758cf224423b8c5f50bda0fec2e8476b8ed6115422b8cf114111dae509866108aa1054473476591ce) (q (ReplayFast.packedGroup 6 0x5660ac87ab11c109e60248e4684e70b7413f425f802615646a385d88437156410d420d817202fc017418f918a23245a9880e805b00b4440825f02b704d443b40859cb60e4203dc305106d00b60ad8539010a0bcc0e6825f005a01ec10688e080f7097c016807b031e20e203dc25f005a236c226807a84bb15742ec420d8276175a0eec5a9088506ee09a8900831f097c04283071175062e09a881882b70214179825f005a237c46d815b1072062c42d88e08317097c43088ba82b7097c016891102b6238404282f310b5056e4eb807b84be204c46d81df11be183c12e88af064a1e343c48085039a14a407988d90eda15f4039807700f6083446b84390dea0cbc18d86f70de61bec2b0855f0b7a09e426986dd03961c0c1248dfb0a22144a016c13504ba240445a881911e600b430881dd0afa0ce4350869d0dba1cd40e58dfb1e4a0dac12489e911e100b64808819005a23ca0acc30306022112042c911010a2fa2097cbed1672089c53d4085810a21c412f88770a5203cc405888510fa18440ee83310d421cd436e82f71be637ec77d8695025e1594386408582b2021429b84cd1222073412f825d05e206ec1b3838d015209cc061815b063a0c542d081770d3e15dc1ac818b1c1e063c480418b91b2204c0c58838871b0974042891102b20bc40dd83671b2a0734458825f0bde14dc6c685f5063a0c542d085ab05620f4a1b3c1cd1162097c2f78f29056e29e43be831787120f5a178c25f122202140ac85ef0a7214dc266825d03762dec6ca84bf0026053c43688670e62079c18e83150b4216ac2bb85d1109a085e2028d6883770564042891104ba24b20acc085071a041c039891104be35a44918158810b24f404281cd11f624ca042c93d04be24440e6825d010a2cb472d82170376186429d88a910ae1464733886d03ce0e4418a827b03fa12a42e841bb84ba097c488893d042e2cb4042831d062e079c0b588a910da11fc0dd894712360abc17841bb84ba2cb472d885703ce073476f82bb03760d9c1c84217965a085c10c8929003a007c23f8481036a079c11d82810ebb1d7418e493d92562444083807304be056449ac38b1ad124ce0e6825f041a0c721e8c3bb07a221e2496cd2316f517be2f7894504422612495c1071afd24a65968085042e1efc0098866924b2afc1e48c0a91f7186429d8ebf1249115e2f784568c2f04ec2e84359918a230c41b843106b1063e46f884311f6185c218818e924b36740fe4923820e0e341eb491f918a04d445d491b832a1df248bc53b195e265a1e9cd8d07a6029c178491184be0b2a426c81511ae2134476431b91b6236446f831b1025056640a88e5028e20540ac88d684f312543c34273841217bc084877d04e61efa0ddcd8d0376043413c87be82eb05d4212459180fe16440d1490f817202fc487428585ca0494142490f8656059401781cf024a0afa486ca81180e089c5a0420d8186079c0dd8edf1b1a04342fa820c91cf030c6c687bc85c336340dd8cfb05c120963088824916309cc76f486d8436004c433855890d73c3c1c848679a8e3632431c51d00c5217619481ce90b7186429d85f30bad176e25a85db13e9215e2f48e7890a711fc1bd4849808612d4111878a907b10141c8483185a631523c3c2250f0d209e052817507650ee65cd83b9173d208e24e85c11a95201e27884428b1712ec2c5480380e211ba3ffc8c9104237bc487400f864e003c2a5840c8f9f0b6413f848710bd13d627a802a847b028c11e47cd8bda339a2cac60d0b291f26307860512651f1e253854b0ae91ab60968afe841b037c10645af8652110c22a85ae8b1317c42c4468d97fa2f3c5fd8c0517fe1ab43468e4e85bf0b7c300423989e208e22c4c4f50b111ec60cd87b08f8b01145b186388cf7026c06742e180d20dea11cc2e104710e961d2867a8bc3077c2f0427984f208aa3e1c36307211efe2ac82168f7b079c0d047bb875e0eea3dcc6db0ffd1ede2c4844285232d1c597829115a91ed622b821c8f670aac22145af8b5e00aa3d6c23d08fe1eb22c4c5890b0e00aa214c17508511ec672a80cb02a2026a3d7c4ef08851eb6243858a8f53208c48b86db123d0b7e16f81ce8f4f00f43c547a3899607ea176c09d05da08da3d0c21d08de05940e7479f838206e40d1479d856a05423cdc09d09e6347470283b28f330a6471e479797e20a6457d4793823e1d823b2c765183d1e3e24c8dcf1c951e2e24b8c928f0f015c25a8e4c8f0b026c0654781823e00ba3bec1090202073a211c48f084508fe23f823e8ef3171c2e28c588ee3128c01f895c8ed7150c708476585322c123b0c55305011d7e27783b28eb32dac5b385c716951d4e173823e8c9b150c326473d95fa0a345e7417396ce0614556416f82e605bc01747318bea3b1a38ec22b0219169657885a515ad1c6e16c8c968d2f039c12b46858496029a2acc06b00ce073a28fc1c10d0a317428f83e4825304a42ac86968217042c0e746e18942355a354c2910dc11a4e3548d0f068919de0c881ce8bab16ac18785d48cbf028c0e7465b853236f21d7c3af075a13bc2134551839e11bc314400f801e1542034c00f00d118ee0078dca8c73003c38e4491801e12422aac00f0aa918a60078b608c03003c76445fb801e253204dc00f0135152e007854a8beb003c4bc45ed801e) (ReplayFast.packedGroup 6 0x2016066804912b91eee464880f1182194c4624425875e10923d0c5f9057e053c787416782ce068a3bac8e911c61fbc3c588ec8e63035406e87f08b6f1e5c206443392722012208c9210eea19e4216891c87df10441f7885510d210cc43244c78432130c2db84c68dcf1b9c24c8e368aef1cc43aa41b5838606d2208c5770821077619381dc84ab13b412a478183f21e020abc34d02ad07d60fa87a08f1f079c48745ad876a1eea289c3490a2516460f38590801f18740074417844e1e3a0dac1b5082d149e04f85ac8a170f0c41145098a12142c23943a5920623dc21b883e86f3149c074c0e907490a7e465829f103d03a61bc80e8908f30ac5d48b66907328dc1138aca860f0c1c443483785f621d23fec0bd018a07340c880690c761f0a3e0c8cb106e10f4462429f9212233414f89028d870054361413f91b2110a09ec13f027a00ba2adc3cf1d7106260c4855a8f2f068c0b3816d07ed1b2656f8b3e886b10d441f40ab815621e2077c83901dd07660ef81d884ab095436444af95fa301459f87c117f90d9e3cb8367168e0a5c56a443f980a23cc59f4305919e2ce213ec30504f9104621f87fc86a7211c216843b109503263cf80c8833315f40a384af082100e60cc8039007e2ab20cccadb00762a920c4c18906a5064e0cc81930ad9223615382dd088503a607483e4909b21345aa4329865209f21d2c02f01d20e92002c651000901a60cb80688ffb24bc21a89308313061c0c48aa48fab2234149828715e51ee63fe87b90fa912160f48484933f325c206499b9ba2273a4ccc037008228ea4cac28705262bd2078c559055203c2318c63113e9264e15282a705ca179c0e7498b93160a544c6caa304422eb24c5c2951313089c1118a6a930f088c51e498585122b6a292c2951b7903a607485249117143c286888a85170a2c76b4983966a2c641128a4e93032d545cd8221151925fe25a8e2292fb377463185571bd50b960e782e5065925ee0b282be866b280419a4979844e2a124bbcc91134925d626a8cde924319e4490428582da109210fc21f04321efc142845692df049c5d5496d94ba2dd41128b248dcb0c94372496b95ba0a5c5ba49699c3a02d40488b2892cb00f4556428b85163b62092c1250501258e2c28c6701dd25865a68ad7030a2aaa3b2c76510da2db414b8ada89df13bc670495d832e1e12459c057096a257235ec1fb0ba5197e35e84648143028432f489f935219ba44cc09b1ba9205e08f85fa900f0ca470283aa810f1704043435999ba0d6217bc87105ee21da3d8c0cd019600743d845c59cf630342e28c0888fb329445980fc88c70f1c23e4361903220744008463102d021e04383608fa3385c403885e88fb00f472842f99132227c6f582f8834306e423e81a08f17183c33244cb8be2132a034c13d032201a401743f587ea2692241cca109061e2a0ecc1e303b21f42043cc99010d122e21e848a86a32dec1a8495d9a4a135a2b8c5710ae600aa2ffc49f0bfe081a4adca83053229024abcbcd16760a3c5fb495595d2080a1acc35917e5254e441888709f221e24a6c3c117f515be475856f11c5086e22b821a919f12c45f34873919e2f3a17ac87710e621c417a887482b7056c440494b842609824a4c4e71e290586309816089eb238c6d18cff09e925161f280ed1b29250e5d98d05157525060ce80cc81df149c0778256927b027c3af49338ad23752496c9a7049631f2494c26104d6038c12b49238b0a0992324c09d019d15be03e81db0c9115a604f83cc88cf15bc23385689223096c72d490b980229fc1138b3e91e70a545f4444b8202112a478c09d11b3093c76548cf980a0a3c59f48b5901e01f43f448b196de2d1a16bc27105ad098e19382628f2f1e5c59c48af8c3a20a2196c3050505098e196826184c6098244bcbe1051a2da2446cbd5051a2c120afc15f174d21b614a8eda8ecb1d945a548678a7632bc767445987ae1d1c22c42f985f2225a3d1c8510f4521766278ba304462d9a426cc31051e2f6a2efcae51622088c56d4263805a098a16dc2a505b6073a2d2c5df0b49211634e8b4e907339d41f148219dc63b523ffc2931cd51f260cd8195039d16262fc85888f6f11d46a747af80823552182c12306091eae0b687bc8f3b12646d68202875713ac1d5478d911a04d444847899da6153c092c1250246217413f477789d60ec23b6cb551e3e2ab20eec61b03b913ae27587ae8e1b09c4786428b85160a5459946a586561eda2adcc191592060c587418b8316204a211c3e50bf217cc2ad827084eb120413a43f387e6108a34fc8eb10f21354476469d8d3a0a4c1438af68d3b2f5c1468b068d2b1ffc485814710411a4e3958c711c5117d614a85a28bdf01ac3ce43e985260fa20e4c2270391175614586a48a230f1c288448580fe12122dec0410d2515de21d877684e7155c13945658c1a1f22014c61b0ba9009e0148026850b155c14244578412115a263c4c70885158601b8dd28a23139c7aa416383e2058a27ac60d1a29134e1128e30811301fc044445991d204d446b43d393b6135a1c6c18d08b10d9e1498295160503c607881ce86b32d6c6014301839a0c021a8cb3f09622fca197cea906a10c6e6018bf307862ffa182c125039d0c0e2b981fc860307f427a42f78606221a03dc8cb00f622ea178c8cf1aed))))) (q (q (q (ReplayFast.packedGroup 6 0xa7a073c263032e06440e680bd027a15640ce804901d20de40768d1b01ce0f620dcc0490196027c0e683fd0eaa05d40ce84090bb206740dc8319887e02020dcc0490196334c0cb819d04c60c642ea40e7839a098c02482c702ca0994073853c81db073413181b9038e0264076813d11310e6e5d9868d059e2f3a15cc0eb05710ade0a782b6853f17641cd829e87bf10e477243d9875e20a445785eb0d2e09921d7c26b04c2147412b439b8b8a2fc45f585c117dd0b7e1ef825507c1070e0df81c305bd0e661c5810712561d1c039802d11d61a7c47688e9102a184c0ef8c8711c90e5e0c4811c824b154c09240b1807602c2040c8c9118a020446043959806253455d439383a63aea10cc5f10bd2115c10c43278bd20a9c194431981360274152897c85ff060c08e42d58546348c12c82c8847b126411383190acd08ae24c83191cbd042e225855a8207040c08540b5811e1a0431e87151a3202d417f8502831f124c26b8cd1193d057624f895482af16ac6d940db834a05a42784081901e077c307877f0ef615f40a3822b118e368c0c78dc51a02325405b80230de612cc24a854300b2135401981170d8e1b8c06d86330c961ca40408c8f1de210f40ab8e730a261afc35d80110daa05741f8839b1b15055e1f3844d0ef614346f08e0b072622e416a88c307320e5c0ab40db822e00cc25986b70d9e14242398e7307e20e5c06d83d8845700b43f4880f0c1e325403e8870835307040b5823c824b264c09240af88f211d40574171835238146f14161805a003a08ec11d100105061ca8d708243183c6d18da10df206c46b7411d908620ac41f860f03be118437b8735023a210426a85950bc6392208ec83f1086183c0ef84610df21914415802d0fb201f46ec8da081c337bc0d88d668113181c27c8530809b1e5402680e1009a02240a082590d821b0c08e8f3905d20c9c0f5862901ca05c4090840b05161072090c3bb09e903860f583270112050431486c3023a048407283ae81bf0cec03f804d03d60c9c06f811b09da18a206fc04d00fe08ac09080df01c21e0407280e3038204ac01685ad084a040462d8f3905d219ec0b045ad820235fa276c2c7011208343d981b5029e15da173c2e70c2622aa173c8a50c1a229a051c60105ce028c2768c68847708ec221404d808e01240f58cfb008e01246c6804d002a0ff41eb85ad09eb00b447688eb102a21e427a88e8827f379409f4161910621fc415816111010efe01e83bf1b511f565a08ee517e91f266178c27077a30aa3ddc3c31e911ece02480c302811e8e63680f88aab110c15385548f4300d47194219855608623cbcd1d07a917562ea828b08211e5620383d689e301fc09e423b89e208ea3c8c40707211dd65888c5705322da23b0cba715362c745b5475781861d4e0f38d8d033d16be46288bb117a1d4446541cf854a16bc0e741bb8376237a349c415077a1a4a39ec43b0751189607080e510a63cba2f3c34900b218922e8c5d11a6a1e8a108c4b504210b464ff82d0847b08f412b44219a7a1652052c0a50842179a051c0a30bce13c43a946d7844e2a2a352c0911e091a3e0598995124d0b4e6278a97186e0b4c5b3467b90e220dc415465798722a6c4188b6a884310841d845b784a61eca2d7c0a305c61b5c1964159983625e45a5407b82b201ea26ec73d167d132e34e8f33108907162508e68824f049c052841f0389123e13181ce886b0cec13043f784c61f221f9c2630cf50ea647b843511d10e9608680e304c10cc647e83a4860f1f545998985169509ee60c8b0f05262d9a137c6570dba364c7538dfa831b1a3c198400f801e07341658e5d058e18741a0818d09b6137429b826f102e0a9c2d7426f801e0b2c19d8341031a0e3c095828b0f75063600781cd07fa0b2c163825b0c3a397429d84ab075209bc0fe82a504f606341eb87fd1ba9063629d81cd03fa1464657880510ce1d1c1f9875681e30c1c415400f801e0b2c30c81cd12b204ec454400f8a520b2c12d861d06760d0407884cd071e136c26e8537031a123c206800f07ae1e5c1e783f6891f0b2c19d834101e214dc24780cd081a003c3cb448f8a520b2c12d861d06760d0407884cd071e136c26e8537031a10343a38cf50b4a22f20c6c2c71cba07342db848f0eb6110c35282ad054e18042d28589074e03340c684ca81e30b2c19d861d04b622a429d851701e20ea448b83cd081a33d463487610eaa32a443547618a760ea448b83cd195e1d1c3ab43a9803a1c8c43540f18596187429d8caf11520d0419d825b058e16dc3b083a907ae103451a8de901e2325c3d083908ec332bc066876100e61c8c43383bb0ee91d8629d8519195e0e44075837b003a219c1dd8a6510f116de3d285b68eb7332c1538f108eaf1f9c40a887900fa1dd2231c4e708c50e3643f8881085e221a0ecc933019906360c681d91022207c40c87570eb61f4c1c6880083b3336403e87f70ff21fcc0ec80b68dcb076c37244cb91de20ec3f787910f2a234464e88e885a3174c26586bc831b202c4158881110a1f7c3b78773110e21d40c682d086572b345898183183903c619580f1081a25bc1e645d59832314c6288bdf0baa2f0a1c3ca91070e2a2a194c3290ec1107620e835386a623123f3c7eb0fce1fc43fa87f71ea61fba20ec8bf117a22b4461841d1171) (ReplayFast.packedGroup 6 0x39c446b42558a9e32f453c85ad01a107f619e831481a307f4187826b03fa173c0fc80d10802115428c857081a307ec2e685cf03fa367c1e788570a9e0a0416c81f9094e14dc29e8601056216244e680d083fb153c0fd83cf050507ee0fd83110b9e173418981fd0aaa09ac2a781f9060508de126823683fb07ec188854f050609fc0a683130ae607f41588d2f080a0d420fec54f03f2100415e81fd04cd07ee2b981578afe18640ab8e1f0afe18640ab8eb51e7e07e437f81fb06e20b2c12a82bc8aff09ac1b8c54f03d20ea46da828286470dc4191456f86e22352212c371084915961b886e48a970dc463d445386e2198a0d9c371036511461b8862e889f0dc42f2444d86e21c0a222c3710cd110062e785cd03690fc675e88bc87d709ec4234373894e152c015437186e20e0c1f8437186e60dc41f58a1b080225cc226844486e3253c1b8838513f90dce1b989f0889b33543a043f186e227f21f6c0350442080a1b8c3eb088a0dc41b9c40507d50dc64f8837107da10044b943718da21ae41f88371089a0dcc200893a87e31b4435c8373129e0fc4226c38f143511161fd8a1088833224713441b85263ada200c40907d50fc62288a0e86f3018402f837887d7288c50f8a1707d627c41e184410dd61ac44fd899087d7288c1f58973089e26441f883f914210fae20d895f0096285c50f8a230b82113c2268401142224dc1f583b5077a1b4c50386e9013e3964222441b9446287c50b89910aca284422986ef0dd61bb433a87170e5a16c43a4841b13c626fc38d89ca8acb285c1e4893688a70f24220445199660dc21b9c45308a201641b942ad856a0ab41a845339aa2173c299441b8b82106a278c16b061a068a174c2e905e104fe3d6813e88db0e0c1c484f1071e0d4221ec5590b890afe24f8d830405099e129826685230a4415f8b15051a2f9215fc28f0ca906260268d80824f06fc2ca4111902a23b42b787ee809b0e6402682cb070a0e3c1a18caf124501361658343068206242bf81c1024e04941c5838f0a7606fc049804d18e601cc16382bf0dfe2d641838110824f062402685f905960d042bf81bf01260e2c3918d2f058e0afc0938ec11951049e4cb81271c0a3a8420641119192159442e8ceb1642177c0c3846d0f5e044408b8da10f521ee47a2891484c7098c21e442b84c610aa250c2630941064e13181928147098c05140a184c60282081c263020504fe131813e8aab098c2aa41cf84c6073a092c26302490b6e13182da8b6f098c2db427d84c609f2300c263111917ee13187b0898f098c26345f784c61e1210dc26304350cb6131832c8bdb098c3bb44eb84c613aa1d5c2630755097e131825e8bcf098c48d45d784c61f1a2eac2630f89171613187b48b67098c3df455984c615622bbc2630aed07d613181f48b5b098c3be455184c615422cac2630c7515fe13186388923098c248456d84c617ea04dc2630135152e131854a8ab7098c49f455784c617b229ec2630b6512de131856c8887098c25b411b84c6046a0dac263088506261c5804d18e60622031c25300c5062603981a707ae1d1c0c487dd10b2213c3c58854809b098c1658c73071e01cc023853d0aae0134250838b081206d40b58d7f0bb21d1c34a8cc719d50136083804c8aaf0e646af453d873234e2161c85f0f2d095610a8260835b047c0d6855304aa14f41a182c284ab098c15281cf0142352412682550a723c722a9c341059514f663183e10a6e09d2299c2630f9a17346a84531893225fa28dc5710bb10c2e149803f0615144e1438cac89f31eec62183b718a10b7e2c280a705bd13c628d85851289138e1e58f0a8477098c4d3824b003a086411d42398b421f420e1c263049608e4130833d067e070c10d425584c6095411d443389c6091a0eac1d50fb610ca276c2cf1171128616583410c750c8e191857f11a9120e16787eb102201f443a4475878232aa0e2c041038911861128f2c88af128408a85451cd9112e6548345820e1c8a045c399011507160e2834488570aa43df40238046112a06ece5b1b2a0e42011c87b01be041c12c80f31016220404b802d110621bc3b78022812f076456d803314ad008e0ef802308561b1c3798e808047077c309845301ba0c9474086f303961b1c1248daf1b62130404b80231b4218bc08985e68897037c19d83990ea60e5a21ec0b9032205943be41fb83f6175a212c08f093a0d1c273817f02fa00c46098e5106ba158430386ab01ea31d4118850f0a661c940d9811100aa188220ec2a31da5102e62083bd189d0fc664586d90cea1bf21f0ccb90f25070e0e081c2864f125c72542e58bee0b920dac1c1036906b62fc832680cf019c0d643a9861e3c8a1d3c049018e0de60cb82630ced042e131810a8603124c24142e58aae0b92043c3c3010d0a7e03f86bc841700ac1d383008157047405587de83af25ec16341d583a607540eb87d683b300d401f8a448373089c02c80350f42080c6608dab047a076c335860d1c863852076c0451e15039e25a86e681a3006c1a84069823a0ea439e80d0801f101c0ec8263032e06440e681b9017a04f42ac819d1b6a082c204840700d2003c1a8406984c6065c0c881cd037202f409e8559009201a40ce8db50416102420383fd079a0e4407380ed1e3a0eca076c1cd12ee109c2f8897b058e)) (q (ReplayFast.packedGroup 6 0x25ea077c16d0846036c00e842b0dfe09841da80ff053606840778071075a2fcc1db8bfa834305b421180db08561bfc14d81e7034e347c6ee82f48337223c448416d884610ac0b682cb042e098412080d304d605b40d0851d01fe066c130824101a623ec135419b8c320ed46b4837f072a34d41f283aa82db098413583b501fe39540b682cb03360ac41da807106a209441fb85ef076a110c1ac416d801e3954130826b0a3a1bfc2d08619047215b43cf83af02da0b0417a416d8886090406982150a3503fe77580ff06223474130824101a62794140816d045a21420b6c1e702da0984016824101a616a41fa89e51252156410683fd0f550a062d4826b07f632ea07fc9e501fe0a0413540ff82da0ff407f442b8856221a0d1c1e902da1da40a781a2885710e44404423910210ec08e440f86860b2a1d1c363074506ce1f1887a836301c41c841ab87ce279207dc6df0c8e103c0d881ab01f506460d98c1e829f003c0ce81910cb2036c2bb814f058d10464928c0c87e337cc69e845c87df0c1c43842398c3208e20dbc50b08e21a6a093c1b7024d0f7624f8c9e873718344ba4397806e11821bdc1bf0855029627580a486f3041c661437180d2167212ac04304a9082e0e6820a85a301fc1684329844614c2158c1070ba906d619482b1036900a630d80290b4e174a1b2c08b1dbd0d861c4890a86b7069c1cb43538946127c62c411b808a05c42b5837902350c7629b837285db0bb4021803b15850bb64b28b54820b00740098105020e2d8c25b421d843a11ca170c8dd005a1fb20cbc12d06c1028e308860d11b9028605080a31e71046e03f8d31013a06440cb8781005e0bb4126811a85bb12cc3ce42c98ed61dc215ac0af1a750a16318874084bf114c34382468043004c010801f1d8e1c72077c0ef0496258a10ec5790b36157c30284450e6501ae0408501167e12fc035821d055e0ad46ca850104a6097c253840915fa34ec14682930a7214f45e585cd0bad097e25f806b043a0abc280887283ff010c4cc41b9808200fc6994083807e07fc0414185830a04720bac0b902ca0fda04cc2db065901c604c817500e2101c79f40c9953a30ec5b681b918ad01c603880c90132012c16581e90bed01c60ba80c9013210141be802d020e04242ec840701b603fc79f828502d638ac165825905c20a8c038417581920264025835b067605d405c82610482034c0b282c882eb012c04c835b038e334c064833b0bf60aa41d740c982ea10140648099033a381c0bd83f917fe19e425740c9880a10fc0ba8bff0bb2104204cc0cd080e012c324838906fa03cc083810902ea10141b280991a8e3b1c70683f30f960544064833f0676097c15785d107de381c16941b5836a0b742b6425f9c5e0dc2064c02d063a1d7442882af125102663b2817507120df4064407186fa0e243c881750b4a03241a9817507f201fc1be836500960e243c88099084633c42d2807106f603cc084859104be1044169437b86fa0e243c883530b4a012c3aa807f08de068c0f4890b0f1901c679f85a5013201c42c88cd307362fa21a9c17507f201fc1be836500960e243c880990846154c025879101320d4c16382a9091e0fcc2d2807f009611bc678825f08220dea1a9c04b0f22026403f83531e7e200c0d143538f221694064c353019a03cc16940998202026406442858686187a0bac37d02ea0fe44d282850be60f74277417580961f2c76389cd07f205d21eecf0d03810c0e60c8c4916ce314c2a1830286f70fc461f437186a60b4a1adc5e7033617da181c74b0e5e19d468486fd148d0b9601f82931c59070602584e2836730740bfc5c1183105f61fc8c4c80ab045c1a684e7093e023c01d82071a0a361c2ff835b0cd619cc33780d50c0e31d4310863f016a346470e859f030a05fc0be85c90e8a191c0d9805501f906860e081a085c316cc0b684c685b3035407e8ce31b6109ce5a28b3d07822aa211bc1e909e1053616c885f013a1f3c2438237050629e41968017029a16b438041f584e63b3421e40cb92b62942037c3cb0096027c03784c9139a032c084862503e90ae61bd84c505710b5e62885c318a50af61c48350832b06546c642b38bce0534106429b802600744a5832e81b7079c6da807f041a036c0d342818c323392138c7a31aa509b624f87710b82227a133c3c316cd095601a8a4283ab00fc0ea41fd953a170454d41d58ee219cc327866b0d9e0a644ea8c8b086e323a0c6c4f90f9105c604e8de881c3183c03e80e081cb073c3c440d1880a15cc1658341058e0a9430d80690a9e034468682e502020f5c3a384f481a307e413880e5024901a606881710a9e29e41cc80690b5a042409182a5029e0acc6938401031a208441e418d805a129c25c40698b9e034401685cd00d2129c2ab84de80d303441cc85cf0a9e29e42e680691d6a1ef441e849103fa0b82075c259062901a61fd854f14f2320c06885cf062210241cc8171107a0df41eb874701d601a4153860107ba201a075c0d1061e153c1cc883d05b23b7c0b881f90ae6162416b80eb1e4d03460fd818d1e763ad420280d1062a0f5c3a3833b00d3047440a88bd00d21ab20c6c40501a207ec2ae83d70e8e0c3c179826d03aa047440a88bd11ae04b40c6829a82e3095470f830f062205c408e840507ae1d1c03488e9117a) (q (ReplayFast.packedGroup 6 0x19404540558b0230b45aa803f13de30940a18709198a08ac3068db10d961b34348844f0a8e052a00bcbf300aa2b0c08580171862065c1668b5516161bf40ce81ab0cd61a2c0a48b21071e26020d5cb550dfa19c43828e251852303c0aa8c10833b2c2c00b8c31032e0154166819d192e30a20cecb550dfa19c438286730c9e0a6401f849f181e075464787191822209419d88ba802f065c1668b55093e008c75a854f185a2c2c01f8bf30e9e0a0c13f8b9b1642005c00f829d040619ac63789f501162a320cdc3fb1851065e1668b5517b60b3c608819716160a3408a8bf316aa00fc24f82070ce6193c19d8ca70629065e02a8ac3059e30440ce82cd062a0b3c608833b17e5055e087858e80ab2fcc0ab8c31011e02a41668b55093e27bc6398c11059e2f6c75a8c971d422c2c6148017003e0a4c1f482ff00aa121407981fb076a16ba0abc2cd16aa065c585815717b6047c5f98283090211e40cd81a198e630420cdc55d05e60a542e188cb053e0d0c48f415796aa00ec24f828f02ae081a0cbcb550dfa055e33787150e9230aa0a4c29d05461aa45ed4143984a0b7461640ff950a291417f8a36818322d443840bb8176030458a829514750306149829714b902ee58285b50532294a03fc4f30a41005600e80150115019e082841880b307840f287f6805706e456c402387f60e0c202802b00460f341eb82df0f3500ae0e6802b0902121c07f82748057129c2ba8023080a0f5c05483cd013e10241c78059039a129c1c180c1017612fc69d80670be21bfc2c5802b03560ab410583f705e62bf403f811c8183008c20283d7079a027c1c78059094e0e0c05d86ff18e60af205dc1cd017604ec29e40bb89723c74132826b0b0a07741d9407f832e020202cc059005a0e0c1c78023094e157426683891e32339c25c82751a763c7403f870d079a12ec06180c101760cbc1d983fb0f3638140a48143037e071c21382570b322dec0168885016e0b9c445859306461ce444a8893101a22241c9882c829338ac41385ac80ff0c5c011405980b200b42028023094e31cc03f83d7018202ec0a486ff1a76075a0a4c02d1aa10166068868880470e2402c81490e8e008c1c1818d019a147c6ae8e3f19b505260a481cd0712016426d80ff03560c6a0a4c0590712129c0a4861b19ce12e43a384bb031a077404f85ec8293008c02c838307123c743a382690b0a33840c640b598c22a6a011c02300b20e24165831a804700b402c838f07060e242538d3b09723c74786874719c233a427c8023170a004c61540238e8e338427c8981004501661c180590b0a129c30580b509723c3413240b583fa11b202cc38f07060e240d0814914fe2fe402c80b517f613945f98037093a3284357871506aa13fc2dc85291aa1052616583430c1607f4253838f081234ec299835b0712066c10683fb012e127465086b10dd61aac67384ad09720e0c2ab85d70b7216ac0a485a3060e03440ab8e0d0ad9052635b809714ae2b6c5ae8b6716962d7c58f8b651c26061c0a48446841b2c2c5aa8c2718560b9460841fd8a6e14e426d8373035714dc29c85d7088631cc37f41a18712300c6178409162631cc5b589fb0d6a19d43ff8c1c816b0e245f98037068e14145d984a7093a0d7435586af07f62ff405a8abb19c2148c59f40b58c4202d408c8be906e22f3a0cdcf1d081214cc670835a832b0ed462e83ba83272d2c5428b91183600d402b832882db0fe45b24169985a2e6c1078a8c8217053c08541518546087a0a3c1d5158d04fe5af8227188104966278e4b186d03fe29c831c81e307f454b40ef80363b02071cab916122f8a06dc3410249034e0788870808f011c045819300a502de46388ff01a602dc475843b11ea206c0a3812d08b5034e482811d11fe23d405b88eb1036077c30780d3120e036c46e8403062623e4216825d07e1036e0698907016e23ac40d88f5199e0c7c350842d0dba23e40d58df881a7183c40d88f5016e23ac37a86f70e6a36ec46340b7816e241c47f89050c1e23d440d81df118e21842b18dbb023a390c1f88199190a1ce4095842f06d601cc36f88f90f8637e43d28d5d1bcd02de06d88dd01a623e4482881b11fe23d40e680b7099a0d8c30781df04de1bdc3b1811d03d20c4c6da836307ae160c1b48d2d079a02f4074875e816f23fc48288f51036077c05b40db91fe2414307881b03be23d466786a106c61cd413784cd1df5034e47f89050c1e23d42be881b03be051c30d8403023a231c0968e410aba177205ccb6b155a2cac5b38b6d04621b143a44025931a25b2009c4230856004c1898f4b034621fc216888080270ed4211842b01fe09840b681e701c6004c188819b0596036c13e80250172034c14882790cba0f14203895681a70904069822d080102e60f38015003a02e404583a4804b036c13080e303ce03bc00e802502d204f60a8848e81df036c13085f90be217a418880e303ce0e6409f8257032a10f206dc31104c2038c0f380db0b0e0cb40778213056d03be1cc81e704c2090406982b30749036e13080e303ce090406980ff05360acc06d80150c120d942a840db83ce0acc6ef8311076a04f43de899d15fa0aec7508a79090e10441d8829904e5004e211842b04c205b407181e7005a090406986ff01b634b4009801d01de0b041098929039e) (ReplayFast.packedGroup 6 0x315c1138a9c8053001c1c580290482001c04b806f16f6242c041824b0046300c7038b3f00ea2ecc24d8241040e19ac63a872b17f601de1e5807080eb250c601406f8052001c04a838914ae025c1208a6504962cac03b8075015e2d945b58b6700de1a4c5af4075965607c45b58adb155a08c404786830c7e02bc5b2834d022e18ac03a8173015902be09483ff1c5d01de532824b165607c452b8b6b15b6025c12080af01862ab4118808f0d06040c03b810f022a2ccc20e80b880ef193c03b862a82070d24069c37d16b901de03b81730261030e5958b6b16d2124c03883b507962d9c5af872b18ea1c446408cab06de1d62057c25914ca092c5958b6b16d2124c12080af00de2d7c395868318ea18b43888071076a030c2818e2916ce10dc08e40af874a079c0b9811c812b025c0148241000e0194532824b00d2030424f80e3012a0964057822701a6081c682866b107231d4395806f027d034e14682c105462f82057c0af051a0b041518a76815f092c120820712e219ac63a872b152601be1e5806f0361025604b80e314ca092c03480c1093e09040578095153a12a4069820712e219ac0e08c750e562a4a057c09701c60304532824b00d20904113810305260a3460d8be10eea02bc1b84103893e081c682866b107231d40e0872b027d038e52282271621034e149828d150a0dc453b40c19b123152050c0e317c60f745d84095853229c44b8839d03822a4a014c007071600a2045c1c3086a3602023cbc504462de2014c007008e00a2041c90b00463012034cbc5044e29c2023c43506c100a60038029008e01a41c48a6480d30d8410c826106820d0c02a837b0141011e0148007008e01a4011890a80d3300c5f48c050eca025c03483f915b6126c04b8b65026e0c0a034c49b040e19c457e8705181e0fe45fe40478052001c02380658712001a023ca65008e0154130405b80aa0a8c26181510a760424134405585460d041a1821e808f011c1838a651cb6099405b80550be63c3410488ad117e09240e5871f0736232202ac261068607ac0798e5b04363634038883d11ce17643e082d2808f0c1c0ac802d11520bac0608a7109da29da014c38b000d007613080178c3a236429d400796aa005c6168007044e2a340268bf2800f21c46178b55003a2b0c777866b18de005c6168007177e00a46088293052a0a1c5f98b0b18622f6c75a82e30a9e318c759829d054a2e6c4fa8211151a01440818d36805331cc5f9401d800e2efc5aa801d008e30440a68bdb051a00a2023cb55052600a65f9810b161500760038bbf008e2d5400b8c2d151a0a843358c6f005213cc02a86710e0a30bc615801d18621d342a2814d17b500760038bbf008e2d5400b8c2d151a0a843358c6f005213cc02a83cd1856309c5aa8017185a2a34150866b0d9e00740348bdb1c9e066a00ec01d12a630ba02acb55185e30440238a8d006a309c7168c2a8053005c0038bbf128e0e7c0144047800e2efc04e810702e232dc08d817b1616011c60883cd16aa30bc00b8b59000e2efc68e8c2b059a171c1854047800e2efc083811b161605c40bd809d008a005c5ac81f716aa04140ab802e805309040b4401d808e2d5400b8c2d00522a341138529000e2efc13080a70c3a0074478853a808f2d5400b8c2d00522a34113803516b2001c5df824104962e6c25a80571c4500a60168529000e2efc0148d1d008e007404e83cd196d011e00b8007177e2c841258d990e4608fa014c073002e00b40038bbf00520904125824f046a096c5cd8b21110a011c0228171035212845f94047802e30b45aa82ed10ee1f7c194805b0b2d00a62948017000e2efc05382610c3a14ec4788863164200766178c2709ca2d5456183bb1e29005e1c78b55004630c42518a8d006a007423f84ad097a12fc4048b9b1302005c1208e22803b2d545468035185e008c61880470a5214dc29c8055003a2e6c1a88057005209040d084a30b86388c234815c805330bc0118c31002e10d423b8c11053e170c443401d8a7214dc0118007177e092c4d381c30476098400e8c11115e00a40694055800e2efc4c0823b17e5011e0038bbf09be11dc4968981151a001c5df84df08ee24b45cd8c2f004630c400b824117e6015c5aa80350946080c711867108d61c143a5815b0676304200bc007177e029c4a383d0800f30bc5f98055151a005c0838007029e357a00bc0471822001c00b8b55093e2b0c1768d191c3631d45ed866b0406328c6188bf300463acc590404780aa2a34023800680ab2fcc003805502162b0a02acb55006a005c24f8d1918ea19ac2b383ed1ac230b45cd802317e630c442686f102663042006c02d016d001e5f98b0b00aa30b40068a8d16aa089c2b3801709ce19ac63a8233000e08bc12080951a32127c21a8c110526020c66081530ac9015600b84e716aa127c266802318620a6437e866b0ce219bc63a86990e2a08bc12084351822170c27e830b0612143c0c0834e801b2d54585803f002e139c24f8bf318e6304414982070cd619cc338866f18ea193c34c8715046608bc0058241001a13340118d9b18622e6c2e184fd137a04e4122830903a60d3a006c01716aa00fc24f8c7318220a4c103866b18ea3464561804509ce08bc119800d000e344c63786b7185a01340498b9b048a12d4108862300aa)))) (q (q (ReplayFast.packedGroup 6 0x2f0200ec01d071600740038031000e00140168ee5076a03b40c64031800a010c00e80110066133429482610c3a14ec031804709ce112c1da8e50803b004400284cd0062007400384b1044e01bc07180b51a9900760188097000a00cc016852906ae0704014803d09ce0574078801d1eb100f65768bc917862f0427283bd04d900c604a80050066133429480430062089c034806f152e139c0434031800a010c019802d0a5200c42738ee502ba0ed44a0810480632f245e183c30b820c0200ec3b500e100462668011013a0072008c0a7000a007c29480ad0066051c0148a2b0cde1c5423a8007002e2a4c11e837d1869001601e8131000a010404a8adb005200f40a3801714ae00c40a98033015a14a402e87070e1e1c2c63c8715193e2cac0e180a7163e2d7c0f780570f0e176c26988b3069602442728277002203dc07a81450a2a044c0a14041800a00f400b8a57028e00cc2948f1f072e144458f81c31655001601e8147099a005c52b8031006602b42948b4b00b62b6c0c180751e3e3cc41cb810f1ca21ad458f84690f4e242c03e847b000a01045b2408b82d22caa03ac029007a054c056852900ba1c2c38a8759007a00cc294813108c9016e01e813100b6025202ece4b1e262d7472d8b1e80b700f400b8a57006602b4294835d0d5e1c543ac8464807b00f456d802d001d01060948306807b2cfc266803d00ba001c02080ad06be1abc38a803304ce22a4016805b14ae0d142258cc3079a2694207891680b700cc26680ad0a520e5c58f805b0a761874130824b193e2caa02dc4cd115200b42f5851d1a36016c21a8b2b16660bac2418b4a807b2d9c1fd803c80bb2d9c202803d806602b4016852916da017400381c1007a2d7a02ecb6d0256010428581b709ce1d94717814d165500f62e084e5077a142c27d800700521c4c3138e4b01a500ee38886cf0c9a05b2019c033000e0e2c54d803b012a2c4a019c05d18062dac00f84cd015a00f45d3801f0a5221241da844b02162a6c0198b1280bb2dac02180ad099a14a461c805d02be16fc1e9405d803e14a40498417153500f64888b6b012603040ad403b815a2dac01d840518b100ee03984cd018214a43b887990cda001c3138e4b06fa30e2019c073099a0304019852901ce176c6018293053a055460e40398a520df4092401f828e005c0a9803b003e00e448580c101c60f1c2d1829300e900e60a381af003e00ec00b815318aa2c4c54d803d1c7a0a4c6018c1d1cb60cec1628ba6803f007c0118357002e054c01c814680770d5c00b8153028e017401d802300733c840b885a30072301201dc05d002e051c01d890b035e102462c403d807a051a01dc05d002e054c0a3812b094a14a401d803d019229940608eb30e86118c35a80690cea070c0ac851317ba2f8411e8a7680bb005c0a3801f00ba242c0d78c0280bb007c00b8153028e14a401d803d01820f1c2fa8074807b12942948a2b035e19b462a82ef187100ee252836b1cb6299451581af0cda315479b8118803f007c2ae84a5028e00ec00b81530a5200f46508ee50b4617d4357828f0e2a017469182a317aa070c050405d94d2327c01c8242807b0d5c3a3401f86ae005c0a983511b2a007c6b4855d0bea0d5c1a885a317d221cc29b8539036900e621a8765035a0a2a00bc38f0116054c0a38435002e2da462a835b009a06bc04a40178116054c130861d0a76141c0168caf00e614a40a380ad002e013402e803d0129005e056808b02a6098430e853b00c6145c283802d0e46005c6578341086a01cc2948147007201740148ceb0bbe0d5c0c1811d06be0f5c0cf86b510ce06543208675083625a202ec86f0ee61f7c405887b064a1cc40ed847d05b2190c0e586c70e6e091c1ed8f13098213a402e870702c61142056c4990159022e49a8153028e055c0b98b3f1dca168c0458d81087e018c6cc848d0f6d05ce2948007005205cc5b48c551e2a13940538c4082e705cc24c803b09b219bc33687150c4e3c4c26b8469095a13fc6cc8ba682e72dac24981730e26189c725838116b905ce5b58cab02d3029c5af415782a614a40a38157007600f45b48b2b005205a20abc157005205cc5958bc7178a126426c8e3b1e2905ce0b48b69129231520b4c16916d6063c25684b51b322c7a0b4c499145619bc33687150c4e327c7258f130231055e77a8ca10d5e1c545d98c9f1805054e0ab838902a5055e0a9802319f20bb40038241028e05a41af86ab18ea055a0b8c52918b22a742888bc882d3054c0b480230496058415e4169871e054a0abc161180608c45d941538a3a123412d845906ae00a443b888711021d441b1887882a3168c52b414795762ab40a3815102a6008c41c84b082a72b3c556814718e614945604151955a051c02684b0829701344424147958610145568acf1586101c552802915860fe40a38ac882930d5c0144143864a097a09ccb0f18a62d9c62484a3059104de44b8b1082672c4c62581d518a104c65568b6b07922d9a08dc3831011046661c8e5b174d045e1ab8cf9093a125c0118c54822b00f4359407b80f605ac178410f9336000a083c4131066122c21888348147185405188de820b030c0bf8c1e820704640f940c38ef20b5a05cc5c117fd02be2dd854a815b124c5b5402980520256203800680eb10d40ac406f96da) (ReplayFast.packedGroup 6 0x38bc19d815503f20b6c00e831480130e640018a6510e100060018001174a0e640018a990032008400f805d01e604040848eed16220a4c09b803518350006001839914ca00f400c80030732299402e801f02120404006852d0a5615740108097093e07b4079802713562b940198039040a32fc33586730cea0024345863700020fec4648ba1099e016c0cc80431702152408186230cce0b343308b7880870174068891880730a4c1468b91170200d62a780990f1100ce0798e64804f007c24f80f30bf9007e00f8027174d007e02e801f003200845898293183a0a6462c828d17c6153c53c841d024616b2013c01f00320084589828d17c60a6462c800318aa0e6454d8035018203cc0198101053a04243c440218216017200fc00318aa0e6454d80f30cae0df40de80068033007c014801900ba0cec0ad401f80060e6400f80c10961007e2528019028e0e6400180f3078e06bc08a8a65038601a200cc147003200841cc8753023a0cac1e380ff094a000c07985fd0ac206bc08a801f012204fc3428068804300641ab83d70e8e10242ec803911dd007e5c882ff15c9006604a835a80070e24001801f00ba0e6400c810900460d4c07980210136027c2808ce90bfa0ee2010c027000607340038019076a033c0248020804f017400181cd000e00640a7802180c636f200fc0030032001c02e839900460d4c62c802102f6053c5898299003e16f416a8be28043000c6288399003204241da80210f96001c011802d002613e4534809f1e3a338466e806b0a9a156c20f8057081900661da800707321334006802d028e335c1dd83c71e3a14bc79787250e4e043437d86a703a207ac6858ee711b5000e003801900ca017401183530086328435a864101e6051c058839900063b942d1817b0eca0a2c02981ad1cfe090a00cc05d0216001c013801900460d4c0218ca10d6a19d4031820680cb31cc02e406380ba042408080230eca259c21a815505b60074075402780ba0424080802306a603cc01e8ba919e638e4028810b0eca259c013843502aa0a8c16d82a70f1e03aa02ecb3f1806018c6008493073229fc07985fd00b9018e0118c05073229fc0798389180633e40038b3f00c617f4703843f10e62e1c08f81c31e6a2ecc0a3873f17fd018e18d86c880bb2e1c1cc8a7f01e6016412c8e5b17f2399459f405b89ee087202cc02d016e056c02c84d511be04d402d4059805a02dc02c888510ee0cd44054059805a02dc05181bb03160cd402c88da80b700b405b815b09aa240202cc8df102613546d181df1c921bdc2f18e9c80af0124131816507e500f61cc8a7f007a0d5c02b80951489015e02b8c731509015e02b8a56807b001c1cc803c80af0a4c438404784b2021201ec4b114ad00ce4a889f480630a74019803117d20564151828b10e100ce0168033007a0a8c2ec848900f60ba201ec90b087e21c2019ca650bb20bda018c00718362a141428b90803f03cc3b0401d817e05d200bc08f078e127421283be8017002c0468ca7018d00160028023039a011c00b803d006600b43fd807d103d005e01e803300520014011802d003a17643fd801704b6007a00bc0330052005c054802d0ff603e432286a311c2333c481401d806200cc0148017015200f401682f3067600743fd88e101f2078419b401d803a0012023c13b197500c600280330052005c1ab80230062011c02b8e07117a0d5c016818d01da02d2018c005007a008c2ec843f1195007e45b8903103e00c44844017802e007c52b4057800a008c019802906ae011c70383b5071e0542023c02d01b215a44a0404196ce314c32d8b0e807b00140118039007a00cc014835702c2020c05c8c02807b019c00b403981860642019c00500ca00b43ef815b04b621bc4428881101600c60ed80d506ae14a46d186f30df2072c32280fd1e7a00dc054801f0eda2dac7288511086500462c2887a800b004412d82cb000a3002008c005180200145b48c55115214a421a8c1b0022171c6e18030803b008c30c81cd0c2d00466278005805a14a426680050022096c28e81531b2e12340548603003a00cc46d88810fee016419c82271af900ce18f8046803b007426680110a3a123400280330a52171c018c8870052010c1e1865e803b007426680111b2e180c0a980a90a3a123412d8241000a00b4294804100ae00f403982270ace064c01c842b0cde092c0038715006100f626680050022096c0a980a9005a365c301803d00832204113804080af350c023c87705c2238411380f903c631b46d3401d899a00446cb860302a602a428e848d04b60014454802d05e600740038039044e00f4020c8db0fee35f4199403d8a5235ec46f827105c100e643b8881110e0f7c6a1401d85e60d5c02581c1005200f443b8881071a350a008c01d028e00cc00883c9000a007c01484cd015a28ac33686270072001a008c005003a051c00f8029015a0044515866f0e2a001c0198529193e11945e185c1080a2f22018c4cd10b6001401980ad115200b4294803107ba0db41e582f917710076266801d0082011c0428a64808f007400384b10009010626680a900e6007402080070a5200142e5866d0c4e0c9c01682610fbe21bc30e80f9195e190c779887a8083098430e853b00c6062200ec405003900f60e684291b22367a018ccab07ba)) (q (ReplayFast.packedGroup 6 0x54117402b800200aa00bc001002d0046003800f002100c612681ce802f00c411389868027008c18c40118002020457e8293025e0c12003c00f18e6001c2a78a790aba0004004800d00060cf419f81f5055e00fc247400798e6001c01b8002800f31cc00384b11b7a00040658043044e088457e8299157e27745c6801703862eda004c881000a00cc0298011085e004c3038045101600e4004838d10f20e8c43d80d7110a368c090806d0df201e4390804a802300cc029880b00220bcc04085e111090046022880b0006014c08e8035110a016443a859f064200146b186f30dee1b74303887d1bf615f41b584450a1a004202cc1e902d600640d240538012221a022c009110e2204442886101010026001804500a6221420180451016002401a800510f22204019887f1b461bcc36381410365014e02e806e808b000c44083a9000a011401a836300120f8c1ea887b015235cc0194045910a014c1b1800f008a19ec5824045801e02044058039025a0114417405390160cec08e8051810204b40078afc80632b7457382211491007e03e801e801f003c08580010256101c3ca80310e8e0142007c00f080e00040958d6907ae00c4028c8ed11ca194c474404d90da25aa025c1e30a1a378429a8089088201ea024c34301b5011636d8d0107ce0bf2021cb4501063032020c2510f1100be06280bd005d00fe1288034806f020401d800f0032267c1484019801e08dc01a8043008e006401b8049008a0d041a1803e806f000400c83a900820cc40028037076a00ec6278a9704f62d9c1f584d509a20722020c3a9004600ec1988041000d01261fd8e0480330c341bc8049061e008c6398037009600d46b2804d00322ffa026c3311219012e186837900920c3c0118c73006e0ed402180470076012c01a806b010a0e42025c55d001a0fec7028019001a1f52024c08118e6381a022c367010100fe742817711e209343ad813c807b242444380e1120500c6013801f1015006e0008a7e802b19fc3a14001807a00541c5800100623b041eb801b008a024c030805f00d20164001803500ce08dc03f82c300a500060268031076a0e2c0008ee5000d000600083d68063112c1c58385006a16143a3807300ca023444e80310cca226a00fc005103a206426a81e300e90026001840306263d2c0f485831a5a007c6bf8077018a053c00481670091007e18986ff1a5a100c30d81e90a4e02940d2400180020fec000802300762d64003838508122c8c01f8ca10d621bac35586b716d22b6c00f804500c62d74259855d16ca10645b3805100be0ddc0348b4b0eb2061c224878308f500fe01d8b6b04ce001a00fc14b167d000600f8001000d007e025800f15b62db437086b10e0a1aac35b8357068e0e3c5b48495000a263c0548b3f0c1a1354267858d01262dac2558b1f0a5607bc02d8c73007e07147788419081e0e142a0805105a22d74226837701f6007a025c00f15b62db437086b10e0a2dac01f84670b822d9a01fce0718e61d9201dc4050003101c01d8b1518b201c462983cb188a2db41728c1f18e600ec58a8c5916da00fc1ab80290096381c5ce866b0ce631e432780010076316403883cb188a139462983b5074210540be403b880e01c41e5808f16d62b6c5b38b5f0936170401d8c80811f0fe41ab8029026601c41a9835700520f2c1da8005011e170404884e5057e0e2c0ec4091961a075461e408f83da244c09c8c49142a30fc58782010c1a0d342a184e5007e19ac2848473057e133c2bd80ae800b001405b4065800a0192046c00505cd022e00282b4804b25b44c48024810f10240d3401d8166021c04583b70039022e1c382271865021e20583c3077a1b5a042c2b918cd020e14c8afc80f70f0435240759d163a042f1842080df00dc0a3406787ae011c0218066806b001401a4003800a000a036cf411e7901ae19f8253036901a61fb8042805725e460d400b83fe095401540018002002a033c1cd01dd0196000811080c70004093405d800202aa02cc001074d015e0e6816e801f0004007405380020f62024c1cd01d1011e00083ce808700046cf403d800234ba00dc1cd003500e600087e2806f0004066403580020992017c1cd005d00ce00087de806300043f0402d80021fea013c0010fa5008600087f8803f00043f2401d988e089c54a4019820e228c24588a0801b2cb401188b1150500261e6893d07ad000e1358001801200a41ab800100ba0e6452b8b6b006e00343b6801900462db402c82590676000c0368b4a80330004004802906ae00343b6802d028e0e646c6811701e6299400c8489022a2caa00cc00900520d5c1cc81eb04b2156406e400d801200a41ab8399001a29940238058801b0194000805d00462db4004802900422b6c37086b10e0a1ad432886ab0d161adc2668b6b131e0e6452b800d16961d942e1845715420714599860d08d614fc2a082d5070615bc08d8b5d0a1a0dd2004c05d0002016419d80df0012004c5b3400980020e6456d8b4b10f21d5c08e818716cd000e27284e701150006004800100060174165839904b2396c41e40098002006400183990012319c00e83908013006400083990006002412c80471cb600761b181b08013017400082a300320e640328021000600c40a483ee80030064010805d0202042400080090eca) (q (ReplayFast.packedGroup 4 0xd0400a8009058e132c15482ab013636d401a80050426135401788ed0bda007434740138102000c008800f0676021c2d28015002d004616583410676006401d8081001e004c005c0250012001c005808114b6004452a8a591e9a0f0c60984e109ce18d46a480e4804b0cec0078017802e002200cc00f000e2d9c0a3818515b5005e0038a87009a02ec0128225052e2b42008c007150e132c4c182890021004e040800f05960cec00a84cb0682004c00b803506820b1c154809b00120d0c12885b7091e001408e8019008e13544698179103a0084480845f0b5200f200bc2c70012003c0278007055200d41288213000a047424784d512c20bec02b88d2802b015412882530091004e1ab80290011004651d822515a1001e0408011000e003c26e40118012000c19d8081001e001c57880110046089c34e4011800e00045428293050e28fa003c007080a003c003838900220204436802b0011004600180810676003c70340078022001c00a808b0025005600880090046001c040800f000221b458282990b69004601a800700020044040800306820d0c004802b002a005c62f83e104a6262a00bc081052621b40208016802b0204003800900560a4c14a801100060d0401a824100020a8c0188a5b156a005c012863502163ad42738767059a) (ReplayFast.packedGroup 2 0x1800b00060024000802d1e96047402880268003002401980050102008426a85630002164c39d867d000e0824006400980060024005c00b0046020419d800f0ec90026004801f0035001e003822880170004009803b0102003c001834106760044005833b034600ec040800f0686))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20105 : (runProg 6 (evenMask 217) (s20105,get4 s20105 0) p20105).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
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
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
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
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [18, 39] [30] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6489 := (m.poolC false [27, 57] [30] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6637 := (m.poolC false [39, 45] [30] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h82 h84 h86 h88 h90 h100 h104 h106 h108 h110 h118
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s20105 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z886 u22 22),(R Z6588 u110 110),(R Z886 u22 22),(R Z886 u22 22)⟩,⟨(R u106 Z2171 106),(R (R (R Z7670 u28 28) u40 40) u104 104),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3263 127)⟩,⟨⟨(R Z164 u36 36),(R (R (R (R Z5204 u22 22) u84 84) u86 86) u112 112),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1285 u90 90),(R (R Z6825 u28 28) u110 110),(R Z1285 u90 90),(R Z1285 u90 90)⟩,(R u113 Z2531 113),Z3521⟩,⟨⟨(R u88 Z382 88),(R (R (R (R Z5413 u22 22) u86 86) u112 112) u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1512,(R Z7115 u28 28),Z1512,Z1512⟩,(R Z2777 u22 22),Z3765⟩,⟨⟨Z683,(R Z6176 u82 82),Z683,Z683⟩,⟨(R u100 Z1848 100),(R (R Z7325 u40 40) u104 104),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R u63 Z3031 63),(R (R (R Z4260 u22 22) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4970 u76 76) u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z973,(R (R (R Z6648 u40 40) u104 104) u118 118),Z973,Z973⟩,⟨Z2341,Z7722,Z2341,Z2341⟩,Z3317⟩,⟨⟨(R u65 Z232 65),(R (R Z5303 u84 84) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1366 u28 28),(R Z6881 u118 118),(R Z1366 u28 28),(R Z1366 u28 28)⟩,(R u49 Z2549 49),Z3616⟩,⟨⟨(R u65 Z441 65),(R (R Z5583 u90 90) u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z7184 u82 82) u110 110),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u127 Z2847 127),Z3829⟩,⟨⟨(R Z719 u110 110),(R Z6248 u28 28),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1896,(R (R Z7377 u40 40) u104 104),Z1896,Z1896⟩,(R u63 Z3136 63),(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5085 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1129,(R Z6736 u28 28),Z1129,Z1129⟩,⟨(R Z2369 u42 42),(R (R Z7800 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,Z3380⟩,⟨⟨Z286,(R (R (R (R Z5334 u22 22) u86 86) u90 90) u107 107),Z286,Z286⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z6985 u40 40) u104 104),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u113 Z2632 113),Z3661⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z5972,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u88 Z1649 88),(R (R (R Z7234 u28 28) u82 82) u110 110),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u49 Z2917 49),Z3874⟩,⟨⟨(R u79 Z748 79),(R (R Z6324 u40 40) u104 104),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1934,(R (R Z7461 u40 40) u104 104),Z1934,Z1934⟩,Z3194,Z4617⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5179 u107 107) u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z6767 u28 28),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,(R (R Z2479 u40 40) u44 44),Z3460⟩,⟨⟨(R u79 Z331 79),(R (R Z5372 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1482,Z7055,Z1482,Z1482⟩,Z2700,Z3724⟩,⟨⟨(R u15 Z622 15),(R (R Z6076 u40 40) u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1737 u42 42),(R (R Z7268 u82 82) u110 110),(R Z1737 u42 42),(R Z1737 u42 42)⟩,Z2976,(R (R Z4098 u76 76) u107 107)⟩,⟨⟨(R u15 Z766 15),Z6500,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2025 u104 104),(R (R Z7615 u40 40) u104 104),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3237 63),(R Z4775 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4917 u76 76) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R (R Z6604 u40 40) u104 104),Z917,Z917⟩,⟨(R u108 (R u106 Z2178 106) 108),(R (R (R Z7683 u28 28) u110 110) u118 118),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,(R u63 Z3267 63)⟩,⟨⟨(R u100 Z174 100),(R Z5209 u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨Z1294,Z6838,Z1294,Z1294⟩,(R u113 Z2535 113),Z3542⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1522 u22 22),Z7127,(R Z1522 u22 22),(R Z1522 u22 22)⟩,(R u63 Z2808 63),Z3794⟩,⟨⟨Z691,(R Z6196 u82 82),Z691,Z691⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z7339 u28 28) u110 110),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,(R u127 Z3062 127),(R (R Z4269 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z992 u24 24) u28 28),Z6672,(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨(R Z2345 u110 110),(R (R Z7748 u40 40) u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3324⟩,⟨⟨Z247,(R (R Z5309 u84 84) u112 112),Z247,Z247⟩,⟨Z1375,(R (R Z6905 u28 28) u82 82),Z1375,Z1375⟩,(R u113 Z2575 113),Z3620⟩,⟨⟨(R u65 Z452 65),(R Z5807 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z7194 u82 82),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,Z2859,Z3842⟩,⟨⟨(R Z723 u110 110),Z6264,(R Z723 u110 110),(R Z723 u110 110)⟩,⟨Z1906,(R Z7392 u110 110),Z1906,Z1906⟩,(R u127 Z3153 127),(R (R (R Z4306 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5109 u90 90) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1154 u24 24),Z6745,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2374 u42 42),(R (R (R Z7819 u40 40) u104 104) u110 110),(R Z2374 u42 42),(R Z2374 u42 42)⟩,Z3399⟩,⟨⟨Z295,(R (R (R (R Z5338 u22 22) u86 86) u90 90) u124 124),Z295,Z295⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z7018 u40 40) u104 104) u110 110),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,(R u113 Z2636 113),Z3682⟩,⟨⟨(R u15 Z525 15),Z5988,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7240 u82 82),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u49 Z2932 49),Z3881⟩,⟨⟨(R u79 Z753 79),Z6420,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1944,(R (R Z7473 u40 40) u104 104),Z1944,Z1944⟩,Z3200,(R Z4694 u112 112)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5189 u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z6777 u118 118),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,(R u49 Z2514 49),Z3467⟩,⟨⟨(R u79 Z341 79),(R (R (R Z5386 u22 22) u86 86) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1494,Z7067,Z1494,Z1494⟩,(R u49 Z2719 49),Z3745⟩,⟨⟨(R u79 Z646 79),Z6120,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 Z1756 106),(R (R (R Z7275 u40 40) u82 82) u104 104),(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R Z2988 u42 42),Z4146⟩,⟨⟨(R u79 Z787 79),Z6532,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2096,(R (R (R Z7636 u28 28) u40 40) u104 104),Z2096,Z2096⟩,(R u127 Z3249 127),(R (R (R Z4785 u22 22) u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4940 u22 22) u76 76) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z6631 u40 40) u104 104),Z941,Z941⟩,⟨(R Z2214 u44 44),(R (R Z7690 u40 40) u104 104),(R Z2214 u44 44),(R Z2214 u44 44)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u1 Z201 1),(R (R (R Z5231 u84 84) u90 90) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1298,(R Z6846 u118 118),Z1298,Z1298⟩,(R u113 Z2540 113),Z3575⟩,⟨⟨(R u1 Z408 1),(R Z5558 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1536,(R (R Z7155 u40 40) u104 104),Z1536,Z1536⟩,(R u63 Z2821 63),Z3810⟩,⟨⟨Z702,(R (R (R Z6207 u40 40) u82 82) u104 104),Z702,Z702⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z7346 u40 40) u104 104),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,(R (R Z3094 u28 28) u44 44),(R (R Z4277 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5068 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1046 u22 22),Z6715,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2352,(R (R Z7753 u40 40) u104 104),Z2352,Z2352⟩,Z3328⟩,⟨⟨(R Z270 u22 22),(R (R Z5318 u22 22) u86 86),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1382,(R Z6920 u28 28),Z1382,Z1382⟩,(R u49 Z2596 49),Z3637⟩,⟨⟨Z480,(R Z5865 u112 112),Z480,Z480⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z7216 u82 82),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,(R (R Z2883 u24 24) u40 40),Z3854⟩,⟨⟨(R u15 Z735 15),Z6272,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1922,(R (R Z7416 u40 40) u104 104),Z1922,Z1922⟩,(R u127 Z3164 127),(R (R Z4408 u90 90) u112 112)⟩⟩,⟨⟨⟨Z88,(R Z5159 u107 107),Z88,Z88⟩,⟨(R u88 Z1161 88),(R (R Z6752 u28 28) u82 82),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R (R Z7828 u40 40) u104 104) u110 110) u118 118),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3420⟩,⟨⟨(R Z299 u86 86),(R (R Z5354 u22 22) u86 86),(R Z299 u86 86),(R Z299 u86 86)⟩,⟨Z1455,(R Z7037 u82 82),Z1455,Z1455⟩,Z2654,Z3699⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z6004 u40 40) u104 104),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z7247 u82 82),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2952 113),(R (R Z3911 u22 22) u86 86)⟩,⟨⟨Z758,(R Z6444 u118 118),Z758,Z758⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7575 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R (R Z3224 u110 110) u118 118),(R Z4733 u76 76)⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5194 u22 22) u84 84) u86 86) u90 90),Z139,Z139⟩,⟨Z1241,(R (R Z6786 u40 40) u104 104),Z1241,Z1241⟩,(R u49 Z2518 49),Z3493⟩,⟨⟨Z349,(R (R (R Z5393 u22 22) u86 86) u112 112),Z349,Z349⟩,⟨Z1499,Z7096,Z1499,Z1499⟩,(R u113 Z2744 113),Z3756⟩,⟨⟨(R u79 Z657 79),Z6140,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1786 u36 36),(R (R (R Z7288 u82 82) u110 110) u118 118),(R Z1786 u36 36),(R Z1786 u36 36)⟩,(R u106 Z2997 106),(R (R (R Z4190 u22 22) u84 84) u86 86)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z6543 u40 40) u104 104),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2108 u42 42),(R Z7642 u28 28),(R Z2108 u42 42),(R Z2108 u42 42)⟩,(R u127 Z3253 127),(R (R Z4791 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4948 u22 22) u76 76) u86 86) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z965 u84 84),(R (R (R Z6640 u40 40) u104 104) u110 110),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z2302,(R (R (R Z7714 u40 40) u104 104) u110 110),Z2302,Z2302⟩,(R u127 Z3292 127)⟩,⟨⟨(R u65 Z221 65),(R Z5259 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1308,(R (R Z6866 u40 40) u104 104),Z1308,Z1308⟩,(R u49 Z2545 49),Z3602⟩,⟨⟨(R u1 Z426 1),(R (R Z5576 u90 90) u107 107),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1550 u86 86),(R Z7175 u82 82),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u127 Z2837 127),Z3816⟩,⟨⟨Z709,(R (R Z6228 u82 82) u118 118),Z709,Z709⟩,⟨Z1886,Z7352,Z1886,Z1886⟩,Z3124,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5077 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1071 u86 86),Z6728,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2362,(R (R (R Z7780 u40 40) u104 104) u118 118),Z2362,Z2362⟩,Z3359⟩,⟨⟨Z275,(R (R (R Z5328 u22 22) u86 86) u90 90),Z275,Z275⟩,⟨Z1389,(R (R Z6964 u40 40) u104 104),Z1389,Z1389⟩,(R u113 Z2621 113),Z3644⟩,⟨⟨(R Z484 u42 42),Z5918,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z1631 u24 24) u28 28),(R (R Z7227 u28 28) u82 82),(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,(R u88 Z2903 88),Z3863⟩,⟨⟨(R u79 Z744 79),Z6300,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1930,(R (R Z7437 u40 40) u104 104),Z1930,Z1930⟩,Z3177,Z4542⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5163 u124 124),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1216 88),(R (R Z6760 u82 82) u110 110),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z7832 u40 40) u104 104) u118 118),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,Z3437⟩,⟨⟨(R u15 Z315 15),(R (R (R Z5367 u22 22) u86 86) u107 107),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1478,(R Z7043 u82 82),Z1478,Z1478⟩,(R Z2671 u36 36),Z3706⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z6040,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R (R Z1733 u36 36) u42 42),(R Z7254 u82 82),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,(R u113 Z2958 113),(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z762 15),(R (R (R Z6468 u28 28) u40 40) u104 104),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z2001 u40 40),Z7587,(R Z2001 u40 40),(R Z2001 u40 40)⟩,(R (R Z3228 u110 110) u118 118),(R (R Z4752 u22 22) u86 86)⟩⟩,⟨⟨⟨Z152,(R (R (R Z5199 u22 22) u84 84) u86 86),Z152,Z152⟩,⟨Z1273,Z6817,Z1273,Z1273⟩,(R u113 Z2527 113),Z3505⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z5409 u22 22) u86 86),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1504,Z7106,Z1504,Z1504⟩,Z2767,Z3761⟩,⟨⟨Z669,(R Z6156 u110 110),Z669,Z669⟩,⟨(R u100 Z1798 100),(R (R Z7300 u40 40) u104 104),(R u100 Z1798 100),(R u100 Z1798 100)⟩,(R u63 Z3019 63),(R (R Z4254 u22 22) u86 86)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z6568,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R (R (R Z7653 u28 28) u40 40) u104 104),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,(R u127 Z3257 127),(R (R (R Z4797 u22 22) u86 86) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4907 u76 76) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u22 22),(R Z6596 u118 118),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u106 Z2172 106),(R (R (R (R Z7671 u28 28) u40 40) u104 104) u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,Z3264⟩,⟨⟨(R Z165 u36 36),(R (R (R Z5205 u22 22) u84 84) u86 86),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1286 u90 90),(R Z6828 u28 28),(R Z1286 u90 90),(R Z1286 u90 90)⟩,(R u113 Z2532 113),Z3524⟩,⟨⟨(R u88 Z385 88),(R (R (R Z5414 u22 22) u86 86) u112 112),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1513,(R Z7117 u28 28),Z1513,Z1513⟩,(R Z2778 u22 22),Z3773⟩,⟨⟨Z688,(R Z6184 u82 82),Z688,Z688⟩,⟨(R u108 (R u100 Z1852 100) 108),Z7331,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,(R u63 Z3036 63),(R (R Z4262 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4976 u76 76) u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z974,(R (R Z6651 u40 40) u104 104),Z974,Z974⟩,⟨(R Z2342 u110 110),(R Z7729 u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3318⟩,⟨⟨(R u65 Z237 65),(R Z5306 u84 84),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1369,Z6882,Z1369,Z1369⟩,(R u49 Z2550 49),Z3617⟩,⟨⟨(R u65 Z446 65),Z5791,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z7186 u82 82) u118 118),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u127 Z2849 127),Z3830⟩,⟨⟨(R Z720 u110 110),Z6252,(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1899,(R (R (R Z7379 u40 40) u104 104) u110 110),Z1899,Z1899⟩,(R u63 Z3140 63),(R (R (R Z4298 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5086 u22 22) u86 86) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1141,Z6738,Z1141,Z1141⟩,⟨(R Z2370 u42 42),(R (R (R Z7801 u40 40) u104 104) u118 118),(R Z2370 u42 42),(R Z2370 u42 42)⟩,Z3392⟩,⟨⟨Z288,(R (R (R Z5335 u22 22) u86 86) u90 90),Z288,Z288⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z6994 u40 40) u104 104),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,(R u113 Z2633 113),Z3666⟩,⟨⟨Z512,Z5980,Z512,Z512⟩,⟨(R u88 Z1650 88),(R (R Z7235 u28 28) u82 82),(R u88 Z1650 88),(R u88 Z1650 88)⟩,(R u49 Z2920 49),Z3875⟩,⟨⟨(R u79 Z749 79),Z6408,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1941,(R (R (R Z7470 u40 40) u104 104) u110 110),Z1941,Z1941⟩,Z3195,(R Z4628 u107 107)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z5182 u107 107),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),Z6768,(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,(R u49 Z2509 49),Z3463⟩,⟨⟨(R u79 Z334 79),(R (R Z5382 u22 22) u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1490,Z7057,Z1490,Z1490⟩,(R u49 Z2701 49),Z3733⟩,⟨⟨(R u15 Z630 15),(R Z6104 u82 82),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R Z7270 u82 82) u118 118),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,Z2978,(R (R Z4100 u76 76) u107 107)⟩,⟨⟨(R u15 Z767 15),(R (R Z6507 u40 40) u104 104),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2027 u104 104),(R (R (R Z7616 u40 40) u104 104) u118 118),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3241 63),(R (R Z4780 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,Z6608,Z922,Z922⟩,⟨(R u106 Z2182 106),(R (R Z7684 u28 28) u110 110),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u63 Z3268 63)⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z5214 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1295,Z6840,Z1295,Z1295⟩,(R u113 Z2536 113),Z3553⟩,⟨⟨(R u88 Z396 88),(R (R Z5553 u90 90) u107 107),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨(R Z1525 u22 22),(R (R Z7130 u40 40) u104 104),(R Z1525 u22 22),(R Z1525 u22 22)⟩,(R u63 Z2811 63),Z3795⟩,⟨⟨Z692,(R Z6200 u82 82),Z692,Z692⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z7340 u28 28),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R (R Z3068 u107 107) u124 124),(R (R Z4270 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5057 u22 22) u84 84) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,(R Z6700 u110 110),Z1037,Z1037⟩,⟨Z2347,(R (R (R Z7750 u40 40) u104 104) u110 110),Z2347,Z2347⟩,Z3325⟩,⟨⟨Z262,(R (R Z5310 u84 84) u124 124),Z262,Z262⟩,⟨Z1376,(R Z6906 u82 82),Z1376,Z1376⟩,(R (R Z2593 u82 82) u118 118),Z3632⟩,⟨⟨Z459,(R Z5809 u124 124),Z459,Z459⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,Z2860,Z3847⟩,⟨⟨(R u15 Z727 15),(R (R Z6265 u40 40) u104 104),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1918,(R Z7395 u118 118),Z1918,Z1918⟩,(R u127 Z3154 127),(R (R (R Z4308 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5110 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u88 Z1156 88),Z6747,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2401,(R (R (R Z7821 u40 40) u104 104) u118 118),Z2401,Z2401⟩,Z3412⟩,⟨⟨(R Z296 u86 86),(R (R (R Z5339 u22 22) u86 86) u90 90),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R Z7019 u40 40) u104 104),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u90 90) u124 124)⟩,Z2645,Z3683⟩,⟨⟨(R u15 Z531 15),Z5992,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z7241 u40 40) u82 82) u104 104),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2940 113),Z3883⟩,⟨⟨(R u79 Z754 79),(R (R Z6423 u40 40) u104 104),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1957,(R Z7567 u28 28),Z1957,Z1957⟩,Z3201,Z4698⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5191,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z6778,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,(R u49 Z2515 49),Z3488⟩,⟨⟨(R u79 Z343 79),(R (R Z5387 u22 22) u86 86),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1495,Z7071,Z1495,Z1495⟩,(R u113 Z2738 113),Z3746⟩,⟨⟨(R u79 Z647 79),Z6128,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1765,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z1765,Z1765⟩,(R Z2989 u42 42),(R Z4174 u112 112)⟩,⟨⟨(R u79 Z792 79),Z6536,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z2104 u42 42),(R (R Z7639 u28 28) u110 110),(R Z2104 u42 42),(R Z2104 u42 42)⟩,(R u127 Z3250 127),(R (R Z4787 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4941 u22 22) u76 76) u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z960,(R (R Z6632 u40 40) u104 104),Z960,Z960⟩,⟨Z2295,(R Z7693 u110 110),Z2295,Z2295⟩,(R u63 Z3272 63)⟩,⟨⟨(R u1 Z206 1),(R Z5235 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1305,(R (R Z6856 u40 40) u104 104),Z1305,Z1305⟩,(R u49 Z2542 49),Z3578⟩,⟨⟨(R u1 Z411 1),(R (R Z5562 u90 90) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1542,(R (R (R Z7156 u40 40) u104 104) u118 118),Z1542,Z1542⟩,(R u63 Z2824 63),Z3811⟩,⟨⟨Z703,(R (R (R Z6208 u40 40) u82 82) u104 104),Z703,Z703⟩,⟨Z1871,(R Z7349 u110 110),Z1871,Z1871⟩,(R (R Z3095 u28 28) u44 44),(R (R Z4278 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5069 u84 84) u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1048 u22 22),(R Z6719 u28 28),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2356,(R Z7766 u118 118),Z2356,Z2356⟩,Z3351⟩,⟨⟨(R Z271 u22 22),(R (R Z5319 u22 22) u86 86),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1383,Z6921,Z1383,Z1383⟩,(R u49 Z2597 49),Z3639⟩,⟨⟨(R Z481 u42 42),(R Z5870 u112 112),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R Z1628 u24 24) u28 28),(R (R (R Z7220 u40 40) u82 82) u104 104),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,(R (R Z2884 u24 24) u40 40),Z3858⟩,⟨⟨(R u15 Z741 15),(R Z6280 u110 110),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1923,(R (R (R Z7427 u28 28) u40 40) u104 104),Z1923,Z1923⟩,(R u127 Z3165 127),Z4518⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5160,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1162 88),(R Z6753 u82 82),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z7829 u40 40) u104 104) u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3432⟩,⟨⟨Z300,(R (R (R Z5361 u22 22) u86 86) u124 124),Z300,Z300⟩,⟨Z1465,(R Z7040 u82 82),Z1465,Z1465⟩,Z2656,Z3701⟩,⟨⟨Z567,(R Z6024 u118 118),Z567,Z567⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7249 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2953 113),(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R u15 Z759 15),Z6448,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z7577 u28 28),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,(R Z3225 u118 118),(R (R (R Z4735 u22 22) u76 76) u86 86)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5195 u22 22) u84 84) u86 86),Z141,Z141⟩,⟨Z1242,Z6790,Z1242,Z1242⟩,(R u49 Z2524 49),Z3495⟩,⟨⟨Z353,(R (R (R (R Z5404 u22 22) u86 86) u107 107) u112 112),Z353,Z353⟩,⟨Z1500,(R (R Z7100 u40 40) u104 104),Z1500,Z1500⟩,(R u113 Z2745 113),Z3758⟩,⟨⟨(R u79 Z658 79),(R (R Z6143 u40 40) u104 104),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1787 u36 36),(R (R Z7290 u82 82) u118 118),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R u106 Z3008 106),(R (R (R Z4191 u22 22) u84 84) u86 86)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z6544 u40 40) u104 104),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u106 Z2115 106),(R (R (R Z7645 u28 28) u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,(R u127 Z3254 127),(R (R (R Z4793 u22 22) u86 86) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),(R (R Z6643 u40 40) u104 104),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2314,(R (R Z7715 u40 40) u104 104),Z2314,Z2314⟩,(R u127 Z3294 127)⟩,⟨⟨(R u65 Z225 65),(R Z5277 u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1311 u28 28),(R (R (R Z6867 u40 40) u104 104) u118 118),(R Z1311 u28 28),(R Z1311 u28 28)⟩,(R u49 Z2546 49),Z3613⟩,⟨⟨(R u65 Z434 65),(R (R Z5577 u90 90) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z7177 u82 82),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,(R u127 Z2840 127),Z3817⟩,⟨⟨Z711,(R Z6232 u82 82),Z711,Z711⟩,⟨Z1891,(R (R Z7355 u40 40) u104 104),Z1891,Z1891⟩,(R u63 Z3125 63),(R (R (R Z4290 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5079 u22 22) u86 86),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1072 u86 86),(R Z6731 u82 82),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2363,(R (R Z7781 u40 40) u104 104),Z2363,Z2363⟩,Z3372⟩,⟨⟨Z277,(R (R (R Z5329 u22 22) u86 86) u90 90),Z277,Z277⟩,⟨Z1390,(R (R (R Z6975 u28 28) u40 40) u104 104),Z1390,Z1390⟩,(R u113 Z2622 113),Z3647⟩,⟨⟨(R Z485 u42 42),Z5959,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u88 Z1643 88),(R (R Z7228 u28 28) u82 82),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R (R Z2906 u104 104) u118 118),Z3864⟩,⟨⟨(R u79 Z745 79),Z6312,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1931,Z7441,Z1931,Z1931⟩,Z3182,Z4590⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5164,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u88 Z1217 88),(R (R Z6762 u82 82) u118 118),(R u88 Z1217 88),(R u88 Z1217 88)⟩,(R (R Z2476 u40 40) u44 44),Z3452⟩,⟨⟨(R u15 Z318 15),(R (R (R Z5369 u22 22) u86 86) u112 112),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1479,(R (R (R Z7046 u40 40) u82 82) u104 104),Z1479,Z1479⟩,(R u100 Z2679 100),Z3716⟩,⟨⟨Z618,Z6064,Z618,Z618⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z7255 u82 82) u118 118),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,Z2961,(R (R (R Z4059 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z763 15),(R Z6482 u28 28),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2002 u40 40),(R (R Z7590 u40 40) u104 104),(R Z2002 u40 40),(R Z2002 u40 40)⟩,(R (R Z3229 u110 110) u118 118),Z4757⟩⟩,⟨⟨⟨Z155,(R (R (R Z5200 u22 22) u84 84) u86 86),Z155,Z155⟩,⟨Z1274,(R Z6818 u28 28),Z1274,Z1274⟩,(R u113 Z2528 113),Z3506⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R (R Z5410 u22 22) u86 86) u124 124),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1506,(R Z7107 u28 28),Z1506,Z1506⟩,Z2774,Z3762⟩,⟨⟨Z671,(R Z6164 u118 118),Z671,Z671⟩,⟨(R Z1817 u107 107),Z7304,(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u63 Z3023 63),(R (R (R Z4257 u22 22) u86 86) u90 90)⟩,⟨⟨Z878,Z6572,Z878,Z878⟩,⟨(R u108 (R u106 Z2165 106) 108),(R (R (R Z7660 u28 28) u40 40) u104 104),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,(R u127 Z3258 127),(R (R Z4798 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4910 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z888,Z6600,Z888,Z888⟩,⟨(R u108 (R u106 Z2176 106) 108),(R (R (R Z7672 u28 28) u40 40) u104 104),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,(R u63 Z3265 63)⟩,⟨⟨(R Z166 u36 36),(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),(R Z166 u36 36),(R Z166 u36 36)⟩,⟨Z1287,(R (R Z6832 u40 40) u104 104),Z1287,Z1287⟩,(R u113 Z2533 113),Z3536⟩,⟨⟨Z390,(R (R (R Z5415 u22 22) u86 86) u124 124),Z390,Z390⟩,⟨Z1516,(R (R Z7121 u40 40) u104 104),Z1516,Z1516⟩,(R Z2779 u22 22),Z3774⟩,⟨⟨Z689,(R (R Z6186 u28 28) u82 82),Z689,Z689⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z7333 u28 28),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u63 Z3037 63),(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5008 u76 76) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z980,(R (R Z6652 u40 40) u104 104),Z980,Z980⟩,⟨(R Z2343 u110 110),(R (R Z7734 u40 40) u104 104),(R Z2343 u110 110),(R Z2343 u110 110)⟩,Z3319⟩,⟨⟨(R u65 Z238 65),(R (R Z5307 u84 84) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1370,(R (R Z6894 u40 40) u104 104),Z1370,Z1370⟩,(R u49 Z2551 49),Z3618⟩,⟨⟨(R u65 Z449 65),(R Z5792 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z7187 u82 82),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u127 Z2850 127),Z3831⟩,⟨⟨(R Z721 u110 110),Z6256,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1901,(R (R Z7380 u40 40) u104 104),Z1901,Z1901⟩,(R u127 Z3151 127),(R (R (R Z4300 u22 22) u86 86) u112 112)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5087 u22 22) u86 86),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1142,(R (R Z6741 u40 40) u104 104),Z1142,Z1142⟩,⟨(R Z2371 u42 42),(R (R Z7802 u40 40) u104 104),(R Z2371 u42 42),(R Z2371 u42 42)⟩,Z3395⟩,⟨⟨Z291,(R (R (R (R Z5336 u22 22) u86 86) u90 90) u112 112),Z291,Z291⟩,⟨(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R Z7009 u40 40) u104 104),(R (R (R Z1443 u76 76) u90 90) u124 124),(R (R (R Z1443 u76 76) u90 90) u124 124)⟩,(R u113 Z2634 113),Z3668⟩,⟨⟨(R u15 Z518 15),(R Z5982 u28 28),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1655,(R (R (R Z7236 u28 28) u82 82) u118 118),Z1655,Z1655⟩,(R u49 Z2921 49),Z3878⟩,⟨⟨(R u79 Z750 79),Z6412,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1942,(R (R Z7471 u40 40) u104 104),Z1942,Z1942⟩,Z3196,(R Z4676 u107 107)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5183 u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z6772 u40 40) u104 104),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,(R u49 Z2510 49),Z3464⟩,⟨⟨(R u79 Z335 79),(R (R (R Z5384 u22 22) u86 86) u107 107),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1492,(R (R Z7061 u40 40) u104 104),Z1492,Z1492⟩,(R u49 Z2706 49),Z3735⟩,⟨⟨(R u15 Z634 15),Z6108,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R (R Z7272 u40 40) u82 82) u104 104),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,Z2980,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R u15 Z768 15),(R (R Z6508 u40 40) u104 104),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2028 u104 104),(R (R Z7617 u40 40) u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u63 Z3247 63),(R Z4783 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4924 u76 76) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z924,(R Z6624 u118 118),Z924,Z924⟩,⟨(R (R u106 Z2187 106) u110 110),(R (R Z7687 u28 28) u118 118),(R (R u106 Z2187 106) u110 110),(R (R u106 Z2187 106) u110 110)⟩,(R u63 Z3269 63)⟩,⟨⟨Z194,(R (R Z5224 u84 84) u90 90),Z194,Z194⟩,⟨Z1296,(R (R Z6841 u40 40) u104 104),Z1296,Z1296⟩,(R u113 Z2537 113),Z3560⟩,⟨⟨(R Z401 u104 104),(R Z5554 u90 90),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1529,(R (R Z7145 u40 40) u104 104),Z1529,Z1529⟩,(R u63 Z2814 63),Z3799⟩,⟨⟨Z694,(R Z6204 u82 82),Z694,Z694⟩,⟨(R u100 Z1860 100),(R Z7342 u28 28),(R u100 Z1860 100),(R u100 Z1860 100)⟩,Z3073,(R (R Z4271 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5060 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R Z6712 u118 118),Z1038,Z1038⟩,⟨Z2350,(R (R Z7751 u40 40) u104 104),Z2350,Z2350⟩,Z3326⟩,⟨⟨(R Z268 u22 22),(R (R (R Z5313 u22 22) u86 86) u90 90),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1377,(R (R (R Z6910 u40 40) u82 82) u104 104),Z1377,Z1377⟩,Z2594,Z3633⟩,⟨⟨Z471,Z5810,Z471,Z471⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z7199 u82 82),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,Z2870,Z3848⟩,⟨⟨(R u15 Z728 15),(R (R Z6266 u40 40) u104 104),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1919,Z7396,Z1919,Z1919⟩,(R u127 Z3162 127),(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5144 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u88 Z1158 88),(R Z6749 u82 82),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z7822 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3417⟩,⟨⟨(R Z297 u86 86),(R (R Z5351 u22 22) u86 86),(R Z297 u86 86),(R Z297 u86 86)⟩,⟨Z1447,(R (R (R Z7020 u40 40) u104 104) u118 118),Z1447,Z1447⟩,Z2647,Z3684⟩,⟨⟨(R u79 Z550 79),Z5996,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7244 u82 82) u110 110),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2943 113),Z3884⟩,⟨⟨(R u79 Z755 79),(R (R Z6424 u40 40) u104 104),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z7568 u28 28),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,Z3210,(R Z4710 u112 112)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z5192 u124 124),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1235,(R Z6781 u28 28),Z1235,Z1235⟩,(R u49 Z2516 49),Z3489⟩,⟨⟨(R u79 Z344 79),(R (R (R Z5388 u22 22) u86 86) u124 124),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1496,(R (R Z7075 u40 40) u104 104),Z1496,Z1496⟩,(R u113 Z2739 113),Z3747⟩,⟨⟨(R u79 Z648 79),Z6132,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1782,(R (R (R Z7277 u40 40) u82 82) u104 104),Z1782,Z1782⟩,(R Z2990 u42 42),Z4178⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z6540,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2105 u42 42),(R Z7640 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R u127 Z3251 127),(R (R Z4788 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4943 u22 22) u76 76) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R (R (R Z6637 u40 40) u104 104) u110 110),Z961,Z961⟩,⟨Z2300,(R Z7708 u110 110),Z2300,Z2300⟩,(R u63 Z3273 63)⟩,⟨⟨(R u1 Z211 1),(R Z5239 u84 84),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1306,(R Z6861 u118 118),Z1306,Z1306⟩,(R u49 Z2543 49),Z3589⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5573 u90 90) u107 107) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1547 u86 86) u90 90),(R (R Z7157 u40 40) u104 104),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,(R u63 Z2826 63),Z3813⟩,⟨⟨Z705,(R Z6212 u82 82),Z705,Z705⟩,⟨Z1873,Z7350,Z1873,Z1873⟩,(R (R Z3096 u28 28) u44 44),(R (R Z4279 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5072 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1064,Z6721,Z1064,Z1064⟩,⟨Z2357,(R (R Z7769 u40 40) u104 104),Z2357,Z2357⟩,Z3352⟩,⟨⟨(R Z272 u22 22),(R (R (R Z5323 u22 22) u86 86) u112 112),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1387,Z6929,Z1387,Z1387⟩,(R u49 Z2598 49),Z3641⟩,⟨⟨(R Z482 u42 42),(R Z5886 u82 82),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R Z1629 u28 28),(R Z7224 u82 82),(R Z1629 u28 28),(R Z1629 u28 28)⟩,(R (R Z2885 u24 24) u40 40),Z3860⟩,⟨⟨(R u79 Z742 79),(R Z6288 u118 118),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1924,(R Z7431 u28 28),Z1924,Z1924⟩,(R u127 Z3166 127),Z4534⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z5161 u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1171,(R Z6754 u82 82),Z1171,Z1171⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z7830 u40 40) u104 104) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3433⟩,⟨⟨(R u15 Z308 15),(R (R Z5362 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1470,(R (R Z7041 u28 28) u82 82),Z1470,Z1470⟩,Z2665,Z3703⟩,⟨⟨Z576,Z6028,Z576,Z576⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2955 113),(R Z4028 u107 107)⟩,⟨⟨(R u15 Z760 15),(R Z6460 u28 28),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z7581 u40 40) u104 104),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R Z3226 u110 110),(R (R Z4737 u76 76) u90 90)⟩⟩,⟨⟨⟨Z147,(R (R (R Z5196 u22 22) u84 84) u86 86),Z147,Z147⟩,⟨Z1259,(R Z6806 u28 28),Z1259,Z1259⟩,(R u113 Z2525 113),Z3496⟩,⟨⟨Z354,(R (R (R Z5405 u22 22) u86 86) u107 107),Z354,Z354⟩,⟨Z1501,(R Z7103 u110 110),Z1501,Z1501⟩,(R Z2750 u118 118),Z3759⟩,⟨⟨(R u79 Z659 79),(R (R Z6144 u40 40) u104 104),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1788 u36 36),(R Z7291 u82 82),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z3013 u90 90) u124 124),(R (R Z4198 u84 84) u90 90)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z6548,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u106 Z2116 106),(R (R Z7648 u28 28) u110 110),(R u106 Z2116 106),(R u106 Z2116 106)⟩,(R u127 Z3255 127),(R (R Z4794 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z967 u84 84),(R (R Z6644 u40 40) u104 104),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2319,(R (R (R Z7716 u40 40) u104 104) u118 118),Z2319,Z2319⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z5281 u84 84) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1341,(R (R Z6868 u40 40) u104 104),Z1341,Z1341⟩,(R u49 Z2547 49),Z3614⟩,⟨⟨(R u65 Z437 65),(R Z5580 u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1552 u86 86) u90 90),(R Z7178 u82 82),(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,(R u127 Z2841 127),Z3823⟩,⟨⟨Z714,Z6236,Z714,Z714⟩,⟨Z1893,(R (R Z7363 u40 40) u104 104),Z1893,Z1893⟩,(R u63 Z3127 63),(R (R (R Z4292 u22 22) u86 86) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5083 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1074 u86 86),Z6732,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2364,(R (R Z7797 u40 40) u104 104),Z2364,Z2364⟩,Z3375⟩,⟨⟨Z282,(R (R (R Z5331 u22 22) u86 86) u90 90),Z282,Z282⟩,⟨Z1392,(R Z6979 u28 28),Z1392,Z1392⟩,(R u113 Z2623 113),Z3649⟩,⟨⟨(R u106 Z492 106),Z5960,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u88 Z1646 88),(R (R Z7230 u28 28) u82 82),(R u88 Z1646 88),(R u88 Z1646 88)⟩,Z2912,Z3866⟩,⟨⟨(R u79 Z746 79),Z6316,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1932,Z7443,Z1932,Z1932⟩,Z3184,(R Z4600 u107 107)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5171,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u88 Z1218 88),(R Z6763 u82 82),(R u88 Z1218 88),(R u88 Z1218 88)⟩,(R Z2477 u44 44),Z3456⟩,⟨⟨(R u15 Z320 15),(R (R Z5370 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1480,(R Z7050 u82 82),Z1480,Z1480⟩,(R u100 Z2685 100),Z3719⟩,⟨⟨(R u15 Z620 15),Z6068,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1735 u36 36),(R (R (R Z7258 u40 40) u82 82) u104 104),(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2965,(R (R (R Z4060 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z764 15),(R Z6489 u28 28),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2015,(R (R Z7598 u40 40) u104 104),Z2015,Z2015⟩,(R u63 Z3233 63),Z4759⟩⟩,⟨⟨⟨Z158,(R (R (R (R Z5202 u22 22) u84 84) u86 86) u107 107),Z158,Z158⟩,⟨(R Z1282 u90 90),(R Z6820 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u113 Z2529 113),Z3515⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z5411 u22 22) u86 86),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1507,(R (R (R Z7111 u28 28) u40 40) u104 104),Z1507,Z1507⟩,(R Z2775 u22 22),Z3763⟩,⟨⟨Z676,Z6168,Z676,Z676⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z7320 u28 28),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R u63 Z3024 63),(R (R (R Z4258 u22 22) u86 86) u90 90)⟩,⟨⟨Z879,(R (R Z6575 u40 40) u104 104),Z879,Z879⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R (R Z7667 u28 28) u40 40) u104 104),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,(R u127 Z3260 127),(R (R Z4820 u90 90) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4912 u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z889 u22 22),(R (R Z6603 u40 40) u104 104),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z7682 u28 28) u110 110),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,(R u63 Z3266 63)⟩,⟨⟨(R Z167 u36 36),(R (R (R Z5207 u22 22) u84 84) u86 86),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1293,Z6836,Z1293,Z1293⟩,(R u113 Z2534 113),Z3540⟩,⟨⟨(R u88 Z391 88),(R (R Z5416 u22 22) u86 86),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1519,Z7125,Z1519,Z1519⟩,Z2806,Z3793⟩,⟨⟨Z690,(R Z6192 u82 82),Z690,Z690⟩,⟨(R u100 Z1854 100),(R (R (R Z7336 u28 28) u40 40) u104 104),(R u100 Z1854 100),(R u100 Z1854 100)⟩,(R u127 Z3057 127),(R (R Z4268 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5024 u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z986,(R Z6668 u118 118),Z986,Z986⟩,⟨(R Z2344 u110 110),(R (R Z7741 u40 40) u104 104),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3320⟩,⟨⟨(R u65 Z239 65),(R (R (R Z5308 u84 84) u112 112) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1371,(R Z6901 u82 82),Z1371,Z1371⟩,(R u113 Z2569 113),Z3619⟩,⟨⟨(R u65 Z450 65),(R Z5802 u107 107),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z7191 u82 82),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u127 Z2852 127),Z3832⟩,⟨⟨(R Z722 u110 110),Z6260,(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z1905,(R (R (R Z7381 u40 40) u104 104) u118 118),Z1905,Z1905⟩,(R u127 Z3152 127),(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5106 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1153 u24 24),(R Z6744 u110 110),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2373 u42 42),(R Z7815 u118 118),(R Z2373 u42 42),(R Z2373 u42 42)⟩,Z3397⟩,⟨⟨(R Z294 u86 86),(R (R (R Z5337 u22 22) u86 86) u90 90),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R Z7016 u40 40) u104 104),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u124 124)⟩,(R u113 Z2635 113),Z3680⟩,⟨⟨(R u15 Z519 15),(R Z5984 u28 28),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7237 u28 28) u82 82),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2930 49),Z3880⟩,⟨⟨(R u79 Z751 79),Z6416,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1943,(R (R (R Z7472 u40 40) u104 104) u118 118),Z1943,Z1943⟩,Z3197,(R Z4684 u107 107)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5186,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z6775 u110 110),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,(R u49 Z2511 49),Z3465⟩,⟨⟨(R u79 Z340 79),(R (R Z5385 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1493,Z7065,Z1493,Z1493⟩,(R u49 Z2707 49),Z3739⟩,⟨⟨(R u79 Z645 79),Z6112,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,(R Z2986 u42 42),(R (R Z4128 u22 22) u86 86)⟩,⟨⟨(R u79 Z786 79),Z6512,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,(R Z7633 u28 28),Z2083,Z2083⟩,(R u127 Z3248 127),(R (R Z4784 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R (R Z4938 u22 22) u76 76) u86 86) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z940,Z6628,Z940,Z940⟩,⟨(R Z2212 u44 44),Z7689,(R Z2212 u44 44),(R Z2212 u44 44)⟩,(R u63 Z3270 63)⟩,⟨⟨(R u1 Z200 1),(R (R Z5230 u84 84) u90 90),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1297,(R Z6844 u110 110),Z1297,Z1297⟩,(R u113 Z2538 113),Z3564⟩,⟨⟨Z406,(R (R Z5555 u90 90) u112 112),Z406,Z406⟩,⟨Z1530,(R (R (R Z7154 u40 40) u104 104) u110 110),Z1530,Z1530⟩,(R u63 Z2815 63),Z3800⟩,⟨⟨Z695,(R (R (R Z6205 u40 40) u82 82) u104 104),Z695,Z695⟩,⟨(R u108 (R u100 Z1864 100) 108),Z7345,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,Z3082,(R (R Z4272 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5067 u84 84) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1045 u22 22),(R Z6714 u82 82),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2351,(R (R (R Z7752 u40 40) u104 104) u118 118),Z2351,Z2351⟩,Z3327⟩,⟨⟨Z269,(R (R Z5316 u22 22) u86 86),Z269,Z269⟩,⟨Z1381,(R Z6914 u82 82),Z1381,Z1381⟩,(R u49 Z2595 49),Z3635⟩,⟨⟨Z473,(R Z5813 u112 112),Z473,Z473⟩,⟨Z1606,(R (R Z7215 u28 28) u82 82),Z1606,Z1606⟩,(R (R Z2882 u24 24) u40 40),Z3849⟩,⟨⟨(R u15 Z729 15),(R (R Z6268 u40 40) u104 104),(R u15 Z729 15),(R u15 Z729 15)⟩,⟨Z1920,Z7412,Z1920,Z1920⟩,(R u127 Z3163 127),(R (R Z4312 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z87 u82 82),Z5157,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R u88 Z1159 88),(R Z6751 u82 82),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z7827 u40 40) u104 104) u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3418⟩,⟨⟨(R Z298 u86 86),(R (R Z5352 u22 22) u86 86),(R Z298 u86 86),(R Z298 u86 86)⟩,⟨Z1452,(R (R Z7021 u40 40) u104 104),Z1452,Z1452⟩,Z2652,Z3697⟩,⟨⟨(R u79 Z555 79),(R (R Z6003 u40 40) u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z7245 u82 82),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2947 113),Z3885⟩,⟨⟨(R u79 Z757 79),Z6428,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1972 u104 104) u110 110),(R (R (R Z7571 u28 28) u40 40) u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,Z3216,(R Z4718 u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5193 u22 22) u84 84) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1236,Z6782,Z1236,Z1236⟩,(R u49 Z2517 49),Z3491⟩,⟨⟨(R u79 Z346 79),(R (R Z5389 u22 22) u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1497,(R Z7095 u28 28),Z1497,Z1497⟩,(R u113 Z2743 113),Z3749⟩,⟨⟨(R u79 Z656 79),Z6136,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1783,(R (R Z7287 u82 82) u110 110),Z1783,Z1783⟩,(R Z2991 u42 42),(R (R (R Z4189 u22 22) u84 84) u86 86)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z6541 u40 40) u104 104),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2107 u42 42),(R (R Z7641 u28 28) u118 118),(R Z2107 u42 42),(R Z2107 u42 42)⟩,(R u127 Z3252 127),(R (R Z4790 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4947 u22 22) u76 76) u86 86),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R (R (R Z6639 u40 40) u104 104) u110 110),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2301,Z7711,Z2301,Z2301⟩,(R u63 Z3274 63)⟩,⟨⟨(R u1 Z213 1),(R Z5249 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1307,(R (R (R Z6865 u40 40) u104 104) u110 110),Z1307,Z1307⟩,(R u49 Z2544 49),Z3601⟩,⟨⟨(R u1 Z415 1),(R (R Z5574 u90 90) u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z7173 u82 82),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,(R u127 Z2834 127),Z3814⟩,⟨⟨Z708,(R (R Z6220 u82 82) u110 110),Z708,Z708⟩,⟨Z1885,(R Z7351 u118 118),Z1885,Z1885⟩,(R (R Z3097 u28 28) u44 44),(R (R Z4280 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5074 u22 22) u86 86) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1070 u86 86),(R (R Z6724 u40 40) u104 104),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2358,(R (R (R Z7778 u40 40) u104 104) u110 110),Z2358,Z2358⟩,Z3357⟩,⟨⟨(R Z273 u22 22),(R (R Z5326 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1388,(R Z6959 u28 28),Z1388,Z1388⟩,(R u49 Z2610 49),Z3642⟩,⟨⟨(R Z483 u42 42),Z5890,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1630 u24 24),(R Z7226 u82 82),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R u88 Z2892 88),Z3861⟩,⟨⟨(R u79 Z743 79),Z6292,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1929,(R Z7433 u28 28),Z1929,Z1929⟩,Z3175,(R Z4538 u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5162,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,(R (R (R Z6757 u40 40) u82 82) u104 104),Z1181,Z1181⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z7831 u40 40) u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3434⟩,⟨⟨(R u15 Z309 15),(R (R Z5364 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1471,(R Z7042 u82 82),Z1471,Z1471⟩,(R Z2670 u36 36),Z3704⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z6036 u82 82),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1712,(R (R Z7253 u82 82) u110 110),Z1712,Z1712⟩,(R u113 Z2956 113),(R (R (R Z4057 u22 22) u76 76) u86 86)⟩,⟨⟨(R u15 Z761 15),(R (R (R Z6467 u28 28) u40 40) u104 104),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z7585,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,(R (R Z3227 u110 110) u118 118),(R Z4740 u76 76)⟩⟩,⟨⟨⟨Z149,(R (R (R Z5197 u22 22) u84 84) u86 86),Z149,Z149⟩,⟨Z1260,(R (R Z6811 u40 40) u104 104),Z1260,Z1260⟩,(R u113 Z2526 113),Z3498⟩,⟨⟨Z364,(R (R (R Z5408 u22 22) u86 86) u112 112),Z364,Z364⟩,⟨Z1503,Z7104,Z1503,Z1503⟩,Z2755,Z3760⟩,⟨⟨(R u79 Z660 79),Z6148,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1789 u36 36),Z7296,(R Z1789 u36 36),(R Z1789 u36 36)⟩,Z3018,(R Z4218 u84 84)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z6564 u118 118),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2135 u107 107),(R Z7651 u28 28),(R Z2135 u107 107),(R Z2135 u107 107)⟩,(R u127 Z3256 127),(R (R (R Z4795 u22 22) u86 86) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z969,(R (R (R Z6647 u40 40) u104 104) u118 118),Z969,Z969⟩,⟨Z2339,(R (R Z7717 u40 40) u104 104),Z2339,Z2339⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u65 Z227 65),(R Z5284 u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1364 u28 28),(R Z6878 u110 110),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u49 Z2548 49),Z3615⟩,⟨⟨(R u65 Z440 65),(R (R Z5581 u90 90) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u127 Z2846 127),Z3826⟩,⟨⟨Z718,Z6244,Z718,Z718⟩,⟨Z1894,(R (R Z7370 u40 40) u104 104),Z1894,Z1894⟩,(R u63 Z3128 63),(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5084 u22 22) u86 86) u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1075,Z6735,Z1075,Z1075⟩,⟨Z2368,(R (R (R Z7799 u40 40) u104 104) u110 110),Z2368,Z2368⟩,Z3378⟩,⟨⟨Z284,(R (R (R Z5332 u22 22) u86 86) u90 90),Z284,Z284⟩,⟨Z1393,(R Z6981 u28 28),Z1393,Z1393⟩,(R u113 Z2624 113),Z3651⟩,⟨⟨(R u106 Z503 106),Z5968,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u88 Z1647 88),(R (R (R (R Z7231 u28 28) u40 40) u82 82) u104 104),(R u88 Z1647 88),(R u88 Z1647 88)⟩,(R u49 Z2914 49),Z3868⟩,⟨⟨(R u79 Z747 79),(R (R Z6323 u40 40) u104 104),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1933,(R (R Z7446 u40 40) u104 104),Z1933,Z1933⟩,Z3189,Z4610⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5178 u107 107),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u88 Z1228 88),Z6764,(R u88 Z1228 88),(R u88 Z1228 88)⟩,(R Z2478 u40 40),Z3458⟩,⟨⟨(R u79 Z328 79),(R (R (R Z5371 u22 22) u86 86) u124 124),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1481,(R Z7052 u82 82),Z1481,Z1481⟩,(R (R Z2695 u84 84) u124 124),Z3722⟩,⟨⟨(R u15 Z621 15),(R (R Z6075 u40 40) u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z7265 u40 40) u82 82) u104 104),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,Z2966,(R (R Z4068 u76 76) u90 90)⟩,⟨⟨(R u15 Z765 15),Z6496,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z2024 u104 104),(R (R (R Z7614 u40 40) u104 104) u110 110),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3234 63),(R (R (R Z4768 u22 22) u84 84) u86 86)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5203 u22 22) u84 84) u86 86),Z162,Z162⟩,⟨(R Z1283 u90 90),(R (R (R Z6822 u28 28) u40 40) u104 104),(R Z1283 u90 90),(R Z1283 u90 90)⟩,(R u113 Z2530 113),Z3517⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R (R Z5412 u22 22) u86 86) u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1510,(R (R Z7114 u28 28) u110 110),Z1510,Z1510⟩,(R Z2776 u22 22),Z3764⟩,⟨⟨Z682,(R Z6172 u82 82),Z682,Z682⟩,⟨(R u100 Z1847 100),Z7321,(R u100 Z1847 100),(R u100 Z1847 100)⟩,(R u63 Z3025 63),(R (R (R Z4259 u22 22) u86 86) u90 90)⟩,⟨⟨(R Z885 u22 22),Z6580,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R u106 Z2170 106),(R (R (R (R Z7669 u28 28) u40 40) u104 104) u110 110),(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3261 127),(R (R Z4822 u90 90) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20105 ok20105)
