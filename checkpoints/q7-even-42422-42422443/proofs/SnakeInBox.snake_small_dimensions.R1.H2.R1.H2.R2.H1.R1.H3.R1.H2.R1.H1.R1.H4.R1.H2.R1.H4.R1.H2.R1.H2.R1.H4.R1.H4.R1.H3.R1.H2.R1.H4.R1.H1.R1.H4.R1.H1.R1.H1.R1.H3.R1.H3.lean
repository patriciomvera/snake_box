import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s22394 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1135017070347386952) (lf 57349) (lf 57349)) (node (lf 30240126951443) (lf 990868890211549196) (lf 30240126951443) (lf 30240126951443)) (node (lf 103367511432038939215052822) (lf 7453223273088327909388) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 909407) (lf 7453331383668640809016) (lf 909407) (lf 909407))) (node (node (lf 13624270987) (lf 1117010363385823248) (lf 13624270987) (lf 13624270987)) (node (lf 33539064487979) (lf 1062940778773078054) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 9002956940865608237068) (lf 1827031) (lf 1827031)) (node (lf 3375413) (lf 909834883848290372) (lf 3375413) (lf 3375413))) (node (node (lf 14429905047) (lf 109955995041836) (lf 14429905047) (lf 14429905047)) (node (lf 118210990497927) (lf 1062972120760156228) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282160193960349040712) (lf 1098959680724205588) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3187075)) (node (node (lf 1826971) (lf 8265123247394833252438) (lf 1826971) (lf 1826971)) (node (lf 7315431437) (lf 882786895388639240) (lf 7315431437) (lf 7315431437)) (node (lf 7986667575) (lf 846767995316830246) (lf 7986667575) (lf 7986667575)) (lf 1134996726765027356))) (node (node (node (lf 1335435) (lf 119857707090010) (lf 1335435) (lf 1335435)) (node (lf 33538661834773) (lf 1004410478975811604) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526963769369) (lf 765688908372852748) (lf 66526963769369) (lf 66526963769369)) (node (lf 8658034801) (lf 891813888269008952) (lf 8658034801) (lf 8658034801))) (node (node (lf 3154255887) (lf 1008889885857513496) (lf 3154255887) (lf 3154255887)) (node (lf 1548349) (lf 1004413779524010034) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 738671709728833556) (lf 942187) (lf 942187)) (node (lf 3195205) (lf 945866979402203210) (lf 3195205) (lf 3195205))) (node (node (lf 101165808427156) (lf 1117010363385823276) (lf 101165808427156) (lf 101165808427156)) (node (lf 57729259986953) (lf 111057654505546) (lf 57729259986953) (lf 57729259986953)) (node (lf 1941613) (lf 6936777502612443775012) (lf 1941613) (lf 1941613)) (lf 10939105296)) (node (node (lf 303139) (lf 76972189384712) (lf 303139) (lf 303139)) (node (lf 647241) (lf 828760191729549320) (lf 647241) (lf 647241)) (node (lf 113643749955258445950943288) (lf 8117414162626811232298) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 100066497314862))) (node (node (node (lf 10000375941) (lf 963853888912556048) (lf 10000375941) (lf 10000375941)) (node (lf 93091568025198314593337364) (lf 1004393987374891044) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9224371956933029675162) (lf 7748461250260765179916) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3211529) (lf 7748515319844572790844) (lf 3211529) (lf 3211529))) (node (node (lf 12013707411) (lf 927825093638864920) (lf 12013707411) (lf 12013707411)) (node (lf 516155) (lf 1004423675531460664) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 7748434233061047418900) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3211609)) (node (node (lf 51129237020685) (lf 8265105215404137693238) (lf 51129237020685) (lf 51129237020685)) (node (lf 1646788) (lf 120952655151192) (lf 1646788) (lf 1646788)) (node (lf 131407344877774) (lf 8707691955289546227748) (lf 131407344877774) (lf 131407344877774)) (lf 89620398587928)) (node (node (lf 10847144907794593103878) (lf 122609640030216) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 7584096273) (lf 990895278289027080) (lf 7584096273) (lf 7584096273)) (node (lf 16980598971) (lf 828760193877082162) (lf 16980598971) (lf 16980598971)) (lf 119857706909748))) (node (node (node (lf 13356032135) (lf 7516569616) (lf 13356032135) (lf 13356032135)) (node (lf 1515577) (lf 90166933577764) (lf 1515577) (lf 1515577)) (node (lf 139103322218715) (lf 7453367388276404027404) (lf 139103322218715) (lf 139103322218715)) (node (lf 3522847) (lf 1062952873400926268) (lf 3522847) (lf 3522847))) (node (node (lf 10268876933) (lf 7896107269240841109532) (lf 10268876933) (lf 10268876933)) (node (lf 1663171) (lf 122608163815484) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 7453331363877431509012) (lf 16443547813) (lf 16443547813)) (lf 3211625)) (node (node (lf 8117288054694580748428) (lf 8265105225299742343240) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 893003) (lf 134148204068959) (lf 893003) (lf 893003)) (node (lf 16846315731) (lf 7748524313849688014884) (lf 16846315731) (lf 16846315731)) (lf 1134996726496591896)) (node (node (lf 128655344099490) (lf 1004396184787566604) (lf 128655344099490) (lf 128655344099490)) (node (lf 14161584277) (lf 6272559594774731063308) (lf 14161584277) (lf 14161584277)) (node (lf 141304224653533) (lf 8707746006181656166450) (lf 141304224653533) (lf 141304224653533)) (lf 900827140340645946)))) (node (node (node (node (lf 155655) (lf 1008919579315667022) (lf 155655) (lf 155655)) (node (lf 102816619585683) (lf 1062926485121916940) (lf 102816619585683) (lf 102816619585683)) (node (lf 999917328870719638) (lf 738667311682322444) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2105583) (lf 8707709980683172020280) (lf 2105583) (lf 2105583))) (node (node (lf 7453250302387237781643) (lf 1117015860944044048) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558541550665754) (lf 1004410480452206634) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010313305) (lf 1098955282677694476) (lf 70925010313305) (lf 70925010313305)) (node (lf 3424567) (lf 9002956971651933814852) (lf 3424567) (lf 3424567))) (node (node (lf 31337759285257) (lf 7516618796) (lf 31337759285257) (lf 31337759285257)) (node (lf 7896134315035445444742) (lf 945864779774967878) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 7315742795) (lf 6936723459416915230756) (lf 7315742795) (lf 7315742795)) (lf 3441021)) (node (node (lf 999887088542466190) (lf 9298167937122211463254) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7449731143) (lf 828752495148040200) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 9002893904764476096550) (lf 16712130743) (lf 16712130743)) (lf 13086654508))) (node (node (node (lf 7158066364012550996100) (lf 123156241973344) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 64324987412501) (lf 945837291984273428) (lf 64324987412501) (lf 64324987412501)) (node (lf 12691900403601495359512) (lf 9002776796880513089548) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2105597) (lf 945857082723811384) (lf 2105597) (lf 2105597))) (node (node (lf 13892706443) (lf 1008889885857579032) (lf 13892706443) (lf 13892706443)) (node (lf 33539064438813) (lf 1004423675128807474) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990885) (lf 6936723450620822208532) (lf 1990885) (lf 1990885)) (node (lf 3162439) (lf 111057654448202) (lf 3162439) (lf 3162439))) (node (node (lf 3959644179) (lf 1117015860944044076) (lf 3959644179) (lf 3959644179)) (node (lf 57730333745221) (lf 1098989367538212938) (lf 57730333745221) (lf 57730333745221)) (node (lf 8389500973) (lf 7748434241857140441124) (lf 8389500973) (lf 8389500973)) (lf 100066497314832)) (node (node (lf 1351843) (lf 122606552645640) (lf 1351843) (lf 1351843)) (node (lf 7584096335) (lf 1062947375842476040) (lf 7584096335) (lf 7584096335)) (node (lf 1153058410315284664) (lf 8707746001783609655338) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 117660831105070))) (node (node (node (lf 13221666949) (lf 963856087935844368) (lf 13221666949) (lf 13221666949)) (node (lf 93696104730989123407855638) (lf 1004406082002976804) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510321755) (lf 8707691942095406694412) (lf 6510321755) (lf 6510321755)) (node (lf 3277077) (lf 8707746011679214305340) (lf 3277077) (lf 3277077))) (node (node (lf 14161436819) (lf 9150548914451132366872) (lf 14161436819) (lf 14161436819)) (node (lf 17248526521) (lf 882808887433527356) (lf 17248526521) (lf 17248526521)) (node (lf 7047258181) (lf 9002812830075578630164) (lf 7047258181) (lf 7047258181)) (lf 3342681)) (node (node (lf 85837127663781805736280084) (lf 9298276005921082507318) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 50033081278475) (lf 129749620613208) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242088) (lf 8117414159328276348964) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 878301993096364056)) (node (node (lf 1035927981061849222) (lf 122610311200776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12470404365078690807826) (lf 891820483057057800) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2072701) (lf 9002839868166017318962) (lf 2072701) (lf 2072701)) (lf 10939662388))) (node (node (node (lf 9740205143286557491204) (lf 136347495333904) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 66524279119897) (lf 1098968476817285156) (lf 66524279119897) (lf 66524279119897)) (node (lf 16980386013) (lf 8707745985290935238668) (lf 16980386013) (lf 16980386013)) (node (lf 3309861) (lf 1062952873401057340) (lf 3309861) (lf 3309861))) (node (node (lf 3691192343) (lf 9298059818845317169180) (lf 3691192343) (lf 3691192343)) (node (lf 13490495621) (lf 909834883244310596) (lf 13490495621) (lf 13490495621)) (node (lf 7449944167) (lf 846758100785922068) (lf 7449944167) (lf 7449944167)) (lf 3285391)) (node (node (lf 8117414157133615890572) (lf 9150566955237920948296) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 5033730061) (lf 738667307118723080) (lf 5033730061) (lf 5033730061)) (node (lf 68727597867061) (lf 8117477209723059650596) (lf 68727597867061) (lf 68727597867061)) (lf 89620667072540)) (node (node (lf 24741897609229) (lf 846753702135431180) (lf 24741897609229) (lf 24741897609229)) (node (lf 16443482261) (lf 7231790286609372577804) (lf 16443482261) (lf 16443482261)) (node (lf 139104664395965) (lf 9002902918560800620594) (lf 139104664395965) (lf 139104664395965)) (lf 102265521045562)))) (node (node (node (node (lf 1138821) (lf 1008923977362178134) (lf 1138821) (lf 1138821)) (node (lf 1089971177395601554) (lf 1004392886789505044) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 53332287348809) (lf 8707610877302113878028) (lf 53332287348809) (lf 53332287348809)) (node (lf 2056415) (lf 7748515317645549535288) (lf 2056415) (lf 2056415))) (node (node (lf 3020038157) (lf 7379400274593406222360) (lf 3020038157) (lf 3020038157)) (node (lf 138001394393267) (lf 1004423674591936554) (lf 138001394393267) (lf 138001394393267)) (node (lf 1153045214564941984) (lf 6272631656766815633428) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3359035) (lf 1098986069003272260) (lf 3359035) (lf 3359035))) (node (node (lf 84628054252200188107210772) (lf 963880277192015916) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 4899528773) (lf 1004423676470984774) (lf 4899528773) (lf 4899528773)) (node (lf 16846266603) (lf 7231889378995314442276) (lf 16846266603) (lf 16846266603)) (lf 3383707)) (node (node (lf 2214797329) (lf 9298167939321234718810) (lf 2214797329) (lf 2214797329)) (node (lf 113813078204559) (lf 90165859352584) (lf 113813078204559) (lf 113813078204559)) (node (lf 9150697582724241866934) (lf 8707664936990316838954) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 119857706909740))) (node (node (node (lf 2483101701) (lf 136350381572208) (lf 2483101701) (lf 2483101701)) (node (lf 31339638464533) (lf 990873288258060308) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133398212635) (lf 7305712370893166362636) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162371) (lf 1098979471933505592) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 7896107267041817853976) (lf 1204243) (lf 1204243)) (node (lf 68723570810925) (lf 1099000916571226162) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 6936741465019331723284) (lf 1990887) (lf 1990887)) (node (lf 3162443) (lf 9003074068540780544074) (lf 3162443) (lf 3162443))) (node (node (lf 12550643867) (lf 123152819290158) (lf 12550643867) (lf 12550643867)) (node (lf 5973286921) (lf 990907373118521426) (lf 5973286921) (lf 5973286921)) (node (lf 16913375466) (lf 8707664933691781955620) (lf 16913375466) (lf 16913375466)) (lf 117660831105040)) (node (node (lf 1351717) (lf 122608163454984) (lf 1351717) (lf 1351717)) (node (lf 925769) (lf 909828284765110280) (lf 925769) (lf 925769)) (node (lf 2056315) (lf 1062942977796276266) (lf 2056315) (lf 2056315)) (lf 10939662382))) (node (node (node (lf 2617319431) (lf 3490021392) (lf 2617319431) (lf 2617319431)) (node (lf 100617327796375) (lf 909817291058266148) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241869853) (lf 7453331359479384997900) (lf 6241869853) (lf 6241869853)) (node (lf 3375389) (lf 7748542341442337062972) (lf 3375389) (lf 3375389))) (node (node (lf 10182836931263069331474) (lf 9150593950447406153752) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 2105529) (lf 1004413780195098684) (lf 2105529) (lf 2105529)) (node (lf 7315693605) (lf 7453313349478921994260) (lf 7315693605) (lf 7315693605)) (lf 3318163)) (node (node (lf 103914386186381) (lf 9298122885732774887482) (lf 103914386186381) (lf 103914386186381)) (node (lf 129207314768011) (lf 120953259155548) (lf 129207314768011) (lf 129207314768011)) (node (lf 7986896979) (lf 7305793448880598712356) (lf 7986896979) (lf 7986896979)) (lf 927848735823216664)) (node (node (lf 1515685) (lf 134148203995144) (lf 1515685) (lf 1515685)) (node (lf 16309215443) (lf 1098986069003108360) (lf 16309215443) (lf 16309215443)) (node (lf 114852675792889672658419772) (lf 8117414167024857743410) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 900827140072210486))) (node (node (node (lf 2885787659) (lf 1116992771199516688) (lf 2885787659) (lf 2885787659)) (node (lf 16711622839) (lf 1004403883113906214) (lf 16711622839) (lf 16711622839)) (node (lf 1135030266232520860) (lf 9002902897670079692812) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3162411) (lf 7748524331441874059332) (lf 3162411) (lf 3162411))) (node (node (lf 10268893331) (lf 963856089681149980) (lf 10268893331) (lf 10268893331)) (node (lf 56630687883271) (lf 1004418178778546244) (lf 56630687883271) (lf 56630687883271)) (node (lf 6912794663) (lf 7748515297854340235284) (lf 6912794663) (lf 6912794663)) (lf 3195253)) (node (node (lf 778263) (lf 8265105228598277226574) (lf 778263) (lf 778263)) (node (lf 761925) (lf 846753699786227720) (lf 761925) (lf 761925)) (node (lf 13724936103172250566708) (lf 9003001990056021557284) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 900827138327379996)) (node (node (lf 59926403964941) (lf 891789698409218060) (lf 59926403964941) (lf 59926403964941)) (node (lf 134155184259220) (lf 8707529812508821061644) (lf 134155184259220) (lf 134155184259220)) (node (lf 9445872513900345000124) (lf 990889780731117618) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 1135014320964337722)))) (node (node (node (node (lf 1138823) (lf 1117010368419266646) (lf 1138823) (lf 1138823)) (node (lf 31339638579237) (lf 1004403881905946644) (lf 31339638579237) (lf 31339638579237)) (node (lf 48934106505241) (lf 7231889365801174908940) (lf 48934106505241) (lf 48934106505241)) (node (lf 1153058960071049438) (lf 8707746009480191049784) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 9463480452) (lf 83566373732376) (lf 9463480452) (lf 9463480452)) (node (lf 1126003273486450858) (lf 846774592856358962) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 876647) (lf 7231862348601457147924) (lf 876647) (lf 876647)) (node (lf 3522875) (lf 8707773038774536716358) (lf 3522875) (lf 3522875))) (node (node (lf 87971199107220) (lf 1117002666804314156) (lf 87971199107220) (lf 87971199107220)) (node (lf 5973286983) (lf 111057050468426) (lf 5973286983) (lf 5973286983)) (node (lf 16040943787) (lf 765702103586127908) (lf 16040943787) (lf 16040943787)) (lf 3506559)) (node (node (lf 15100813469) (lf 9298276029010826690656) (lf 15100813469) (lf 15100813469)) (node (lf 999912930287337614) (lf 828755793682972680) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 66528306077753) (lf 8707691958588081111082) (lf 66528306077753) (lf 66528306077753)) (lf 136350381572140))) (node (node (node (lf 4630618117) (lf 83565836697616) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299813) (lf 1062930883168428052) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139083) (lf 6936804511016068513804) (lf 138003542139083) (lf 138003542139083)) (node (lf 3293443) (lf 1098979471933636664) (lf 3293443) (lf 3293443))) (node (node (lf 5570256915) (lf 9150485864056349065240) (lf 5570256915) (lf 5570256915)) (node (lf 16980091067) (lf 1004413779926663224) (lf 16980091067) (lf 16980091067)) (node (lf 1925315) (lf 6789203541226405904404) (lf 1925315) (lf 1925315)) (node (lf 3342675) (lf 1099008059235991640) (lf 3342675) (lf 3342675))) (node (node (lf 14698373275) (lf 1008926169741606964) (lf 14698373275) (lf 14698373275)) (node (lf 13490503876) (lf 1062964968028889170) (lf 13490503876) (lf 13490503876)) (node (lf 7584210991) (lf 7305739405685070168100) (lf 7584210991) (lf 7584210991)) (lf 138549404860432)) (node (node (lf 10773348927598900822020) (lf 122608834625544) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 925713) (lf 882808885621522440) (lf 925713) (lf 925713)) (node (lf 8255135803) (lf 7231952437086679138354) (lf 8255135803) (lf 8255135803)) (lf 100066497314868))) (node (node (node (lf 11208351879) (lf 123151745122320) (lf 11208351879) (lf 11208351879)) (node (lf 1107986675685277862) (lf 90166329540644) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 68725987057693) (lf 846753702739410956) (lf 68725987057693) (lf 68725987057693)) (node (lf 3522845) (lf 9002920938456868274236) (lf 3522845) (lf 3522845))) (node (node (lf 86321931657363) (lf 85769423519772) (lf 86321931657363) (lf 86321931657363)) (node (lf 614467) (lf 122608163684412) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 828743702276407316) (lf 16443613413) (lf 16443613413)) (lf 3260771)) (node (node (lf 121506572181645) (lf 8043708267617806041160) (lf 121506572181645) (lf 121506572181645)) (node (lf 1053962173196812426) (lf 1098999263142862940) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16443662547) (lf 882795693897973796) (lf 16443662547) (lf 16443662547)) (lf 1008913529116033048)) (node (node (lf 90068884478223274941366282) (lf 738667311078342668) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14832787653) (lf 6980042760) (lf 14832787653) (lf 14832787653)) (node (lf 139105067245757) (lf 7305793456577180106802) (lf 139105067245757) (lf 139105067245757)) (lf 107214598438966))) (node (node (node (lf 10403029131) (lf 1008919572671741968) (lf 10403029131) (lf 10403029131)) (node (lf 2039993) (lf 1004413778718703654) (lf 2039993) (lf 2039993)) (node (lf 778327) (lf 909804097522712588) (lf 778327) (lf 778327)) (node (lf 3440943) (lf 9002902928456405270596) (lf 3440943) (lf 3440943))) (node (node (lf 12282159251) (lf 9150593952646429409308) (lf 12282159251) (lf 12282159251)) (node (lf 118211393167559) (lf 1004423676336767044) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781927) (lf 7748542319452104507412) (lf 16577781927) (lf 16577781927)) (lf 3252619)) (node (node (lf 1319055) (lf 9150566958536455831630) (lf 1319055) (lf 1319055)) (node (lf 761869) (lf 765693303332175880) (lf 761869) (lf 761869)) (node (lf 1135043461982863588) (lf 7231925408891845099558) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 1008913529384468508)) (node (node (lf 59927477723149) (lf 945832893937762316) (lf 59927477723149) (lf 59927477723149)) (node (lf 48934106587207) (lf 6789140486433576091660) (lf 48934106587207) (lf 48934106587207)) (node (lf 1056863) (lf 1062947375842918450) (lf 1056863) (lf 1056863)) (lf 1008916278633300040))))) (node (node (node (node (node (lf 90117) (lf 963883583041880142) (lf 90117) (lf 90117)) (node (lf 63225610018867) (lf 1004423672578670604) (lf 63225610018867) (lf 63225610018867)) (node (lf 135804116164807) (lf 7748371178268217606156) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138689183988937637950) (lf 7748479288848530505784) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 11476885643) (lf 1135024762163740688) (lf 11476885643) (lf 11476885643)) (node (lf 67624059232299) (lf 1062972118746890278) (lf 67624059232299) (lf 67624059232299)) (node (lf 1827023) (lf 990868890010189836) (lf 1827023) (lf 1827023)) (node (lf 3391797) (lf 8707773037675025088580) (lf 3391797) (lf 3391797))) (node (node (lf 7896026202252887867526) (lf 113254932578348) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 127008023109831) (lf 1098986069003329604) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 9003001981259928535060) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3219847)) (node (node (lf 1237135) (lf 9150566962934502342742) (lf 1237135) (lf 1237135)) (node (lf 7315628045) (lf 1098959680723648520) (lf 7315628045) (lf 7315628045)) (node (lf 16712130803) (lf 8707709970787567370278) (lf 16712130803) (lf 16712130803)) (lf 1135014318951071772))) (node (node (node (lf 1597579) (lf 1117012567442522202) (lf 1597579) (lf 1597579)) (node (lf 64325524299827) (lf 1004411578487455764) (lf 64325524299827) (lf 64325524299827)) (node (lf 66526426767385) (lf 8117333081340843999244) (lf 66526426767385) (lf 66526426767385)) (node (lf 8658034785) (lf 7748542339243313807416) (lf 8658034785) (lf 8658034785))) (node (node (lf 5301723147) (lf 1116976278525018136) (lf 5301723147) (lf 5301723147)) (node (lf 33539064504365) (lf 1004418177570586674) (lf 33539064504365) (lf 33539064504365)) (node (lf 106994141370981130044981282) (lf 8707601874500905631764) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260741) (lf 8707809069770579001418) (lf 3260741) (lf 3260741))) (node (node (lf 1269787) (lf 1008926169741606956) (lf 1269787) (lf 1269787)) (node (lf 5973286981) (lf 122609103339594) (lf 5973286981) (lf 5973286981)) (node (lf 8389533805) (lf 7231925407792333471780) (lf 8389533805) (lf 8389533805)) (lf 10939121680)) (node (node (lf 319523) (lf 122604941836296) (lf 319523) (lf 319523)) (node (lf 794703) (lf 882803388063301640) (lf 794703) (lf 794703)) (node (lf 113643749955258445950812216) (lf 8707709972986590625834) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 102265520603182))) (node (node (node (lf 11074117765) (lf 1008889885857349648) (lf 11074117765) (lf 11074117765)) (node (lf 1499191) (lf 1004396186398179364) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029609626) (lf 828739303156154380) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3293449) (lf 882808886963765308) (lf 3293449) (lf 3293449))) (node (node (lf 14161191059) (lf 9150512885654113337368) (lf 14161191059) (lf 14161191059)) (node (lf 516151) (lf 1062950674377728056) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 801722103438393364) (lf 1876069) (lf 1876069)) (lf 3227993)) (node (node (lf 51131384569877) (lf 963870383332311094) (lf 51131384569877) (lf 51131384569877)) (node (lf 1663051) (lf 122610311200856) (lf 1663051) (lf 1663051)) (node (lf 62129856946281) (lf 9002839860469435924516) (lf 62129856946281) (lf 62129856946281)) (lf 107212584632344)) (node (node (lf 10847144912192639614982) (lf 6376062984) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 103361072824328) (lf 1728595) (lf 1728595)) (node (lf 16846315739) (lf 8117396152626348228658) (lf 16846315739) (lf 16846315739)) (lf 119859854393396))) (node (node (node (lf 891803995751956615) (lf 100059182432272) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 31339772813337) (lf 122606553202724) (lf 31339772813337) (lf 31339772813337)) (node (lf 16980353243) (lf 7748515293456293724172) (lf 16980353243) (lf 16980353243)) (node (lf 3178789) (lf 1098981670956761148) (lf 3178789) (lf 3178789))) (node (node (lf 10537312389) (lf 8043681221830785957916) (lf 10537312389) (lf 10537312389)) (node (lf 1728707) (lf 1099000917242314812) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 7748479269057321205780) (lf 15369543845) (lf 15369543845)) (lf 3260777)) (node (node (lf 8117414157133615939732) (lf 963880278936961096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 614413) (lf 134155384815720) (lf 614413) (lf 614413)) (node (lf 16846315699) (lf 891802893152731172) (lf 16846315699) (lf 16846315699)) (lf 1135014318682636312)) (node (node (lf 128654337392778) (lf 801717705861644300) (lf 128654337392778) (lf 128654337392778)) (node (lf 16443400341) (lf 6567707499954620760076) (lf 16443400341) (lf 16443400341)) (node (lf 141304224653501) (lf 9002893911361545863218) (lf 141304224653501) (lf 141304224653501)) (lf 963877535123947578)))) (node (node (node (node (lf 155659) (lf 1117005970372755534) (lf 155659) (lf 155659)) (node (lf 133603213631667) (lf 1062972117002059788) (lf 133603213631667) (lf 133603213631667)) (node (lf 1108007568553951382) (lf 8707601870102859120652) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2105567) (lf 9002857885863061717048) (lf 2105567) (lf 2105567))) (node (node (lf 1155085) (lf 1135030259721961488) (lf 1155085) (lf 1155085)) (node (lf 94905178124558541550600218) (lf 1004411579963850794) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555800609) (lf 1062926485121990668) (lf 53332555800609) (lf 53332555800609)) (node (lf 3506487) (lf 990899676335767620) (lf 3506487) (lf 3506487))) (node (node (lf 48929945329673) (lf 900819985864507436) (lf 48929945329673) (lf 48929945329673)) (node (lf 8486466154191170060422) (lf 1004418178912763974) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315742763) (lf 6567806592340562624548) (lf 7315742763) (lf 7315742763)) (lf 3506557)) (node (node (lf 2214830105) (lf 1117010363386036310) (lf 2214830105) (lf 2214830105)) (node (lf 61028197556295) (lf 846766893925957640) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577880279) (lf 1062940778773020710) (lf 16577880279) (lf 16577880279)) (lf 100066497314860))) (node (node (node (lf 1089541) (lf 123158389456992) (lf 1089541) (lf 1089541)) (node (lf 33538930286629) (lf 1004418175557320724) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794139) (lf 6789203536828359393292) (lf 1794139) (lf 1794139)) (node (lf 17249018081) (lf 990893079266000952) (lf 17249018081) (lf 17249018081))) (node (node (lf 13892706439) (lf 7379535382582227583000) (lf 13892706439) (lf 13892706439)) (node (lf 68723570860077) (lf 122607492726834) (lf 68723570860077) (lf 68723570860077)) (node (lf 1876163) (lf 9002758786880050085908) (lf 1876163) (lf 1876163)) (node (lf 3260743) (lf 1062960569982320714) (lf 3260743) (lf 3260743))) (node (node (lf 6107389979) (lf 1135030259721961516) (lf 6107389979) (lf 6107389979)) (node (lf 48933166948361) (lf 1099000918181838922) (lf 48933166948361) (lf 48933166948361)) (node (lf 138554371817700) (lf 801730899531415588) (lf 138554371817700) (lf 138554371817700)) (lf 107214597963792)) (node (node (lf 1368227) (lf 122606686879752) (lf 1368227) (lf 1368227)) (node (lf 6510206993) (lf 1098976173398310920) (lf 6510206993) (lf 6510206993)) (node (lf 136905708437688) (lf 8707755008982864412714) (lf 136905708437688) (lf 136905708437688)) (lf 119857706909742))) (node (node (node (lf 13221798021) (lf 1008892084880637968) (lf 13221798021) (lf 13221798021)) (node (lf 93696104730989123407757334) (lf 882795693293994020) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725987057755) (lf 9002839847275296391180) (lf 68725987057755) (lf 68725987057755)) (node (lf 3293461) (lf 9002893916859104002108) (lf 3293461) (lf 3293461))) (node (node (lf 1220629) (lf 8265123213309972791320) (lf 1220629) (lf 1220629)) (node (lf 1548449) (lf 1004410481660166204) (lf 1548449) (lf 1548449)) (node (lf 7047258149) (lf 6936804515414115024916) (lf 7047258149) (lf 7047258149)) (lf 3391835)) (node (node (lf 85837127663781805736280076) (lf 8265042167208377647162) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 99740291233317385788735498) (lf 129757338239064) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1990771) (lf 846766896878944292) (lf 1990771) (lf 1990771)) (lf 878304192119652376)) (node (node (lf 1368229) (lf 6980100104) (lf 1368229) (lf 1368229)) (node (lf 12470512451469747699730) (lf 107758045659144) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727732084797) (lf 7231970451485188653106) (lf 68727732084797) (lf 68727732084797)) (lf 138549404860468))) (node (node (node (lf 9740205143287027277830) (lf 963870381587218448) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 1405154423445291032) (lf 1099000915631702052) (lf 1405154423445291032) (lf 1405154423445291032)) (node (lf 15101304989) (lf 9002893890470824935436) (lf 15101304989) (lf 15101304989)) (node (lf 3326245) (lf 1098981670956892220) (lf 3326245) (lf 3326245))) (node (node (lf 5838675991) (lf 7896134290838605381660) (lf 5838675991) (lf 5838675991)) (node (lf 1026930679425286276) (lf 1004413780731969604) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7986815079) (lf 8707709960891962720276) (lf 7986815079) (lf 7986815079)) (lf 3457393)) (node (node (lf 778273) (lf 1008916275210747976) (lf 778273) (lf 778273)) (node (lf 7315628107) (lf 765688905285599240) (lf 7315628107) (lf 7315628107)) (node (lf 13724936103172250681444) (lf 8707773020082839044132) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 107212853116956)) (node (node (lf 59926403964965) (lf 1004406080392364044) (lf 59926403964965) (lf 59926403964965)) (node (lf 16443285653) (lf 7305577262904345001996) (lf 16443285653) (lf 16443285653)) (node (lf 139104127525053) (lf 9002920932959310135346) (lf 139104127525053) (lf 139104127525053)) (lf 1116994973108994106)))) (node (node (node (node (lf 1204357) (lf 117658683834454) (lf 1204357) (lf 1204357)) (node (lf 1089973376418857106) (lf 1004393986301149204) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 66526963769431) (lf 6567806579146423091212) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023663) (lf 882806687940509752) (lf 2023663) (lf 2023663))) (node (node (lf 3020136461) (lf 8043483061248158040088) (lf 3020136461) (lf 3020136461)) (node (lf 103916399583387) (lf 1062972119015325738) (lf 103916399583387) (lf 103916399583387)) (node (lf 1153045214564941984) (lf 6567779561946705330196) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3391803) (lf 1062957271447568452) (lf 3391803) (lf 3391803))) (node (node (lf 101715094462613) (lf 981894675969933356) (lf 101715094462613) (lf 101715094462613)) (node (lf 48933166964805) (lf 1062972120894373958) (lf 48933166964805) (lf 48933166964805)) (node (lf 15906726091) (lf 7305676355290286866468) (lf 15906726091) (lf 15906726091)) (lf 3408255)) (node (node (lf 6509830169) (lf 9298276025712291807322) (lf 6509830169) (lf 6509830169)) (node (lf 131405532717199) (lf 90166933094408) (lf 131405532717199) (lf 131405532717199)) (node (lf 2039929) (lf 9002812842170206535722) (lf 2039929) (lf 2039929)) (lf 123156241842220))) (node (node (node (lf 4630585349) (lf 138549404860528) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864357) (lf 1004423673115541524) (lf 64325255864357) (lf 64325255864357)) (node (lf 104575551798932480008470554) (lf 801717706465624076) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3187075) (lf 8707854095871248138296) (lf 3187075) (lf 3187075))) (node (node (lf 3422724115) (lf 8043681219631762702360) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810909) (lf 1004406083345154104) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 765693306419363860) (lf 1892547) (lf 1892547)) (node (lf 3162451) (lf 1062970465587003480) (lf 3162451) (lf 3162451))) (node (node (lf 14698127515) (lf 963880277192015924) (lf 14698127515) (lf 14698127515)) (node (lf 7047028745) (lf 1004423677276291154) (lf 7047028745) (lf 7047028745)) (node (lf 138554371817700) (lf 9002812838871671652388) (lf 138554371817700) (lf 138554371817700)) (lf 123156241842192)) (node (node (lf 10773132750418740527108) (lf 107758515421192) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 598033) (lf 101160975794184) (lf 598033) (lf 598033)) (node (lf 8389615707) (lf 1062942977796407338) (lf 8389615707) (lf 8389615707)) (lf 136350381572142))) (node (node (node (lf 4764803079) (lf 100059182366736) (lf 4764803079) (lf 4764803079)) (node (lf 135801968418983) (lf 1004413778584485924) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725718605853) (lf 7748479264659274694668) (lf 68725718605853) (lf 68725718605853)) (node (lf 3391773) (lf 8117477222917199183932) (lf 3391773) (lf 3391773))) (node (node (lf 10182836929063844724740) (lf 1116976278525575192) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140750106329248) (lf 945859282216828988) (lf 140750106329248) (lf 140750106329248)) (node (lf 7852564549) (lf 7748461254658811691028) (lf 7852564549) (lf 7852564549)) (lf 3514795)) (node (node (lf 88521223348365) (lf 9298167921729048674362) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173398212802) (lf 122610311299164) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7718199347) (lf 7453367401470543560740) (lf 7718199347) (lf 7718199347)) (lf 963859940656201752)) (node (node (lf 12349391012) (lf 134155384815624) (lf 12349391012) (lf 12349391012)) (node (lf 16309248211) (lf 108857557303304) (lf 16309248211) (lf 16309248211)) (node (lf 114852675792889672658288700) (lf 846774593460338738) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 963877534855512118))) (node (node (node (lf 5033271307) (lf 1008916274136809488) (lf 5033271307) (lf 5033271307)) (node (lf 12416639129) (lf 1004406082137194534) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 7748542315054057996300) (lf 1826911) (lf 1826911)) (node (lf 3244331) (lf 891820484265033796) (lf 3244331) (lf 3244331))) (node (node (lf 10268893319) (lf 8265123215508996046876) (lf 10268893319) (lf 10268893319)) (node (lf 98531217821735768226848834) (lf 107758515585092) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040911047) (lf 882786896731209748) (lf 16040911047) (lf 16040911047)) (lf 3277173)) (node (node (lf 86441664369572614215221262) (lf 963883577471844430) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 892997) (lf 882782497342062600) (lf 892997) (lf 892997)) (node (lf 16712114419) (lf 1062939679261524004) (lf 16712114419) (lf 16712114419)) (lf 963877533110681628)) (node (node (lf 33538124849165) (lf 1004411577950584844) (lf 33538124849165) (lf 33538124849165)) (node (lf 134154513055892) (lf 9002677717688710758412) (lf 134154513055892) (lf 134154513055892)) (node (lf 9445872513899808129212) (lf 97863514914866) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 963880277192015907)))) (node (node (node (node (lf 1204359) (lf 1135024766928781398) (lf 1204359) (lf 1204359)) (node (lf 31339638579221) (lf 846758100181942292) (lf 31339638579221) (lf 31339638579221)) (node (lf 66526426882073) (lf 7305676342096147333132) (lf 66526426882073) (lf 66526426882073)) (node (lf 8658067577) (lf 9002893914660080746552) (lf 8658067577) (lf 8658067577))) (node (node (lf 10470137994) (lf 819738698689380376) (lf 10470137994) (lf 10470137994)) (node (lf 1126003273486450842) (lf 1004406082942500914) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 942183) (lf 7305649324896429572116) (lf 942183) (lf 942183)) (node (lf 3350935) (lf 9002920943954426413126) (lf 3350935) (lf 3350935))) (node (node (lf 828750302635278484) (lf 963883575726948396) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 7047028807) (lf 122609103208522) (lf 7047028807) (lf 7047028807)) (node (lf 16846250187) (lf 8707628904894762926116) (lf 16846250187) (lf 16846250187)) (lf 3539327)) (node (node (lf 1319065) (lf 1135043453861691504) (lf 1319065) (lf 1319065)) (node (lf 1071978770998050958) (lf 846770192460890120) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 66528305946681) (lf 9002839863767970807850) (lf 66528305946681) (lf 66528305946681)) (lf 136352529055788))) (node (node (node (lf 2483200005) (lf 83566373568528) (lf 2483200005) (lf 2483200005)) (node (lf 64325524299797) (lf 1062972117538930708) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855819) (lf 7231952416195958210572) (lf 138003407855819) (lf 138003407855819)) (node (lf 3318163) (lf 9003074058645175894072) (lf 3318163) (lf 3318163))) (node (node (lf 5570453523) (lf 9298059816646293913624) (lf 5570453523) (lf 5570453523)) (node (lf 139100906021021) (lf 1004418177973239864) (lf 139100906021021) (lf 139100906021021)) (node (lf 1925283) (lf 6936777493816350752788) (lf 1925283) (lf 1925283)) (node (lf 3424599) (lf 1099008059235991656) (lf 3424599) (lf 3424599))) (node (node (lf 1286173) (lf 123152819290164) (lf 1286173) (lf 1286173)) (node (lf 13490503876) (lf 1062972121699680338) (lf 13490503876) (lf 13490503876)) (node (lf 7449731119) (lf 828752497295687716) (lf 7449731119) (lf 7449731119)) (lf 878287699444989976)) (node (node (lf 88255274414894044026257412) (lf 111057050353672) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7584096329) (lf 909830483788398600) (lf 7584096329) (lf 7584096329)) (node (lf 16980599027) (lf 7305739413381651562546) (lf 16980599027) (lf 16980599027)) (lf 102265520603188))) (node (node (node (lf 13355835527) (lf 7516553232) (lf 13355835527) (lf 13355835527)) (node (lf 1107986675685277846) (lf 122606553071652) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 8389369885) (lf 8707709956493916209164) (lf 8389369885) (lf 8389369885)) (node (lf 3408159) (lf 9002956967253887303740) (lf 3408159) (lf 3408159))) (node (node (lf 10268876947) (lf 1134992876326191132) (lf 10268876947) (lf 10268876947)) (node (lf 680003) (lf 990895278490615868) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 8707691946493453205524) (lf 15906676933) (lf 15906676933)) (lf 3309923)) (node (node (lf 121508719730837) (lf 8265069196502723313736) (lf 121508719730837) (lf 121508719730837)) (node (lf 8634058124478159274122) (lf 1099000919389798492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662515) (lf 8707745998485074772004) (lf 16443662515) (lf 16443662515)) (lf 89620399128600)) (node (node (lf 90068884532266470469812234) (lf 1004392886252634124) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 16443482323) (lf 129749620555784) (lf 16443482323) (lf 16443482323)) (node (lf 141304224719085) (lf 7748515314347014651954) (lf 141304224719085) (lf 141304224719085)) (lf 1116999922186387510))) (node (node (node (lf 11476770955) (lf 113257214492688) (lf 11476770955) (lf 11476770955)) (node (lf 16711622809) (lf 1004418176765280294) (lf 16711622809) (lf 16711622809)) (node (lf 778319) (lf 8707773006888699510796) (lf 778319) (lf 778319)) (node (lf 3457327) (lf 7748542345840383574084) (lf 3457327) (lf 3457327))) (node (node (lf 14429642899) (lf 9298167905236374257692) (lf 14429642899) (lf 14429642899)) (node (lf 127007486189767) (lf 107759119622212) (lf 127007486189767) (lf 127007486189767)) (node (lf 15503777959) (lf 909808495569223700) (lf 15503777959) (lf 15503777959)) (lf 3375481)) (node (node (lf 1826977) (lf 1008919573745631310) (lf 1826977) (lf 1826977)) (node (lf 892941) (lf 801722100888010760) (lf 892941) (lf 892941)) (node (lf 2023543) (lf 9002812839971183280166) (lf 2023543) (lf 2023543)) (lf 89620667564060)) (node (node (lf 11142328850567594852366) (lf 1004418175020449804) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 65426915254355) (lf 6936714439023520940044) (lf 65426915254355) (lf 65426915254355)) (node (lf 1007735) (lf 1098976173398753330) (lf 1007735) (lf 1007735)) (lf 1008916280780783688))))) (node (node (node (node (node (lf 155653) (lf 981897979403911246) (lf 155653) (lf 155653)) (node (lf 92487031301390908245950482) (lf 76972794044428) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 118211661586583) (lf 738667310608580620) (lf 118211661586583) (lf 118211661586583)) (node (lf 2105595) (lf 846777890921480248) (lf 2105595) (lf 2105595))) (node (node (lf 13624369291) (lf 1008926169741606928) (lf 13624369291) (lf 13624369291)) (node (lf 32439015923739) (lf 1099000915765919782) (lf 32439015923739) (lf 32439015923739)) (node (lf 1843297) (lf 76972793987084) (lf 1843297) (lf 1843297)) (node (lf 3359031) (lf 9002920942854914785348) (lf 3359031) (lf 3359031))) (node (node (lf 1253401) (lf 119852807651372) (lf 1253401) (lf 1253401)) (node (lf 118211393151111) (lf 1099000917779185732) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860028488) (lf 1098959680724336660) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3375485)) (node (node (lf 1826967) (lf 1008923971792142422) (lf 1826967) (lf 1826967)) (node (lf 1695823) (lf 765702099425329160) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 9002857875967457067046) (lf 16712130791) (lf 16712130791)) (lf 10939121708))) (node (node (node (lf 1335443) (lf 1135026963804553306) (lf 1335443) (lf 1335443)) (node (lf 29140480991253) (lf 909808494965243924) (lf 29140480991253) (lf 29140480991253)) (node (lf 12691900407449987498056) (lf 765688909446594572) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 17249050873) (lf 909828285704781880) (lf 17249050873) (lf 17249050873))) (node (node (lf 5301723143) (lf 900803493190074392) (lf 5301723143) (lf 5301723143)) (node (lf 33539064504349) (lf 122607492595762) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892581) (lf 9002749779680795328532) (lf 1892581) (lf 1892581)) (node (lf 3293509) (lf 9002956974950468698186) (lf 3293509) (lf 3293509))) (node (node (lf 3959660571) (lf 1135026961187029036) (lf 3959660571) (lf 3959660571)) (node (lf 7047028805) (lf 1062960569982378058) (lf 7047028805) (lf 7047028805)) (node (lf 68727060930605) (lf 7305712384087305895972) (lf 68727060930605) (lf 68727060930605)) (lf 10939170832)) (node (node (lf 352291) (lf 122605478772744) (lf 352291) (lf 352291)) (node (lf 925775) (lf 891810587452260360) (lf 925775) (lf 925775)) (node (lf 140754200477940) (lf 7305793452179133595690) (lf 140754200477940) (lf 140754200477940)) (lf 113260637044782))) (node (node (node (lf 13221601413) (lf 83570400100368) (lf 13221601413) (lf 13221601413)) (node (lf 31339772796967) (lf 1004400584444756004) (lf 31339772796967) (lf 31339772796967)) (node (lf 9224371956382669815962) (lf 8117396131735627300876) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326217) (lf 8117450201319434911804) (lf 3326217) (lf 3326217))) (node (node (lf 12013723795) (lf 8265105198911463276568) (lf 12013723795) (lf 12013723795)) (node (lf 516143) (lf 1062972119954849848) (lf 516143) (lf 516143)) (node (lf 7315726437) (lf 801722104512135188) (lf 7315726437) (lf 7315726437)) (lf 3277145)) (node (node (lf 51131384569869) (lf 1008906379606097974) (lf 51131384569869) (lf 51131384569869)) (node (lf 6107553867) (lf 6980100184) (lf 6107553867) (lf 6107553867)) (node (lf 7584194665) (lf 7231970443788607258660) (lf 7584194665) (lf 7584194665)) (lf 89620398637080)) (node (node (lf 12282290311) (lf 14965997576) (lf 12282290311) (lf 12282290311)) (node (lf 50033618214931) (lf 1062952873400696840) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846250203) (lf 828760194950823986) (lf 16846250203) (lf 16846250203)) (lf 123156241842228))) (node (node (node (lf 79791760533807327459983364) (lf 123151745187856) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 66524279136309) (lf 1062939679261450276) (lf 66524279136309) (lf 66524279136309)) (node (lf 14832853149) (lf 882782498684698636) (lf 14832853149) (lf 14832853149)) (node (lf 3195173) (lf 990895279094595644) (lf 3195173) (lf 3195173))) (node (node (lf 702645114753925252) (lf 8265042150715703230492) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 1613893) (lf 891820484734795844) (lf 1613893) (lf 1613893)) (node (lf 1099008066820014244) (lf 846758099712180244) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3309929)) (node (node (lf 8117414157133615939724) (lf 9150548940839411433544) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 6241738821) (lf 1099008059235991647) (lf 6241738821) (lf 6241738821)) (node (lf 16309182643) (lf 8707755005684329529380) (lf 16309182643) (lf 16309182643)) (lf 89620667007004)) (node (node (lf 1053944578863022218) (lf 1004400582834143244) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16443482309) (lf 6789068428839538032652) (lf 16443482309) (lf 16443482309)) (node (lf 139104664527069) (lf 7453376416366379712562) (lf 139104664527069) (lf 139104664527069)) (lf 1008908582051905594)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981902379597906006) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 837769598262853778) (lf 1098955282677751820) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1108007568553853078) (lf 9002749775282748817420) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056439) (lf 7305793459875714990136) (lf 2056439) (lf 2056439))) (node (node (lf 24740957921293) (lf 136347495825424) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916399648939) (lf 1004413778987139114) (lf 103916399648939) (lf 103916399648939)) (node (lf 140752589668572) (lf 1098955282677825548) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522871) (lf 107759119564868) (lf 3522871) (lf 3522871))) (node (node (lf 48932092846101) (lf 1116992771199516716) (lf 48932092846101) (lf 48932092846101)) (node (lf 8486466157489704943750) (lf 108858027212870) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7181262891) (lf 6789167521225479897124) (lf 7181262891) (lf 7181262891)) (lf 3539325)) (node (node (lf 2214830097) (lf 1008926170815397978) (lf 2214830097) (lf 2214830097)) (node (lf 43435743043599) (lf 882795691481792520) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577781975) (lf 6789203553321033809962) (lf 16577781975) (lf 16577781975)) (lf 102265520603180))) (node (node (node (lf 872488965) (lf 1117015865977405536) (lf 872488965) (lf 872488965)) (node (lf 33538930286613) (lf 81370236518420) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 6936777489418304241676) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105593) (lf 101162049798200) (lf 2105593) (lf 2105593))) (node (node (lf 113259295359110) (lf 9297996766251510611992) (lf 113259295359110) (lf 113259295359110)) (node (lf 68723570860061) (lf 1062947375842844722) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 6567806583544469602324) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 990902975675990090) (lf 3293511) (lf 3293511))) (node (node (lf 10537361555) (lf 136347495825452) (lf 10537361555) (lf 10537361555)) (node (lf 57729259970569) (lf 115455096979538) (lf 57729259970569) (lf 57729259970569)) (node (lf 138554371817700) (lf 8117369123332002562084) (lf 138554371817700) (lf 138554371817700)) (lf 102265520603152)) (node (node (lf 1400995) (lf 122607492284424) (lf 1400995) (lf 1400995)) (node (lf 7583948817) (lf 846777889042399240) (lf 7583948817) (lf 7583948817)) (node (lf 140754200477880) (lf 8707809052178392956970) (lf 140754200477880) (lf 140754200477880)) (lf 123156241842222))) (node (node (node (lf 882795696851353733) (lf 1116978477548142608) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 101717107957927) (lf 1004410480049553444) (lf 101717107957927) (lf 101717107957927)) (node (lf 53332555816989) (lf 7231970430594467725324) (lf 53332555816989) (lf 53332555816989)) (node (lf 3326229) (lf 7453376421863937851452) (lf 3326229) (lf 3326229))) (node (node (lf 29139004497941) (lf 9150566928849641881624) (lf 29139004497941) (lf 29139004497941)) (node (lf 2105533) (lf 1004411581171810364) (lf 2105533) (lf 2105533)) (node (lf 7852630117) (lf 7231952420594004721684) (lf 7852630117) (lf 7852630117)) (lf 3490139)) (node (node (lf 86322065875085) (lf 9150485882748046737466) (lf 86322065875085) (lf 86322065875085)) (node (lf 129207314800843) (lf 134148203995224) (lf 129207314800843) (lf 129207314800843)) (node (lf 7852679251) (lf 8707709969688055742500) (lf 7852679251) (lf 7852679251)) (lf 900803493189935128)) (node (node (lf 12416508069) (lf 14966128648) (lf 12416508069) (lf 12416508069)) (node (lf 12470512453668770955282) (lf 107759119400968) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727329366109) (lf 7453331380370105925682) (lf 68727329366109) (lf 68727329366109)) (lf 138551552344116))) (node (node (node (lf 9740205143287027277828) (lf 1008906378532012048) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 1515703) (lf 1004396186532397094) (lf 1515703) (lf 1515703)) (node (lf 139103322218653) (lf 7453376395475658784780) (lf 139103322218653) (lf 139103322218653)) (node (lf 3162407) (lf 9003074060844199149628) (lf 3162407) (lf 3162407))) (node (node (lf 3691175955) (lf 8043744272225569259548) (lf 3691175955) (lf 3691175955)) (node (lf 1630279) (lf 945863679390810175) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 9002857866071852417044) (lf 7047274567) (lf 7047274567)) (lf 3482023)) (node (node (lf 221207) (lf 9150593976835685220424) (lf 221207) (lf 221207)) (node (lf 6241738765) (lf 801717702841434120) (lf 6241738765) (lf 6241738765)) (node (lf 13724918087124272316468) (lf 1062939679261392932) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 819744752848519196)) (node (node (lf 33538124898317) (lf 882782499154460684) (lf 33538124898317) (lf 33538124898317)) (node (lf 134155184259268) (lf 7748299120674179547148) (lf 134155184259268) (lf 134155184259268)) (node (lf 9445872513900345131228) (lf 945853785262669874) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1116999922454822970)))) (node (node (node (node (lf 1335429) (lf 117660831318102) (lf 1335429) (lf 1335429)) (node (lf 8929061901273685835922) (lf 1004396185324437524) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287348761) (lf 6789167508031340363788) (lf 53332287348761) (lf 53332287348761)) (node (lf 2023647) (lf 8117450199120411656248) (lf 2023647) (lf 2023647))) (node (node (lf 85771370446980) (lf 8264843990133075312664) (lf 85771370446980) (lf 85771370446980)) (node (lf 138001394393259) (lf 1099000916034355242) (lf 138001394393259) (lf 138001394393259)) (node (lf 140752589668512) (lf 6789140490831622602772) (lf 140752589668512) (lf 140752589668512)) (node (lf 3440955) (lf 1098986069003403332) (lf 3440955) (lf 3440955))) (node (node (lf 101715631349909) (lf 1008916274136809516) (lf 101715631349909) (lf 101715631349909)) (node (lf 57729259987013) (lf 1099000917913403462) (lf 57729259987013) (lf 57729259987013)) (node (lf 15906726059) (lf 765702102512386084) (lf 15906726059) (lf 15906726059)) (lf 3441023)) (node (node (lf 10805813401) (lf 1117015860944175200) (lf 10805813401) (lf 10805813401)) (node (lf 131405532684431) (lf 1062939679260966920) (lf 131405532684431) (lf 131405532684431)) (node (lf 70926621122665) (lf 6936804527508742930474) (lf 70926621122665) (lf 70926621122665)) (lf 123158389325868))) (node (node (node (lf 1409392645) (lf 1135043456478969976) (lf 1409392645) (lf 1409392645)) (node (lf 64325255864341) (lf 81370840555540) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 8707664920497642422284) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3219847) (lf 9003002001051137835064) (lf 3219847) (lf 3219847))) (node (node (lf 5570207763) (lf 8265042148516679974936) (lf 5570207763) (lf 5570207763)) (node (lf 68723570745373) (lf 1004410481391730744) (lf 68723570745373) (lf 68723570745373)) (node (lf 1892515) (lf 8707628896098669903892) (lf 1892515) (lf 1892515)) (node (lf 3277139) (lf 1098999263142838360) (lf 3277139) (lf 3277139))) (node (node (lf 14698111123) (lf 1008916274136809524) (lf 14698111123) (lf 14698111123)) (node (lf 57730333745161) (lf 115455701016658) (lf 57730333745161) (lf 57730333745161)) (node (lf 16913375460) (lf 6936804524210208047140) (lf 16913375460) (lf 16913375460)) (lf 10939662352)) (node (node (lf 10773348927599370608674) (lf 122608700391432) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 925793) (lf 1062950674377408520) (lf 925793) (lf 925793)) (node (lf 8389615675) (lf 9003074050948594499626) (lf 8389615675) (lf 8389615675)) (lf 136352529055790))) (node (node (node (lf 4764917767) (lf 109955994976272) (lf 4764917767) (lf 4764917767)) (node (lf 135801968320663) (lf 945846088077295652) (lf 135801968320663) (lf 135801968320663)) (node (lf 8389402717) (lf 846753701665669132) (lf 8389402717) (lf 8389402717)) (node (lf 3440925) (lf 909830485801779260) (lf 3440925) (lf 3440925))) (node (node (lf 10182836931262867980292) (lf 981870486713892892) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 565315) (lf 1004418178241675324) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 828743701202665492) (lf 7852564517) (lf 7852564517)) (lf 3162467)) (node (node (lf 103914654638221) (lf 9298276008120105762874) (lf 103914654638221) (lf 103914654638221)) (node (lf 981897982089117834) (lf 1062970465587028060) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16577896691) (lf 7748515306650433257508) (lf 16577896691) (lf 16577896691)) (lf 963877532842246168)) (node (node (lf 32438747504683) (lf 666609717040283660) (lf 32438747504683) (lf 32438747504683)) (node (lf 14698569875) (lf 108858631045128) (lf 14698569875) (lf 14698569875)) (node (lf 114852675792889672121417788) (lf 8707709977384637136946) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 1008913531129298998))) (node (node (node (lf 5033517067) (lf 109958679560208) (lf 5033517067) (lf 5033517067)) (node (lf 136901614297241) (lf 1004410480183771174) (lf 136901614297241) (lf 136901614297241)) (node (lf 794719) (lf 909804096448970764) (lf 794719) (lf 794719)) (node (lf 3309867) (lf 891820485338775620) (lf 3309867) (lf 3309867))) (node (node (lf 12282175639) (lf 9298140883638609985564) (lf 12282175639) (lf 12282175639)) (node (lf 98531217785703672605851654) (lf 122608700555332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911015) (lf 9002893894868871446548) (lf 16040911015) (lf 16040911015)) (lf 3309941)) (node (node (lf 1319067) (lf 9150548944137946316878) (lf 1319067) (lf 1319067)) (node (lf 565261) (lf 1062926485121237000) (lf 565261) (lf 565261)) (node (lf 16980549875) (lf 9003074047650059616292) (lf 16980549875) (lf 16980549875)) (lf 981891931620196380)) (node (node (lf 59927477723173) (lf 909804096918732812) (lf 59927477723173) (lf 59927477723173)) (node (lf 134155184144532) (lf 6272631652368769122316) (lf 134155184144532) (lf 134155184144532)) (node (lf 9335178535360133824700) (lf 1098976173398622258) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 963880284506996808)))) (node (node (node (node (lf 1335431) (lf 1008926174237950042) (lf 1335431) (lf 1335431)) (node (lf 64325255864371) (lf 1004406080929234964) (lf 64325255864371) (lf 64325255864371)) (node (lf 66526963769417) (lf 7453250294686092181516) (lf 66526963769417) (lf 66526963769417)) (node (lf 8658067569) (lf 7453376419664914595896) (lf 8658067569) (lf 8658067569))) (node (node (lf 85771370446980) (lf 900803493190008856) (lf 85771370446980) (lf 85771370446980)) (node (lf 1126003273486385306) (lf 1004410480989077554) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 843843) (lf 7748371182666264117268) (lf 843843) (lf 843843)) (node (lf 3547567) (lf 9002956972751445442630) (lf 3547567) (lf 3547567))) (node (node (lf 101165338640532) (lf 1008919572671741996) (lf 101165338640532) (lf 101165338640532)) (node (lf 4899528713) (lf 990902975072010314) (lf 4899528713) (lf 4899528713)) (node (lf 16846250155) (lf 9002776810074652622884) (lf 16846250155) (lf 16846250155)) (lf 107212584452112)) (node (node (lf 15100813465) (lf 122606687084582) (lf 15100813465) (lf 15100813465)) (node (lf 1071978770998018190) (lf 93464394285064) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926621024345) (lf 7231970447087142141994) (lf 70926621024345) (lf 70926621024345)) (lf 138549404860460))) (node (node (node (lf 4630683653) (lf 819738698689216528) (lf 4630683653) (lf 4630683653)) (node (lf 64324987297813) (lf 1098959680724262932) (lf 64324987297813) (lf 64324987297813)) (node (lf 9224371956933029675210) (lf 7305739392490930634764) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3350935) (lf 7305793462074738245692) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 7896134288639582126104) (lf 10134659219) (lf 10134659219)) (node (lf 16980091037) (lf 101161445818424) (lf 16980091037) (lf 16980091037)) (node (lf 1990851) (lf 7231925398996240449556) (lf 1990851) (lf 1990851)) (lf 3490135)) (node (node (lf 33537051025421) (lf 136347495825460) (lf 33537051025421) (lf 33537051025421)) (node (lf 13490503876) (lf 1098993765584724050) (lf 13490503876) (lf 13490503876)) (node (lf 16040943823) (lf 8117396144929766834212) (lf 16040943823) (lf 16040943823)) (lf 89620398571544)) (node (node (lf 125355399856260) (lf 122609103093768) (lf 125355399856260) (lf 125355399856260)) (node (lf 6510157841) (lf 945859281344233480) (lf 6510157841) (lf 6510157841)) (node (lf 16980599019) (lf 7453313365971596410930) (lf 16980599019) (lf 16980599019)) (lf 109964249595956))) (node (node (node (lf 11208417415) (lf 136347495268368) (lf 11208417415) (lf 11208417415)) (node (lf 1107986675685179542) (lf 990882084351082532) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12839492374438441861148) (lf 9002857861673805905932) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3440927) (lf 990895278289256508) (lf 3440927) (lf 3440927))) (node (node (lf 10537312403) (lf 819740901605031964) (lf 10537312403) (lf 10537312403)) (node (lf 1614019) (lf 1004423675799896124) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 9002839851673342902292) (lf 15906676901) (lf 15906676901)) (lf 3342691)) (node (node (lf 121508719730829) (lf 927851481917931592) (lf 121508719730829) (lf 121508719730829)) (node (lf 614469) (lf 129749620686943) (lf 614469) (lf 614469)) (node (lf 16577880275) (lf 9002893903664964468772) (lf 16577880275) (lf 16577880275)) (lf 1116982327987077144)) (node (node (lf 129205167022219) (lf 1004393985764278284) (lf 129205167022219) (lf 129205167022219)) (node (lf 14832787605) (lf 134148204068872) (lf 14832787605) (lf 14832787605)) (node (lf 141304224719069) (lf 882803389405626418) (lf 141304224719069) (lf 141304224719069)) (lf 1135007172595253302))) (node (node (node (lf 13624254603) (lf 1008923970718318608) (lf 13624254603) (lf 13624254603)) (node (lf 16711622809) (lf 122606687289382) (lf 16711622809) (lf 16711622809)) (node (lf 1843423) (lf 9002920912068589207564) (lf 1843423) (lf 1843423)) (node (lf 3162419) (lf 909834882774548548) (lf 3162419) (lf 3162419))) (node (node (lf 12282159239) (lf 1116978477548830748) (lf 12282159239) (lf 12282159239)) (node (lf 113812943986823) (lf 122608700686404) (lf 113812943986823) (lf 113812943986823)) (node (lf 66528037642313) (lf 9002920916466635718676) (lf 66528037642313) (lf 66528037642313)) (lf 3449251)) (node (node (lf 1269911) (lf 1117005965339525198) (lf 1269911) (lf 1269911)) (node (lf 7315628101) (lf 828743699054886920) (lf 7315628101) (lf 7315628101)) (node (lf 8121147479) (lf 828753596807315494) (lf 8121147479) (lf 8121147479)) (lf 1116982328255512604)) (node (node (lf 1466419) (lf 76972190007308) (lf 1466419) (lf 1466419)) (node (lf 65426915254343) (lf 7231862344203410636812) (lf 65426915254343) (lf 65426915254343)) (node (lf 1007711) (lf 9003074055346641010738) (lf 1007711) (lf 1007711)) (lf 109964249923656))))) (node (node (node (node (node (lf 90119) (lf 1008919577168183374) (lf 90119) (lf 90119)) (node (lf 92487031319405306755432466) (lf 122604942589964) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108007568553951430) (lf 8117306059743079727116) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2105591) (lf 846777891995222072) (lf 2105591) (lf 2105591))) (node (node (lf 13624500363) (lf 123152819290128) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550665770) (lf 882798991828877354) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510321753) (lf 1062926485121859596) (lf 6510321753) (lf 6510321753)) (node (lf 3408183) (lf 8707809066472044118084) (lf 3408183) (lf 3408183))) (node (node (lf 13745439023113) (lf 123151745187884) (lf 13745439023113) (lf 13745439023113)) (node (lf 8486466157489772093634) (lf 1004413780866187334) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1925227) (lf 9003074038853966594068) (lf 1925227) (lf 1925227)) (lf 3416479)) (node (node (lf 1826959) (lf 9150593984532266614870) (lf 1826959) (lf 1826959)) (node (lf 5302214727) (lf 801730896981164040) (lf 5302214727) (lf 5302214727)) (node (lf 16712130775) (lf 882796792335859750) (lf 16712130775) (lf 16712130775)) (lf 10939170860))) (node (node (node (lf 1597587) (lf 1135026965952036954) (lf 1597587) (lf 1597587)) (node (lf 64324987412517) (lf 1004413777510744084) (lf 64324987412517) (lf 64324987412517)) (node (lf 12691792317210438467608) (lf 8707628891700623392780) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 17249050849) (lf 8707773031077955321912) (lf 17249050849) (lf 17249050849))) (node (node (lf 5301985295) (lf 963853888912785432) (lf 5301985295) (lf 5301985295)) (node (lf 68723570860085) (lf 990889780932476978) (lf 68723570860085) (lf 68723570860085)) (node (lf 1925349) (lf 6567788569145960087572) (lf 1925349) (lf 1925349)) (node (lf 3342661) (lf 990902974870650954) (lf 3342661) (lf 3342661))) (node (node (lf 6107144219) (lf 123152819290156) (lf 6107144219) (lf 6107144219)) (node (lf 4899512329) (lf 1062972121162809418) (lf 4899512329) (lf 4899512329)) (node (lf 7584194605) (lf 7453286336677250744356) (lf 7584194605) (lf 7584194605)) (lf 13086654480)) (node (node (lf 417827) (lf 90166329114632) (lf 417827) (lf 417827)) (node (lf 647185) (lf 97863514603528) (lf 647185) (lf 647185)) (node (lf 1153058410315284664) (lf 7748515309948968140842) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 117658683621422))) (node (node (node (lf 11074183301) (lf 1116976278524854288) (lf 11074183301) (lf 11074183301)) (node (lf 93696104730989123407855654) (lf 1004403882979688484) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1810525) (lf 828739304229896204) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 882808888037507132) (lf 3195157) (lf 3195157))) (node (node (lf 12013756563) (lf 963853890657894424) (lf 12013756563) (lf 12013756563)) (node (lf 1548473) (lf 1099000916973879352) (lf 1548473) (lf 1548473)) (node (lf 7852597349) (lf 8707664924895688933396) (lf 7852597349) (lf 7852597349)) (lf 3293529)) (node (node (lf 85835946946058649289785356) (lf 1135007169977909302) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 58829979639883) (lf 14966128728) (lf 58829979639883) (lf 58829979639883)) (node (lf 8657969257) (lf 846766895805202468) (lf 8657969257) (lf 8657969257)) (lf 107212584681496)) (node (node (lf 15503646887) (lf 120952655151112) (lf 15503646887) (lf 15503646887)) (node (lf 12470512453668972421186) (lf 1098981670956531720) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846119099) (lf 8707691962986127622194) (lf 16846119099) (lf 16846119099)) (lf 123158389325876))) (node (node (node (lf 9740205138888510980100) (lf 7516618768) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 66524279136281) (lf 1062972118612672548) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766813) (lf 8117450174931155845132) (lf 139103053766813) (lf 139103053766813)) (node (lf 3260709) (lf 9003002003250161090620) (lf 3260709) (lf 3260709))) (node (node (lf 1237015) (lf 9150485866255372320796) (lf 1237015) (lf 1237015)) (node (lf 11953940559313576148996) (lf 1004411581708681284) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892455) (lf 8117414150532183326740) (lf 1892455) (lf 1892455)) (lf 3342697)) (node (node (lf 8117414155484147122316) (lf 8265123239698251857992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7315480645) (lf 1099008066416705644) (lf 7315480645) (lf 7315480645)) (node (lf 2007157) (lf 7748542328248197529636) (lf 2007157) (lf 2007157)) (lf 89620667023388)) (node (node (lf 33538124898341) (lf 1004403881369075724) (lf 33538124898341) (lf 33538124898341)) (node (lf 14832672917) (lf 6936642381429482881036) (lf 14832672917) (lf 14832672917)) (node (lf 139104664527037) (lf 891810589734125618) (lf 139104664527037) (lf 139104664527037)) (lf 1008913531397734458)))) (node (node (node (node (lf 1106053) (lf 1008923975214694486) (lf 1106053) (lf 1106053)) (node (lf 1089973376620322978) (lf 1099000914021089292) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 9076798001593970114710) (lf 6936723446222775697420) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056431) (lf 7453367412465659838520) (lf 2056431) (lf 2056431))) (node (node (lf 1946296333) (lf 138546787516432) (lf 1946296333) (lf 1946296333)) (node (lf 103916399648923) (lf 122606955724842) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709958095008) (lf 9003074034455920082956) (lf 123709958095008) (lf 123709958095008)) (node (lf 3277113) (lf 1062957271447437380) (lf 3277113) (lf 3277113))) (node (node (lf 48932092846089) (lf 1116994970222805036) (lf 48932092846089) (lf 48932092846089)) (node (lf 1646665) (lf 122608834773062) (lf 1646665) (lf 1646665)) (node (lf 16040960235) (lf 6936741473815424745508) (lf 16040960235) (lf 16040960235)) (lf 3359103)) (node (node (lf 6509830173) (lf 9150593986731289870426) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 891802890870751240) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577650871) (lf 6936777505910978658346) (lf 16577650871) (lf 16577650871)) (lf 117660831105068))) (node (node (node (lf 1409359877) (lf 1135030264486920288) (lf 1409359877) (lf 1409359877)) (node (lf 64325524332597) (lf 122605479329812) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626206978123) (lf 7231925394598193938444) (lf 67626206978123) (lf 67626206978123)) (node (lf 2105569) (lf 1062950674377670712) (lf 2105569) (lf 2105569))) (node (node (lf 1140957193) (lf 7600959361861928157208) (lf 1140957193) (lf 1140957193)) (node (lf 33538661785629) (lf 1062972119552196658) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 6789167512429386874900) (lf 1925351) (lf 1925351)) (node (lf 3342663) (lf 1098989367538286666) (lf 3342663) (lf 3342663))) (node (node (lf 10537361547) (lf 1135043453861691436) (lf 10537361547) (lf 10537361547)) (node (lf 7047159881) (lf 122609640079442) (lf 7047159881) (lf 7047159881)) (node (lf 15906717924) (lf 801730900605157412) (lf 15906717924) (lf 15906717924)) (lf 109964249595920)) (node (node (lf 1466531) (lf 122607894986760) (lf 1466531) (lf 1466531)) (node (lf 794697) (lf 882806686598234120) (lf 794697) (lf 794697)) (node (lf 140754200461496) (lf 990885382684606506) (lf 140754200461496) (lf 140754200461496)) (lf 123158389325870))) (node (node (node (lf 1105927) (lf 1134992876326060048) (lf 1105927) (lf 1105927)) (node (lf 135802102669491) (lf 1004411579561197604) (lf 135802102669491) (lf 135802102669491)) (node (lf 8389369947) (lf 7305757406889440149516) (lf 8389369947) (lf 8389369947)) (node (lf 3408153) (lf 891816086218522684) (lf 3408153) (lf 3408153))) (node (node (lf 10182728842672787832836) (lf 1008889886931681304) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1515681) (lf 909830485197799484) (lf 1515681) (lf 1515681)) (node (lf 7315693637) (lf 7305739396888977145876) (lf 7315693637) (lf 7315693637)) (lf 3244381)) (node (node (lf 103914386186389) (lf 8265105217603160948794) (lf 103914386186389) (lf 103914386186389)) (node (lf 120410416439435) (lf 134155384815704) (lf 120410416439435) (lf 120410416439435)) (node (lf 7852679219) (lf 9002857874867945439268) (lf 7852679219) (lf 7852679219)) (lf 900827138058944536)) (node (node (lf 1515687) (lf 129749620613128) (lf 1515687) (lf 1515687)) (node (lf 14698602707) (lf 1062957271447273480) (lf 14698602707) (lf 14698602707)) (node (lf 68727329366077) (lf 846774592386596914) (lf 68727329366077) (lf 68727329366077)) (lf 837769597188259894))) (node (node (node (lf 1812045835) (lf 100063074762768) (lf 1812045835) (lf 1812045835)) (node (lf 12416639129) (lf 1004400584578973734) (lf 12416639129) (lf 12416639129)) (node (lf 16980353181) (lf 8707754992490189996044) (lf 16980353181) (lf 16980353181)) (node (lf 3309863) (lf 7453376426261984362564) (lf 3309863) (lf 3309863))) (node (node (lf 5838921751) (lf 8265105201110486532124) (lf 5838921751) (lf 5838921751)) (node (lf 47834057990151) (lf 945863680263340100) (lf 47834057990151) (lf 47834057990151)) (node (lf 7047274535) (lf 7305793440084505690132) (lf 7047274535) (lf 7047274535)) (lf 3178869)) (node (node (lf 778267) (lf 1117002666804641864) (lf 778267) (lf 778267)) (node (lf 7315480589) (lf 828739301008310280) (lf 7315480589) (lf 7315480589)) (node (lf 13724936101522781798452) (lf 1098968476817227812) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 837759151358033948)) (node (node (lf 59927477723179) (lf 1004410478438940684) (lf 59927477723179) (lf 59927477723179)) (node (lf 120960373522580) (lf 666609716570521612) (lf 120960373522580) (lf 120960373522580)) (node (lf 9445872513900345131196) (lf 9002956961756329164850) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1135009371618508858)))) (node (node (node (node (lf 1597573) (lf 1117010366271782998) (lf 1597573) (lf 1597573)) (node (lf 33538930286643) (lf 1004400583371014164) (lf 33538930286643) (lf 33538930286643)) (node (lf 66526426882121) (lf 6936741460621285212172) (lf 66526426882121) (lf 66526426882121)) (node (lf 1958111) (lf 882806689014251576) (lf 1958111) (lf 1958111))) (node (node (lf 85771370446980) (lf 9150287705672744402968) (lf 85771370446980) (lf 85771370446980)) (node (lf 846779546229620890) (lf 1004403883919212594) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 843877) (lf 6936714443421567451156) (lf 843877) (lf 843877)) (node (lf 3506491) (lf 9003074065242245660740) (lf 3506491) (lf 3506491))) (node (node (lf 828750302635278484) (lf 109958679560236) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 40136939708425) (lf 1004418179181199434) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040943819) (lf 8117333094534983532580) (lf 16040943819) (lf 16040943819)) (lf 3473791)) (node (node (lf 1319069) (lf 1135030259722092640) (lf 1319069) (lf 1319069)) (node (lf 1071978770998051014) (lf 1098968476816801800) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 66528306077785) (lf 828755795830571050) (lf 66528306077785) (lf 66528306077785)) (lf 10939662380))) (node (node (node (lf 2483134469) (lf 1135043458626453624) (lf 2483134469) (lf 2483134469)) (node (lf 33538661720085) (lf 122605479460884) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439179) (lf 9002812825677532119052) (lf 121510733439179) (lf 121510733439179)) (node (lf 3285391) (lf 1062950674377801784) (lf 3285391) (lf 3285391))) (node (node (lf 5570224147) (lf 900803495874592792) (lf 5570224147) (lf 5570224147)) (node (lf 12685107357) (lf 1004411580903374904) (lf 12685107357) (lf 12685107357)) (node (lf 1990891) (lf 9002776801278559600660) (lf 1990891) (lf 1990891)) (node (lf 3293523) (lf 129749620686936) (lf 3293523) (lf 3293523))) (node (node (lf 14698111115) (lf 1008923970718318644) (lf 14698111115) (lf 14698111115)) (node (lf 13490503876) (lf 122609640210514) (lf 13490503876) (lf 13490503876)) (node (lf 7584211023) (lf 7231952429390097743908) (lf 7584211023) (lf 7584211023)) (lf 136352529055760)) (node (node (lf 10773348923200854310916) (lf 108858027065352) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 794641) (lf 1098979471933243400) (lf 794641) (lf 794641)) (node (lf 8255332443) (lf 6936804531906789441586) (lf 8255332443) (lf 8255332443)) (lf 138549404860462))) (node (node (node (lf 4765048839) (lf 117653515894800) (lf 4765048839) (lf 4765048839)) (node (lf 828762948696850582) (lf 1004418176631062564) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510321693) (lf 8117414146134136815628) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 8707773033276978577468) (lf 3490077) (lf 3490077))) (node (node (lf 10182836931263069331460) (lf 1008892084880769052) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 581699) (lf 103360469073980) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 8117396136133673811988) (lf 6778560549) (lf 6778560549)) (lf 3195235)) (node (node (lf 103914386137229) (lf 7896134315027861192776) (lf 103914386137229) (lf 103914386137229)) (node (lf 1053955576127045770) (lf 1062972122370768988) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16846332147) (lf 8117450188125295378468) (lf 16846332147) (lf 16846332147)) (lf 981891931351760920)) (node (node (lf 58827026571307) (lf 1004384090159480844) (lf 58827026571307) (lf 58827026571307)) (node (lf 8929206034056095482002) (lf 111057654333448) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139105067245805) (lf 9002857882564526833714) (lf 139105067245805) (lf 139105067245805)) (lf 100066497790006))) (node (node (node (lf 9597722763) (lf 963883575726948368) (lf 9597722763) (lf 9597722763)) (node (lf 1515673) (lf 1004411579695415334) (lf 1515673) (lf 1515673)) (node (lf 778331) (lf 8117477196528920117260) (lf 778331) (lf 778331)) (node (lf 3408175) (lf 8707755023276515573828) (lf 3408175) (lf 3408175))) (node (node (lf 14429659287) (lf 1008892085954936860) (lf 14429659287) (lf 14429659287)) (node (lf 98531217821732469624815622) (lf 990899676537126980) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577781959) (lf 7453376399873705295892) (lf 16577781959) (lf 16577781959)) (lf 3342709)) (node (node (lf 1319063) (lf 8265123242996786741326) (lf 1319063) (lf 1319063)) (node (lf 893021) (lf 738671705165299720) (lf 893021) (lf 893021)) (node (lf 16980582645) (lf 6936777503711955402790) (lf 16980582645) (lf 16980582645)) (lf 1008895937198424092)) (node (node (lf 59926403915789) (lf 1004413776973873164) (lf 59926403915789) (lf 59926403915789)) (node (lf 1761367) (lf 6567779557548658819084) (lf 1761367) (lf 1761367)) (node (lf 9445872510601273245884) (lf 9003001997752602951730) (lf 9445872510601273245884) (lf 9445872510601273245884)) (lf 981894683016511560)))) (node (node (node (node (lf 1204363) (lf 1008926176385433690) (lf 1204363) (lf 1204363)) (node (lf 33538661834789) (lf 882786897200971796) (lf 33538661834789) (lf 33538661834789)) (node (lf 53332287234073) (lf 7748398199865981878284) (lf 53332287234073) (lf 53332287234073)) (node (lf 8658067553) (lf 891813887195267128) (lf 8658067553) (lf 8658067553))) (node (node (lf 10470137988) (lf 963853888912719896) (lf 10470137988) (lf 10470137988)) (node (lf 1126002723126591642) (lf 1004411580500721714) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 843811) (lf 738671708655091732) (lf 843811) (lf 843811)) (node (lf 3178821) (lf 108858631192646) (lf 3178821) (lf 3178821))) (node (node (lf 101165808427158) (lf 1008923970718318636) (lf 101165808427158) (lf 101165808427158)) (node (lf 57730333745223) (lf 1004423676739420234) (lf 57730333745223) (lf 57730333745223)) (node (lf 15772246187) (lf 6789203550022498926628) (lf 15772246187) (lf 15772246187)) (lf 89620666875920)) (node (node (lf 1843361) (lf 122609640030271) (lf 1843361) (lf 1843361)) (node (lf 8781650092016033906830) (lf 1062942977795899400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 66527500640313) (lf 846770194340085802) (lf 66527500640313) (lf 66527500640313)) (lf 10939170862))) (node (node (node (lf 4630814725) (lf 900803493189845008) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337380) (lf 1099000914557960212) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8191345281055680184474) (lf 7453313345080875483148) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3178761) (lf 7453367414664683094076) (lf 3178761) (lf 3178761))) (node (node (lf 10403094675) (lf 8265069170114444247064) (lf 10403094675) (lf 10403094675)) (node (lf 138551150198940) (lf 122607895248952) (lf 138551150198940) (lf 138551150198940)) (node (lf 1990819) (lf 7305712375291212873748) (lf 1990819) (lf 1990819)) (lf 3178841)) (node (node (lf 33537050976269) (lf 138546787516468) (lf 33537050976269) (lf 33537050976269)) (node (lf 1646790) (lf 1099000918718709842) (lf 1646790) (lf 1646790)) (node (lf 16040911055) (lf 828752498369429540) (lf 16040911055) (lf 16040911055)) (lf 107212584615960)) (node (node (lf 1368103) (lf 115455096930312) (lf 1368103) (lf 1368103)) (node (lf 7583899665) (lf 103359999082504) (lf 7583899665) (lf 7583899665)) (node (lf 16980599003) (lf 7748461271151486107698) (lf 16980599003) (lf 16980599003)) (lf 117660831105076))) (node (node (node (lf 13355901063) (lf 123151745138704) (lf 13355901063) (lf 13355901063)) (node (lf 1107986125593821334) (lf 1004423674189283364) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 15101305051) (lf 7305793435686459179020) (lf 15101305051) (lf 15101305051)) (node (lf 3490079) (lf 103361073053756) (lf 3490079) (lf 3490079))) (node (node (lf 10537345173) (lf 8264979100320919928860) (lf 10537345173) (lf 10537345173)) (node (lf 1630403) (lf 103361073111100) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 7231970434992514236436) (lf 16443547845) (lf 16443547845)) (lf 3178857)) (node (node (lf 6936696433977169445004) (lf 9150512912042392404040) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 761931) (lf 129757338239080) (lf 761931) (lf 761931)) (node (lf 16577880243) (lf 7453376408669798318116) (lf 16577880243) (lf 16577880243)) (lf 1116999920173121560)) (node (node (lf 102266058326154) (lf 765688908842614796) (lf 102266058326154) (lf 102266058326154)) (node (lf 16443400389) (lf 6051198665889813790732) (lf 16443400389) (lf 16443400389)) (node (lf 141304224719037) (lf 882803390479368242) (lf 141304224719037) (lf 141304224719037)) (lf 1135014320695902262))) (node (node (node (lf 11476787339) (lf 117655261069328) (lf 11476787339) (lf 11476787339)) (node (lf 1531963) (lf 1004423674323501094) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 8707809035685718540300) (lf 1827035) (lf 1827035)) (node (lf 3227955) (lf 8117477227315245695044) (lf 3227955) (lf 3227955))) (node (node (lf 14429642887) (lf 9298275991627431346204) (lf 14429642887) (lf 14429642887)) (node (lf 127008023060679) (lf 1062957271447494724) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751488355205487820872) (lf 990873288056700948) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3473785)) (node (node (lf 1269903) (lf 9298276019115222040654) (lf 1269903) (lf 1269903)) (node (lf 6241689613) (lf 846758097832804360) (lf 6241689613) (lf 6241689613)) (node (lf 8121147447) (lf 7231970444888118886438) (lf 8121147447) (lf 8121147447)) (lf 1116999920441557020)) (node (node (lf 32439284441139) (lf 122604942458892) (lf 32439284441139) (lf 32439284441139)) (node (lf 48934106488855) (lf 7305649320498383061004) (lf 48934106488855) (lf 48934106488855)) (node (lf 974943) (lf 7231970454783723536440) (lf 974943) (lf 974943)) (lf 1117002671837872200))))))
set_option maxRecDepth 524288 in
private def p22394 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d9e0d68f669e5712047954f278a1a3c9a786c2e11e193c3e1708f0e9e2715947894f0785c23c1a77fc2c11dfd3c261708f089dd30b5c7744ef785ba3bda772c2dd1dc93c1623f8f049db3119c76c439f89060e7a0efc1ad03bd078e0d681e29ee706b40f042eb85ba0baa21ec47f08790d6e170835a86ab0b841aa435385c20d4a76ac1af1da90e662418398872f120c1cb439d89060e720e4c1ab03913b4e03f8ed2841b06bc1064211835e08421ebc2e307ad0c2e16f830a881f1204207440d89021032205c481081508560d78214841f06bc1074213835e084a0f2c1ad03c90c3616f830c860f0b7c183430985be0c221abc2e106ad0d661708358880f1204203440989021022222c47f0889110623f8440887f11fc21f444388fe110a70cc2e11c31123e23e848e891b11f4246449388fa124a7b0c2df1ec13d7e13a8f5e9dd712047754169835e05a232dc65b02e53dc601e82e69edf02d47a94f6d896215e235ec68b0da61af2344c6fd0d113dae02c81889ed315b417386a50de93d9e03f81e29ecb192c37a4f6380c20cf27b0c06109f60c32173c2d505cd3d7e2c48f5d81ea096a248c46909213d6e2df84670be13d6609281488cb31a7432c4f578b820a627aac0f504ad31f61b3838118f93d4e16a803d01a63c7c1734f5185c60b741f94f4f80823b8a7a6c1751e9705f408b4f4989f213d430c4205834e08127a3c5c105353d1631482d29e8713b40298f418a0601a479fc6e50c871b443214f3d8b820a7279dc13102c93ce630d85690ba53cde264850288530fe42144e9f834a01c40ed4e739d3e3a341908e729d3f0cb418b8e9e9e6b108c4b04f338836105420c896c9e630cb426482e69cff0de41ba83631cfd2e665cc8caf0216365a797c60d0c0a16b2796c61d0ba53cae07b840a9e5305d40be81189e4f069403a81da837b06a40de46a58da21a92792c17502fa047a791c4e10af1192e368864a837b010c0de4f2189b2179c2bc4f1f8d4e193634d864c9e3b18bc0cf82d28be718a42f941fb8a720b1405081fa8c6b133401886349e370b7c24184810619125631784949e33043c0858ccc9e2f042c069467d8e0219f278ac5270a4624aa24ac47d033e1252090c12109aa134474b41219ab613346ae411d823a05dc0904f1381920f5a124c2c304913c4631d86a09e1f01f41aa4f0d826604bc1aa46538e0e194a785c0f7023d16f62de85bb0981027e28b85408137026c008809e9e1301f41ab4f0780fa0d62782c5c307a61102781c5130a5d3c0607a819b04de047a77fc5b902560a2277bc04905d53bce2bb85f082d31594064821082cf059c0ba81689ddf132c0dc4ee989e2015c17b4e2b9d8a38a603386418cca18ee38186408c6b068411c81f5037506de0db8e2c8c670dcc71741b7976618d40db84db1c5e18cc2d7c3611c4906de5d985af1a76068431a8ef31c62130c25684a91c2618ec0dc823d0472089c66a8e051b820304109828d1b2e06dc62186e18082055c04f463b9766384c19686350c66389416c84c30cd218ec35282e68c7b1a7c17345af9766138c70986350c66389426e83671c5d16ae2d786070b5518d601980311dee384a319ceef0956129c31982d505b6384c71484db1c5e0d6421b83771c5518ce7778ef31c62130c3198e1309c6136c69d8e2f06f6310c02286e10cd618f435c86348dc3068476281b903ea08f404e8e0502ae335231ac54517660ccc25584a71dde0d6421584c3095a199431a86e10a02126c27684ef1c3e35f4030802901620ddc7158437079a38a2319c63306e238aa319cef31c623bbc5d9832d1dfe1a7c31986b31e023ba466a8375188601040ac80969e033bbc25584a706b13bfe26182e69ddf2ecc261807d188600b477f8e1305aa0cb41738bb300fa310c01680871b2e3bbc26186a50c7619a47808e2f09ba3b1469d4f0180fa0dec6214eff80fa310c26d837b1c5d3bf62f580f89df7068411c81e703753be60cd811a9def138c69d4ef58b9e15ba779c4d91c5e137c1b98e128c6f18dc379856e9de3163c080825a9ddf07c40f48e2f09ba34ea0dbc039034a07a426b81b69ddb02d406a4eeb8b1e04042054ee9885610dc71482db0a9a02d41e64ee781aa192633386e90c911b2e0b986cb0e0e196a772c04505d53b8e03d80949dc311f424a45f780f6078a05ec0bf017a06222fac5f50c0a17da768c1af1da10e6e241839a8d5b1b4435646b18e021ac276fc4e10a691aa631986a89dbb1aa438086de8ce31c0433846b58c6e1ad276dc4ed05e919fe31a86e08cdb1c0433646738cfe1be43394535835206f2298c4ef0a0503fe07d80ff005103e629a84a70a6103ce07e80f9005103c607980f100513b662df813308813b5e34887110e093b5606082109da706ac0ef4ed18182156c1084e2782ee05f40b24e19825e04cc1ac4e0f9c32389c1c08e0e9c330dbc1b48e189d9f0e0471f4ecd82f205fc0b24ec79d8e390c1978e469d8f0c9c1928bc29d8b06840db420b835612c410581c89d873b147638ec29d9730b45fd822718b93b1e7638d4f0432375a762cec5045e085c1158d329d931814098829a9d8f08741198d209d873b0c762cec5044608e468f4ec59a86087c6e44ec39a6a36dc1138e0a9d8325ac1db887487430ebc1d983a110f13afe1da83a512b53af602c805d0311) (q (ReplayFast.packedGroup 6 0xc842815075866615142805073849a08427e6c58f1f9941c601f81baa0df00dc0188b7291f3108c47c506d89ae00fc762506b821601a2005c00b040d41a626c8672a0cf0c940848f52a0cb004c00f8098a0c7006404c50618e320f2a82fc01320bb007c04e505b8bd614ca77ac54d1de9416625484b70a65415e0288068a0ab16642b643ad866613b402983aca0a719ac0da505180ce3cfc280504f8b3e140a826c1570139412e11981b8a09300cc1738f1100cd411e01986a70d42191433f806904ce3cda822c64500d1404e7b9901303bd18e63448638a0871294257852ea083014c034503f807604247ec503d896e15e281dc03f207324f40dc503780a6042403446d3927a3b121d6c6d300ce0eb42805035874e019a819c51f010e0792818c031044e1b327cccf990a0540be28586d4a05b15b44ae86cca057003c17550298cc606e280dc4c70452406a355c6b50d55409e2658f810d994096466844911a1408e26385030dc61ba42b58455089e263a810c415131d407e20d842110f922064408847082a222280ec6411d891bf626385970df9029e23d80a702e53fc605982251fe1406e2a79002a0330034334501789f601840e45015807608c40848ff0a02712bc00c81c8a023144c783500f8032025a806c04102b238aa805c10f00d1402649e81baa00f13b41795005886e3c1a801c5970ad919ce289852a8007000c00281db0ce6081a800cf6501a53ffe2ad820e9ffb13740de4ffb808e3b7a7fcc39b06193fde19582e69feb165c4344ff380f6077a7f8c0d30c921b327f7c03b1fdb034c32481b89fd70c542768f369fd3154c05d83ca9fcf04340694ebf837615b44aec6e90ccd1af635e840090eb3afc43a895d075625aa2afc5630abd17562da85d49fcb137c7724fe382f20e6a7f0c17d08893f7e35a84a29fbb0ca479b4fdb806213541198fd980d219040dc4fd78272171c22046258c4a15dc2d44fd58c5616a27e9c46b0e3718ac38d4fd1824a16d4144419f833e123a125c62b1dc103be2c080ef04953dfe15a81d51efd3f3e34486949f8f135c1734f159f8e3c544934fcb883a1084209840711613f1e78a8529132d3cd61ed844497df2fbc71b859b1d752fbe2cb859f1c75231649288d1116a105c46249259e663cd44c348db9252245421188a0912f3f1c7e54145883e107444b4143828605145f748d591aa249422688da91ab112c22c88d49f8f107c7e34fcd8202103a7e5cfc912ca10844584fc98826105445c4fc7883a1044464412d825a057a7e2c5270a4624ba47ac45508ae112447a4fc3879e101a7e0c13103113efe2368fb69f27078c29e8f928c9f03bc3274fbd9f523b0a7ddc07b1f7314540f14f8985763e227dbcfb711120ed44464f4782623d1a7dbc3b7077226527dac17f1ece0a72070c0ef0b0205cc345824881b7036c07080289f670f3c2054fb180a2070a7d7c0cd0316052234bc69702913eb622a845b11f13bfe0ff8efe9f5707fc1444fa9818208327d3c10108193e961e7860d088119de17182e1087d0a2e0ea81fb0cee0a2a7d1c55b1e41193e2c08248828f193c0a34fa18c0a18247cfc4431f3b05fc1cd46978cae1a5a33bc6930ced1c5602884ef0e293e6e0bf84429f3319fc36b46758c9619d27cbc67f0d413e560cc848e9f27147c1cd4f9185fa0e627c7c0f502353e3626e8534927b24f41734f8b825a04bc0144f8982623cf27c3c12d01ba058a2afc55f0c313e160cb8f3a9f07011c29a4f818a06189e33f86648923189c2484f7f824a16d41454f7d8a2a3dca236c62708d93dee06f811c927b19ac35341178306045a434c869077224f27bcc5c708891c3625482108cb7010404b46538ca6196a32cc6590e193dde61081f71b613dd607a825c9e870bec2604f318266110a185c4fb06153c5e0cc846b091d3bee0ca80df02c13bce17683389ddf04e42e384429db70be41cc446d88da1c6a715c07d0139193e329864e8e37066424947198d6a1a8a38bc19d1dc11c56006865e8e2305cc36e470789a63da2381c2f908191c060648565042518f6269863c8dfb0c847a146f9806238aa379c02f1e2d124623e84908ddb00cc79841e183560782369c2d71db51b4626a8efa8d9b0684777469d8c4a3bca2fbc1ad0bed06ce0d081b283b706940ed41d9834a07621a5c2d906950bce16b82f285ef0b5c17b424b8586092a0e1c1a3038507060d181c0848f0b0c123428785820a1a0dcc1a1037106d60d081b4837706840dd4207834e081a1e5c2db07950bd616b82f4878f0b6c1e343c985b60f22219c4770865197634e865c8d331a7434c468d8d3a1a320b9c6d302e5195e36986568d371b4c366466b8d3619aa322c69b0c890036368800c8d8f1b4436346b78da21ada375c6ed0dd519ee376867a8d771bf435d46938e0e1a4a341c7070d051b6638886d88d231c4434846858e221a12374c6e90de51b1637486c48d1f1ba434746cf8df21b3a360c7030d811b5638086d48c631c0431846b38e021aca301c7170c051c4e38d86028e1f1c4c30146dd8e32180a36dc7150c051b66387860289471b6425146d78dae128a36ac6d50945198636e84a28cbf1b6c25141738cbe05ca32ec66102e518e632e8172801b18e400646318c620032144c2c105110a2e160828a886b11dc21a440188f210021e6c2db0799) (ReplayFast.packedGroup 6 0x6ea580c0c101c925a67cb82e6807325a4810803907ce2c048238969204200e41b78b00a08f0e04575502d96263d845414b0187ce0dd45804347865a411a01cd02112d20f9c1a3803906ea18dc1f3908107ba2bc48388a4d03e62b2c1f48b0515ea15342cb902d04660b1c55a5071836241c2840c4cb0992131c5268ffb160900e601c802d13690d1e4b49021068e0f9c1ba9071a14e29321a3c3dd07d20f9c1a3837516090d1e1ba80370c6e132c0d0834707ce2bac578842f153a0b6403980bb0aa6089c0dd86630cfa18c436a82070a0e143413f8a8903c229d402889b4a057143436a4f6989de13b4482ca411ec2293a1a3c34707ce429c526836914a5240e1948f68868f0fa41f38637099600dc76286670dd243041a3890506d22c5c55c8903165524162658b0515e22ad4481c54d046641521a3c4cb006e3b1433486a52182073c1a38b1715d626f416d86ec868f132c01b8ec50cc619b40d090c108fe120c16c8369160a2bc421789b514ea153436a90790a1a090c5448fa9051a2b2c11c8905068e240a810c363144d3e66240848320560c227b2ca1307ca28fc517854d0b2e3e6259bc597145d288e19689a492d325a459b4a138902120c27784ed14263d845114ae7866a26924b6c8e7089a25b2555c47f09060c6c1c3895892d30de4555495f92be16642cb8abe92bf2d3c2cf8ac6891711f4240847f12d225b44b28fc9089a037c47344898902120c27784ed14f23d84583443189920cb4281442f8902120c27784ed071b29d47b08ae6871711f4240847308fe120c4af896d12d225941c6838b09161224218842f07fe0ff43884b638902120c53e8f61161d2c5619e896695c312042418a851ec22c52555caab163e01cc5b18ae10c6e2d6c263860b0c2a0f8459985a51686165c7b2833513913d965af82d908fa120423f84831dda0fe45888f6114fe27240d180510a061b7c37286310c860f1481080689ddb120423f848313060d144ba4b63805a27225afc481090613bc2768a7f1ec22c425a9c5e715b92d1e28a852c95572aac59bca3306da289a0ddc4cb006e06ea591c0370d992bf614682be95570fac5558b1f15c30da457c4aab87d60db41bf8aea94c703041094a378b263cda503c4d720e127362ad908085eb015c27882f4918315347b28eec8c6f18dc57e90b306ba2c8a31bc637140e0d8c1bd88c08c6f11fc2418f0f16460d7c5a989cd0c6e0f9c5a3810b146d230659190a516bd18de8658b230c6e23041b38afc9183230459b90d916c618dc29090cb16464274308860b08fa185423f8b470b4a43241f38b530bda10b42e6899308262642460c8c1030a05ec1f081188c6f23040c2817b0c6e298c86b8afc94c723040c2817b023218dc8658b2307d20d945a94637a1aa281c5af847d08fe2d8c86d8b5321ba2bf42698aab02b20f742388ffd166e2d1c2e485eb14c6153485e8ae1007e42c411c86370d452aae5b190db16a6437457e84d321aa281c5af848108fe28dc85d90df05c63c4c5558b47016642f47a950dfa1b62d4c86e83f2a17708f485d50dd87ce432286dd0cb06be2c8a86cc8c1030a05ec86bc3eb0231435686a8b532192432c59183e706d22bf286ad0cb06da2c8a869c04b0a690d56240847f09060d541a9801f096e0f5a865c47f0906432c7878a06a197432c51b90a516be0e0c1c08b5307ce2bf2868c47f0906021c28f835aa19f0304866c55b0425432e06590c9918206140bd8118a18f0e341c58710a17b0cac4e648c388fa11fc46183452179230e23e84831185230623e88c107460e9446748c188fa120c45f80a5876a2302051c0a3014a18c2862c6e90ad5230e45f84131185430e27081bca183120423f90aca17f3fec2f650bd9196104c4664893912a11244494f659eca15ba85dcffd14c53c7e78f80cea1731b0435050b782b2026a859c47f09063c3c8528a0707022d7a858c3e905ce134c5b1509da13a11f4240848321620e944b850b1876a427623e8481090626141d1897293d72d1c19989c4924b164c23e8481084224924f2c9e513d6429484e83e9140527ae4ff8a07141e165c4f550af890211fc2a5854d13f6030c1eb49eb85aa428437286a50dda268a4f2c9ff140e427c26489d7007a0b9c350867f13ca283c2cb90a093cb275c50389e50b2600f484f84c905ce1a8433f90a093cb275c01e909f09920b9c350867f2142275c01e909f09920b9c353864d05ca27fc2cf89e713ae42bc85b90b313d63c842ad89e5044a42c285bc47d0902034c21090b5883624da859c9d7090211fc11b822113b627942ad8f230bca0fbc06483d6a16307444ed50af890211fc05880b5016627ec4f2856507ad42b61718f12a15708f40dc50a993e63d844ee50a789ba3e0a852c47f0906428e2898352a143132424084831fd627cc7b089dd09de140c84fc32d134542761b2837f13ed426e2e3813905390c2e030830aa03f0ca4264904e9103407c4405099898e400a84bc27f03c942560f48b9ea127198c7625091882a24d2847c213096e0792846c23903e606ea845c5970849422628a852ea10f132c76243578a260d5a842c56b0a4613fa841c51f06b1189e3138ec480df0b6c05c806f0c6107062778051038142061468212a0ff13b4190805305e941f628581f11d3d41ee2e085eea0f313bc7d8507789da))) (q (ReplayFast.packedGroup 6 0x9cc277830909da2b8427584e909361274273849913260d54305861508fe010480884890b4e00340ab85a50b9a29dc8078f1a801b132c0d090c10c220604239829d1f5209344ce8a7b14ee29b45398f1b00ea079c11c804f135606d401886630cd2199c00686710c861ba405b80b91e4e07640348067050602840c8865d0e2616542b645a78082152e03d809884e718dc4c984cb06aa03048608309007211fc1398a0f167e01048088b2b0b4e2a144ac80e502ae05645ad842d1f762b8c8608b3f05b606843088181152a0a7428681e70426152c36a865f0cc61adc76280050799256623f90111656430459f82db0996068408289d300620144034863f0cda41e41218ed51f76152c8158a948b4f11fc8088b2b21822cfc16d80410c6e132c0d080c10c2206040df824d0b4e2b8476a8fa9152a0a742a5850d02ae1b5407289d30c7e0414018904084e7073c13945cd86aa09347d48611030217344d146fd8bd611c22e6c355049a3ea424184811ec2030401c863702f6060414685a70b9a27944f789f302ca01240728105142a00c437e89fe8b4f093476a84b70bed09ce4c98355007218dc2d3810512b23eec1394a15938a28544d8427384e618440c08fa913470b1c14e4959899627744ff89a30b2e256250ac2391fe9169e1aa85a70612285451d45a786120d5401c86370c1611f430a847f0b4e42bc2d289ff0b2e408a51dc0c10c22182c0c0804101ca05640ab829d0be241641094a1586aa030401c817b030214547dd8f7303c6173414680111525264e1848047007218dc4ed8a6b13ae3eec4c949d78902120c7b4499388fe40445298a430a1a069426390c114ae153416d86d50dde264c52d430986aa011c01c847f0612276c80883eb07d2294c526836514bd0c261aa860b0c2a285418485a707d2275c560821904562aa48108adc93af0b1c1f4861103022b7410f8aa9219e3eec14e45a786aa00e42e68a028613285431b84cb06aa00e423f84a30b4e40444eb830915d600fc17386a70d4219ac33f8a3b15720b1c5688ec503ce3eec5464a3b8912132c10c822b0a062a8456885931f45275e23f9011088e0f8c4eb8af092b300c40288f40861310b42518637099611f4240847f09060d044b3895914760c24027848715ea27141d59048947710b42438aab161d1abe32286ae942b0d5401c8a15167611fc80883eb07d22bac1af8af8944f00c40288fd8914f229c85a88a8914f104c21088a69447120423f859f07f2260a50ac637099640ea4ebcb3306ca2c5a2d3c9e513dd128e1f58355808e00e431b89d714220d5451d84a30996288c5138a21007e0b9c350867f0d4e19ac26c8a130b4e152c8448a151e6e3b142c981e71e422872513c47f20220f945574a23861e288c51085ef89b63b922d3c47f2022289c16c84cb0342284c34f86d50a1a422450a44a3947e169c23f803913ae0d5451d9011144e0b6431b80471422132c0d08a130bde128c3748a2f1327165c2b586d78b9203e22f7c47f0072275c1aa8a3b2022289c283850d0bee28521aac03913ae11fc24183550c6e264c0238a11034217bc31b84cb15ce284c51f85a705b21b5c33f8545166e13fa7b2c47f090601f41ad4ae78a12142c51390d11429264e5738a2e8bdf17bc51583db07be28cc1be8a208bdf00e44eb863708fa11fc2f78a2107ca28cc4bf8a27085a15144c68487145d25fe23f84831e1d17be23f848306ce0d567878a26808f0d5486181d1008d169e240847f0a9a153c51590ad142d011e31b902f06aa011c30586150b4e28fc50c8599098e010c23f84831e1e289c16c8ffd147614242f7815d013a01ec50a81a512fe0d9c510497f89c60f641758a2b061e3d922f7ca3b147e1844305847f090628742f785cf12fe0d144c9502f808e0d540ac8043030a05ec0e8809d003e047c07249e1863e0c5457a4355808e00e431b89d70b9a282c4f08355039a27721aac4ef098a0f744fd82db07ce0fa44f789ff141e427c2cb90af06aa1b7c377908486ab13bc0d184c506a9278631b85cd141613141ee89fb05b6279c0e589dd034613bc1f48a0f0b3242bc1f389ef21421b7c1aac6d506aa14244f090d113ed252628486d48b9b27941f389ee86ab0694262902e808f18443058355208e42fc8238355007225240e880471406282c2e68ffb141d011e0c2861503960974305817b1f0612a4169804721012526823804706aa00e431b860b0c2a3b7c0e885a720e22d6c560859903962b040c2861504ba29fc4a4824515521c36060870d1f0541c630a804703a206148388f830952138c0e5825d2102282c1be89eea10318440c08157057e196c771801f04220a7a838c17b03a2182c169504786aa00e423f848313ae28ec5198f0f06d6289a59dc3eb13dd2abe519835f144d0d5601c90a71ffa275a01cc039214a0dec1aa4a8989de13b45b14355807228ec1aa8a6708fe120c1a984a71f050d5601c8637208e2a241bd8a3b205a2abc1aa8b3aa05b120424184ef09da40b2557c47f0906068426590d120e24204557850706a542068689071006e132c8494e9f803e0392557c2db0ce21b5474f85530a9a09fc55790cf16cd1be602886f8952705940724a89807243448238a1521a22a4c1c1838115220f9c544507183ee07a45495047a14a00e2810c55b0b5a3c820ddc1f30472) (q (ReplayFast.packedGroup 6 0x6d406740b78ada02e40ec8047071a0cb416a86ed0d4e1934241848105063d8424e84e10d4219fc01780cd079a29fc251849f027e430c05b44a3817207642b6832d000617a451b8f22893b125c7a981b582162d8a083cae1017207642b68047020e04240e881b4820f0e342b6832d0172076402384971ea608d411d81b5058e127a077c2d50dda1a7c359867d065a08a48338f53020e03ba1e6c497019e05040de80b685070e3416a856d0dda1a8433f832d0172076402380cb0006061423e848102f6120c5b18119067a042c45888af116a104c1d484fe83b3120424189048173132c240847f093a0d5405c85a705c63c4c1f183e10b2a2b845b1838d044e198205cc49d007202dc1aa856d0062132c0d0800305b6139c570854d017229dc1e686d50cc606e411c81d909620a0a1e6c5071eca0f3458340b989ce2b842a682db093a0d5401c80b70082132c0d0856d00061844305848108fe120c7b084a3202229e405c86d50a0e1434536807b03ca13ac33486a50dda0e341f384db0a66027415d85f089d715b401884cb037240c411c8595051a127a05cc039016e15b401884cb0cc61a7c0dc86ed04660e340da84db01720c3c7cc44a389ce2b842a682db093a00e405b84cb0342000c54184eb0daa1b7c25144eb8a0e14247b28a7889cf0b6c24e835509ce0fac1c644e7893a15b426580030902120c19686ed06121a8433f84a31ec241d458944a38ada132c001907515050e3624084830719127624e8b6281df154c10283cb01de160435e4497816a02cc24b85a70aca165224fc4810906173224ec56d0062132c2408483066a042c7f885952182169c24e80b5036a0b1c7f682370b9912762658231202a002481f4497890211fc05880b507ae169a244c5e70a5910be0ab865a879b14342fb8a8a84e700ec85541d9844e08cc2ca81b5049a3b520d3c0b51fcd01c633e81a70daa081c2839096800713bc276856d079a13b427784e700e216540018a771e36003c0ec8229044a2b8476f89d683b3139c27784ed000629dc0388595079a00e40238355016e275c10f81d8800713bc27680710b2a09cc0da8a89066a0f340e689d7044a089c1aa800315c240b41f48b5f07d60df42174273879a086410d84a280e32a2419a84ed09de139c0c2860b08fa12040bd861508fe120c03881b5023e16b408784eb0b3e22e4570855b04e63d8419e83e5204a2d7a139c1850c2a29dc12e8f1b00360842038c3cd09da13bc24b807115c208f40e889d680e32a2424b84ef09da43042d380b502160f34273855b00e208dc4eb90c3005e02dc09f80cf039a191c53b863b060d01c627784ed2182169c24b80b51512042c017849d093e139c240848304e63d8478d8307091229cc027801b0c7e02dc318821300e20a34536448989de13b486085a7016a2a24085802f093a127c273848109063d8478d830714e6013c00d863f0c62084c1468a6d00ea25fc244449795120cd427684ef092e139c01c804706aa000c05b89d7205a00c432e8ae11da2093453b865f0cd23b140fa81d88cbf127435286ed07d610ba32ec04713ae13bc27683cd09ce08e414145958902120c32e44eb879a08cc11a84a2879b13b427783cd16c5128e02389d6879b13bc27683cd09d62b821e6c4ed09de125c273848108fe0f342d383e307be1564509842f07ae0ca4058801b1ea63c6c08589b8879b13b42778595079a197c25143cd8b2a0f3427684ef09ce15b435b89d7008e073405a802f14ee034c18388c38c76191a35bc4ef09da15b419a8497006206e4334864b0c8601a400484a30076034a2cac4ed09de125c21783290b2a0fa450980b51ea6197e085856c8b9b2b347b08a728b2b10bc1e1849707de032c023866113ad0f3627784ed0cbe169c0da85cd008e275c1aa8039016e2d8c24b849b0cc210bc4bf848907d62b842ca86ef0dee1acc33581b9000a0f3421683e716bd198601f83292071197e2e6804713ae0d5427784ed036a2d8c2cf849709360f8c1f08ae1085e00fc48145cd89de13b40da8b630b3e185430585ad030a12040bd847f0906032c086811b0ebe173405a80b30b4e3c4c32eca9f1ec229ba2e6c18502f6032c08d84ed09de2d8c0da810d0c2a182c2d6859f08fa234424088c9082211fc46684970936120c7a9842f118611242448b5f1e1e0f9405b8ae1006a400480145a78902120c53d8f611615165624b849b20a90c1e2408483060e3c6c187804f00d115b6240848313723d844d544eb8ace13b4277860b0c2a16947fa8b6285070d5401c80b7046606d40ec8273839e29da0ecc0410902120c7b08f1b14e6006482641b58902120c55b8f6114e102e623f9011000600341848fbb0c6e011c57084c70902120c0da8f61149e2c1c54f8a8b1372068416c854f0a1a02e20dac4c7148229e45378a6d03420b642a7850d135602e6330866b2061000e006830906aa011c01c863708fe139c24f849d092e13bc27689d715c202dc8088489000629dc5378f1b009e00644d580312062198c33486a5017229b403a8631017629ec1f082e7085d02e60208611030214540f28ee302ae0a6a001c6370902120c7b08fbb09da2a7c113847f2022122424d8499151601d41638acd0502079c0ed80030ce2198c36840b78902120c854400d807218dc240848304e613bc27690a90c6e) (ReplayFast.packedGroup 6 0x16c0c443a9875e0ecc1d88886871b071412e438b8716330c10f8c9e871708dc1108d2a87130e2c1c6838906362f321c6c38d07170c9c1c5438d87122f220b9c0b302e50e2e199831d1ce90e26192831117a90e0e2af821286931d4c3aa84c0848307fc12043078a3e021c233835885e714f426042d78c1e0e6a141c19705a507660c78148836b0f645a140d5807608f446040b1847a08a45224065862a3dc202ac05500ca02c44ff83e516860db458d90a507062d2a058c05507be02c406a83e51665035605b83f900aa0194058848102f6060424183e507d6280c0b080d5036a0e8c47541b59406120424180930746246a06ac47d090211fc241897113020d1458f80bba14a0dec5ab40b1816e019402a847d090205ec0c0847f088e02c41fc83eb02c202ec22b8451130102ee23e848108fe23b422488ee8163111c032805507be05ec0c089fb0072032c0b080cb0282061423e817b08fe046414189c080cb015405b8fe505da0cfa02ac0b708fe120c4f081b500ca00e4184805513fe2d2c1b380a39e1e2c6a02ac05500ca0d541f181b5008e02c405b89e105ae03545228a5701460fe42a980bb20c10356264803f05ce1a7c35386b30c8a41044e089ad07f23fa2058c4c9016e278416b81d9124a3fac37286a5014600fc17340a38dda26a202ac06506aa02dc4f08309008e00e40da80551da2093405180d50992000c4ed89e7007e167c05840d5816e27840da806506120d5402a8ed1049a25fc06a82ef958a07361b38ab881ab02dc0da80650072011c1aa89e106120f8c02a8ed1049a25fc05186150c1616b406a8a5714a6288c21683e914bd03562cf84c9000600fc058c9691fb9028e4ff8b4b12fe0d9c58d4065836a02dc4f084c9007a0b9c353866b0c9a032c02a82ed067a0194051844707de120423f82e31e2602c44e28aa502122afc0e68a5b044a06e2058c47f0ab212041eb80b105c63c4c23e810d021626bc4d681cd1352089406a84971265028e03280a307b62d0c08589c881470194065817b030a046405b82ed067a06d44f084c9007a0b9c350867f0d4e191434f86a908fa1204177810b13820fe4051896085df1aa401e84c9016e0eb44e240a385da000c30a8fcb082a13fc1d482f280cb032c0bd8185023202dc176833d036a2784264803d05ce1a9c322864d0d3e0154305847d0902185423f8483116222cc45788b50e9a0bbc183838900ca02c405a80b3165e2a8c7e4855b20e616b2032c2ef05ae033c0518631031e049c1a4838b00ca27121c5c47307fe0fe44cf86cb08650e26065817b030a046423e88b5090622bc01e82e70d4e19141ed89c900cb0eac03243078196120423f8447089a0fbc067855901620f5a0dac0b713c20bb40c2847d090205ec23f8af5036a032c4da833d0232042c45888b3116a0fe47e48af10aee0f6c45d844b15f10bde05a8fee83b33bcc05b41b595ea02dc4f082ed06aa0f8c57883f907d22be419e847d0902121c4b041a58ab615e20b9c03b1dce06e2083c2310371015653e80b7063e069402a8a75036a1204241803906aa27741f0897f14f629e41fc838712ad01560d280b7063e000c305861509920c1c02a835502e629ec1ee83e314fe1694083848a82e70fe4173869f0d520e3202ac3070992069405b831f133a0b5c001847d090211cc24182e70d3e1a9c35186a10d521acc32686e90d8a19fc1c58a7f093e076453d83f907960f243f9895712c20bdc2a885b70146015424e831f019e10a42ce8127031e05cc1c486dc83b3120423f82e31e260f6c0ec449f890211fc05a80b314f642b4537449d834a02dc18f800308fa1204241892509fe12744ab83a912c11276305847d0c2a0fe47998a7b07b616921c5c307016e0c7c26482e70d3e1aa4001838b071b0bdc02989aa8717111c18380b7063e132417386a70c9a032c17281a508fa120423f83f914f60b8c7898a6f07ea02cc1c5838d092e3d4c11290c31481125e20a83cd819a24d21c6c0b3019e042c4d5438b888e032c23e817b030227740b0814111ca105406741a5816e0bb40d28336860f00f401f804714810766537901b150906960d28a79016e182c30a830703b229fa183c1a506be29e20ecc3e50b4a041c1ec81d91dd9069605b82d705da000c8688a6d034a25fc4ee8039060e429454184c50a160cdc1f283d9150a29ec05a83f90a9a3f7c1e5430794fe25fc1bc89dc8507042c44941b5816e0c7c065860b08fa12040bd81810c2a11fc1418a7f036a29e44bf89dd02c2050447088e511c6104c225896d11d215dc2d24283816e0c7c30584810c2a0f942d2810712ca0f640ecc3f914f506d605b831f133a032c240817b030229fc0ec8a85036a0f7c4ee816114f605041fc88e083b30c7c30586150ace165c2d2838a836b25fc53c83e506be29fa083ca850b2e29f205cc02f206d02de05b84c9071a130c05c90d303b102de05c81d9016e03be02584e30a6902de2b680b903b2011c017848109060e3416a86ed0d4e19341418f61016e169c08384e107b62d8c53f810b079902de1c682d50ada1bb435186e9017207640238497036a165405b8ae1203603ba05bc283071a0b542b686ed0d4e191432680b903b2011c24b802f16c6042c06780b709620c1a0dac38d05aa15b437686a70c9a02e40ec8047092e00bc083855b016e)))) (q (q (ReplayFast.packedGroup 6 0x2e3c506804507b22d641bb835f16ca2ca4808807d079e2daa5c7c379171d2e362a28b65171a2e3e1ec8b58971b0d7c7818b2896d711e423a80971f2a26125afc07700fa0e6a59dc10b084d2cde23d8479200d2c5e23b8479016a0f2234fc69f13a12c4e5898b1716512c4e5898b0306be2cda58bcb3b162e283259dcb1316060de459bc3e716b12c5e5898b0300fa2c5c0ac8b5906ee2d9426d90110a260f8424f852a962f2c4c581804901392c4e1ae8b2906ea0dc4506900d16b11a7e1988b4c868f13bc028869f068e19b47d84b0f924240cc1cd4b0b8b121862583c08721052b9e7f1848e91833af40e448af95ce22bc4604ae797262e3418a8b8e881b16342064ad18abe083a2b0c4d51d7d15762b0855d0c312afe2ab85550c31161655f81888b0716142c184c0959b09d47ba4aaf8b0e1692381c587028f0be43818183073901b6075841b028d01ae17c833e800301b4000806a955718ac2464aa389ee186254ac62b09252a2677887011dd529c6234819e85ef015431b40d7833a092a068c4d705ed001606b800501a106ce0d08051203206ca18dc31b1c2e0c4471049f3805e3fda06ac4d501a9154e26685529177146454448b989ae29c2290c52113e50f462c583d08803099c20048b18b1622e224bc033092d1b3601886cc8dcb16fc45846dd8b1622ea15dc2bb1e8d1b2e36586dd0dc92a4e54a837315252a860fb8d0c953f3a2c64183691d4d279654189e495270d841bd8c6095072a4c5414a539ae6294c6454a95952a0d8c1ba8e82952b31a41ae8c7a952707e40f781f517e92a0e5418bfb03d6305a541c1f7150525764ae8570951b183c309840f02fa110253cca7903ce07cc60c4a8b807e402253eca7b06460cc45d74a41948229f2544c4f50a812a166a08c4903d23662541c1f103f2343a536ca8314d929065208d1503e23012541c1f103ee2e1253ecdb1190e07a46b64a7b97660ccc7164a799a2207b45fe4a7798aa351c0f48d9e94eb136c4754a07940e135c01f893c94e7132c75d4a71899e13246b94a6f8996134426b8e9294db2dac0f58b6894a707a46d94a4f96ea42545ca4a4380a228da520c1eb1eed28ee64f81091a7528de0188e290371027e1c7809e944733cc0848e12942b356c6d481e71c91284e0f38e6093f700ec5c049f3899e048218dc325063638324f7cc5903ee352a4f2cc5b1b4607a46a6494b802a008404e48ab929622aa4f0c4db06812776451841f12312246049891e8d6f239421088908a93236c21086b689fb13f42a449d793ae0dc41af8e3e93af394c1ae8e4493730b7c16e833892971084211894a8e1f13640d24699858215fc13281ff0e261a3434c816d890e05b414445ed88c617b2349c1ff0e1e1a4c275405780ae070a326c64d0dcd254e1598952874f0e9c4bd4993999636dc1128d348c2f185c4c98f6b039126ae80e80689103041444040c381860fb2463c701219e0fba031c2fd00c522ce3078613116520f641e89ab118e233a4d5c42108362612463c413118d268e279830c933f156c108499380ba2592462c4a51325007600e8019001e07140798062912f225c462499d933e26744d184130fe9267e4cf882c934710744ce499f903210443ff499d9022105c3fd4993894e15024b2c60f0c2e18244b2496d8ab63c8a03cc07900ee0622147c0c7051e08324b4c51903c5193e0ff864e8107020c0c449659e9207224acc2e305ba0fb24abcce106be339a494cf7f1dae1752492c2e31fae209a490c5191ee5246e25884b70a8116de14c85b705350f461e8840a920b01040724903835606bc12c48ed8a3217da34bc4eb055a049434b48eb8a1e14ba474c0311c5213fa179c53f05e518ee72b863b1c91238600b80230139234617182df080d1cfe39e873f098123363cc879b09811e563c987950981232611d8d6e9183358c18b8d5891770f4479548b987a2101a459c44502fa103a32cc5b3024e174c32c81489163119c798425f851a3dca080c10104bd1abe30486130b4915f63578066880303a42434111819a04420a3c57d080104460c58147022122be19683211aa102f605e810291271064490487b9c1e312461d8367187d21c601884ff0642014c714486382ee3b8236ec6dd0d951d4e0638752907b26544698415131520ee43888631076099441e486384ce09a4431487190e221a4131884690eb356c60583691ad51fce21088448eab21ec1d188868ea70a3c109474d8c3615a42d147118afe03a438846ed801e403a372c8a10826227a36ec4210836247a365c8a312521054490465d8082197235ec02f17191ade20e889c8d4b057404d46a1817a0392330c46f0135197e2cc8eb88cbb055c82e80e48c8f31441b38c4c8c7b18f46a9836f17f918f61c08367180118ee1b48c5a8b9b1a142e646119d2e3ac41b48c8e8b9b1bec2d145b78106078a2d3c2d50c79038623c80e08b3b131c82a4595899219822b6c4c520e9154e11d8ef48aa308c481f41078076041a244c4d9091101962648064871b13bc80f40a7858a029a07ec0fd071913fe018908689db00fc83744eb855a3f42273c2d50dd9128e065902e893f11fc76c449d808a38aa24bc4d31fed122e2c78fa68893119422444878afe0922224c3cf085910ce1d08874885b04cc2204429846208d45cb43cb9ce62f4c1888bca8757) (q (ReplayFast.packedGroup 6 0xf2404b85970d861afc35983c700960fc44fc86ed00923bdc12686cf09320bf417c82fb06ae13042e18f05087a02fc042802889331b5c784843d087e18340be840a80970f2404b86c30d7e1aa459b86c10de21b24335859705ba001c1f08499140227544d089f12036269c4f189d906be06bc2b2804b13ea0bac28984c105fe0bec36b449985ba0114772833f093209341ea83d3079e1b5c17e82f316be00a236bc47b08f211d44ba8aab12e1093623d84772022093424686090c562b9c4bc449988f611dc1ab82f9079e20121abc47908ea203c5558816812f0b7400383c908f211d45a089fd13860114772833f09320d7c58c901100fa0d5c1ea83cf05fa00a44078f17012d12661f88b2d078e1ae43358ffd14b21b3411c86e115ad0666035824b079212640cc86d70d860de45a046d783320f2436486450dae0f841bc89c714622d04057871883330f2422383e707b2130c05781990d861afc36486b30c8a0f1c5148719821600020ccca2d165a15341e386b30dde06640e88abc8ddb1aa43598b37078e2c2224cc06b04960f2424c83e707c21b5e1bc86c68d9f1444289843c8d8f2d0459886c30d5f2dac1e3449980d6092c1e48379098618d43618b4114b228b41ec89a709322cb231ac6bf0d921acc33583c70c6a0f6451889a714b918d651489a714a9130e4e189c70d860f6435f8a3d137d118628984c088bb2d244e783c900d611e423a8597084a092c35f86b3078e2ce4364866b07c228e4322802f0216269c532806900a2072c540424b80d6092c22e83c9098e118438c8033139d11861b88b39098e2d541ee8a39007a26ec5a4445d8792001c1ae8f03098e11744dd8b1888bb00fc01e8a511f062892125c3410495093623d847708f211d44c082f912ed092e57f806b049609347fe89ec849b001c23b8475049a11744b3836301260de457488e515ee144c233853288bb1174289836315d11176126853308da11dc049837911c6118457b424d88ee11d4489891506c60de45748af70a261184299424b95fe01ac1e48007149626cc12584ff0d9a08e411e8ac9143e1b844f681e921122a1a125caf30cd21b1c36183c8833308d42ce4007800e01ac06acb450662272a035c32f0666270a003c00709c6129c1e480d508ba093403583610332092c5288f0708ca0d8424e8a5084971174126819906c2092c3668635047a130c24e815902ba286a261c3e71449092e126854506c2117402284c30cca19fc282859713be2c620ccc36106ee01144ef8b1c80d7270c06a83c90b2e001c126854508ba129423d847908ea06644b5898500d625ea0ccc04508f21b3c19f86d70d5e092c31581790332169404b86ed0b0e01f47fc46d788f611e44be806b13151b3e4b1896f0c562aba126c4e309b6299425484c31692165c36186c90d8a19ac37182731472273c01890312096140c5568ac309de3b541268a8088bb136c271845d14ca0dec4ec445d88ba136c50486cf0d660f1c4fc83d906ee2802367c47908ea1afc84589fc88bb136c1bd837916aa1174591823d07ce28e222ec37b09b60de45aa86630d660f641e38b3881ab001c26d8b5d01aa0dec50241bb87ce28d206ac00709c6298426d8b5d094e0f240dd813b06ee0d845a88b21200a05640ae8b35146a2b7c2e780d48377001c02284db16ba027403e83611641001e1e4893d08ba001c57f837b13da129c1b08ae9200a2bbc03e83c70d661bbc53484e50086025a003c9d109ba2bec525800713da3bf40dd8ac8893328f43314007800e1a94564400789ba292c11c89b309ba292c57d89d1094e130c23d84770d9a198c33286b10d6619fc3678ae9000e0ee42808499069601d42fb8a86800f2bec26e8a4b0d9a198c35884a7098611ec23b8a37000e17dc581834a837706ec33486c70dad1b3e25390050d9d1b5e3618af28d9f0f1c57746c388f211d4845457186ee2bfa22ec93d15f624f457983c913a211e423a8597084a1b0c36086cf0de224f457b835f15d20ddc57f837913da1374525807d0792130c23b84750ae21b5c22e45718276116c04e8571008208f450f4acf80fa010404c49df80fa026249ec3c9162e24f44ef837113d30dcc5aa49df93a2130c26e837114ba00fc5a089bb88f211d42cb89df05cd269e11e86cc927b0dd449e83c913a2130c4dd871900660dcc4d384dd139d26ee49e89bb094e27a426e8a55200a0d7452849e9888e129c1b9835d1625277e85c84249377276426e8373141124f658b83c913a206c4272837501f20d742f584c3007e1c644dd893d13f227a421b8239160e277c0f38a06927b130c01f8719094e40145698239127a26fa4ddc03f159e08e44dd893d927a1b3258bc3c913962c5c1b88b50962f130c4e880330e322cd423c847507ba28d417386a30d8a2cec5a2471985ce1c641e34b1396aa2824592900516712c0e2868a8694d305640ae8a1f0aa62b221e3c54d08ee11e41e34a3d8a9a11dc23c86b3078d27464e88a0d95e60cc44d949d1864e0c8c4e1469f86e62d221e4c69f162628f423b847913a22c0c01e837506e20dcc1ae8a0d16b22d945948513200a2cf405a83c90d6a1a8c17384d71ffa29a24e8c9d1162628f45b08b3d169a109e23c84750216109c58b8b6b8d661afa5b0cb61094e136c5b2837b06ee0d845068b59200a2ca25b0cb61171a) (ReplayFast.packedGroup 6 0xc0e24a806b08ee11d4181862913210c0e181849508ee11d44c6852512450c0e0a583030dfe1bac24a860108ee17e423a84fd13190c0e00385670bfe17e42d1832f0b410b2626f8340833318bc035414b80d618bc035814b0c1211dc23a898f0e06170a0a5c47708f211d44c0862b1305051e035862f08ea052c23b806b0c0e1824003855908f226040a381988297001c2ac806b0c0a052c7eb8441085a05d40be848f000e15d42ad860708f211d41e8898911de24dc4a7845b05662a9c56d81ff12820b2412d414b80d6001c25b84470bba117c1f483e508ca15cc0a586dd012e05ae00385dd02d611d41d985c511ca0f3445a416b87aa001a0a5c5fd02de05ac23c8475131223bc49b898705663ce438586571122052a16bc3970d5e0e6a0ccc4c3073901ae0038495079201ac0cc85590aaa0c0c28282f906220b5c2054311800e11dc23a896707ca2742181c007033215641e48473157e0e3c34f4199862200ac1888303033201ac1e4849508ea10dc34f82f912d60ee443943118792066418c806b092a001c239847506220f3c1f2869f05f2103a18cc2e305c20b7c1ab431185e60214188824d09820d341cd83190c31066603583c9092a001c23b847507b60f9434f82f913a2259a035c3c9092a11dc23a806b028e0662181c00709be27420ccc3c9000e06642ac869e833311dc24a847500d6207c40e83c903320bcc1ce81830606001c34f840d07be012c17e4199800e11dc23a84df03322c52181c49508ea11dc035881d103e0f24003802b060614141cb855905e50c0e23a806b092a11dc1e4814785f2170a035c3c900d60f3c21f406b87921254035817f07263e94181406b869a0f24003814700d6183430785570b7e0e7417c8427002a12b417585330639109e17080070982012c26f831c80d70f2403582f9073a0f3c546406b88e6001c1e4806b028e0d3417084390982137c2134439802a12b4175842680d71564220817d00d62afa213c3c9000e11cc1e7844102fa01ac55f842709b20bf2213c3c9073a0be40a3834d05c2125423a84c1081f27443fc43d589b214aa1e3c47508f20f1a1e9c27105050f2624a847908ea26141e3c3b910f90ece0038a3906e60f9450f43518272171c14d434f84f6066c16943198c1a100c3574303830611cc30c834f05be0c0c1c882f908ea0c64015824c869f103c21d839686331fe41d9873285fb0bf418c431d88e60bf430c8439063327a457b42fd86e215c20a3c53f06060e72025c2e109b21182015c00709b2137c17e8b2506ba2bfa003c5650056012c003802b0aca181c0a342fd86c20dcc574414788be3ecc0bb848e812f18243038146810b12c425a83030621001e23d8479000e25cc1dc8876800f02140158565000e117c5388959091a3e542478fa102ea05e41a686731e0a0e7423c809707660ee44b188131e85025e23c888310fe2124291845b16a9021601585650c12012e22f848c80570c64042802b0aca001c23c847505ba012c04b82f905fa203c1ea83d305d200a4179834f01520e6a04bc2dd08f211d41e7880f07aa0f4c17483d905e611741ce834f012d012e042802b0aca012c00382dd061e11e423a8b45067e272c59a842705f20bf417d8a35101e09341f38049087e11041a78134837718241cb408580561594025800708f611e423a8971100e202418c8085061e0f3c174824b05fe09345a289cb166a10f421381ba810b0c6423d84751012201c23c897100560c3c2b2804b000e0f3c174824b06020bfc1268b4513962cd42138a3507ce11040428135826a00a218cc3410055092e1e788b11f861024306858d02fa03fc26083510889035606a8319066226da06acb0d063a270a015c47508f600ac4ad804b01a900ae2b2802b079e092a188c2f3072e0e741a68183081a13020ccc19915e60c44586419986320c8c572402b88f211d4015819885af05f40c182d7088900ae2b2869f0056184c307838f1fc2102a015c69f06060b7c2b280070d72060c1cd802b0872093400a82eb07d900ae2b286b903060e6c1a780fb0d3e0c1416f804b000e0f2459a8b45078e1ad4351802b13960cc435f402b80960f2423a863515f61fe426982e7005600a235fc47501ee22d477b8ee508922394439808f13fa275408589a08b8b171450646b98d3e0c0c16f8565000e11d4205860d0b161abc1cd834d0982005417586350ff11abe0bf839108891a7e20484070306184c1ce4635809618d22b2c4950ac918d65a2832315f5170e2e189668b8b0c8c34f45c3876622122b2c47508ee22141dc898c8a0b0e5c1cc86130987060c207449990520ee4399445d872e0e643078f9a887f10f421f860f1f39109609c8f7886af22cc1cb424d8b861714260424b88f211d40ccc96107622612035c613071e103a025c3c900960dcc0cc824b00d60ddc126424b88f211d45798aef065e165c357842480d70664035804b07920d841258b2d16320f9c51683c70d661bbc2a9837b15ae27f40ae849c84970f242cb824b009509365a0832f0d8d066602583c90332165c197824b8a8a131c36186c50dc614120ccc04b06e62bcc1bb83d91681012e035824b08ba06641e4804b088e0f9c1ec824d0d861afc35983c713f2130c7fe8634849b27f45168b2d078e1ae4261866b134e3ff452c4097815600a2025c2dd000e))) (q (ReplayFast.packedGroup 6 0x654393808f0ed5034e16e82df05c2383462f8d511b4a39bc677810d006e07a406986751e4d175617182dd0baa369c6318d5503d21e222eac2e105c60c8c2ea85dd98060da46b345d5895612e41718a070baa307c29681eb18fd175625584b905c6281c0f481f70a5a36b22cac4bd09560b74171857908e61efc2ea83f91bb634a42ca8dec8bab0b7416f8dd91a4a16546f345c586d230c22e1c1f71a8d168e0ad80e48b43162412c458f82620a5a2bad0530ded15ce11c82371a0115c63198e128acb1794299455985c20b8c2388425057d150e54f85431cfa0db4632454386ca0dfc63a44f185ba0b7c1e589b90e5e26e43fe83c1092a1fea246c4ab002e14d221ac60d0c0a16a202bc4f100ad0fee1fd84348897112c24687828a5708fc10a45238842105440584731005147e07482c30ca63eba287c2e105c61f8421287f68a0f14942ea450589d2025227ec4bd09560b74171857907d913a60cb82bd1e891236246882e8987009c16e801705c603941f7448d889a209a23acd711a5a087469e444b8896114c22c881e88971de4225877488e7161c468446585be0b8c07b840888c3067454a445f8aee256222ec17d02ee058a224c2391a55110613a8f8e887f18f443a443989b214ba21bcd5d1c3608c467a442d99d6353411e8e6c884f109c11c8214884f109c65282231925109e110823b1a65103e2078423083a22a2207c93508422292206c26f1ea9102e28785110c310e8626b83a087ab08cc1158e6287a7162431243cf82b23e521e6c4a720790f2611882fe878f184c30485ac876729bc45c8d5b098a35621d0c03f0da50e4e49d83b710cd0e3e32f8eb686af18b40a3434d8c5241ea18ec67f01650c660ab890486233fec2d5430386e60d8474042819942088469741db8fe6221a005c2810016076a17fc4d72075025e2a7821d012d04062c7810085fb066c7c742d789de413a164c05120150a261f48cbc850f13ec0e78ef10391021e043851f03c5092e2a68560848f023c002423f844e08e411e8cba842b085411282371bad0856676821f1991081e2c48acc840b03a431c840083cb18b41a741e183be02a458741c387ca058a0ccc55f042905c626a908c814b029446783a5117d02961d180a482db17ec144416b8b8217ca015c2a70055052e31683d2826704cc372846702c62b3c0b2408383be01fc041414784e216242d640bd817a062209bc4bb095a14ca09acc0b03ce309a094c1f917f103b61bd837318c903567e2892d0a52266a05dc58904b502ce2778500812f13bc12285030dbe19b433e81c300120812035c06b14be03bc04b8af8810b230c034406b8c6e01ac04289c9016e132c19980b307721be2042c637099602144bf8b1f00d611f424180bb061e02cc1c383b5123902ee042809715f225fc58f85ef06c22d5a059c06b00061404373866b09fe272204bc08508fe120c787835d163d021650180bb06c62c7a035c06b163e02141ae8af880d701ac8688a9103d6025c8348b56810b02145a18331139102160358481090602145ab81f509a22b744e480b316223d8453f805107d628cc2a882c7158102ce035808516ae07dc501897f163e0e1c05983eb146502ce4e483df16662d0c0658185090205ec241810b07f2046445e408580d6021450181e903e62a4456e85150911021603583eb008a02140bd818115ba058c0f3809d00f62a42042c06b00e3179c07c406b96b601ac54881eb03d22d5c5018071047a089c1198aa9158227245a18331001901c6548847f20222c7c28682d916b6021426a81a1139200c4094406b96b6434458f80b301aa01c450181f700e62d5c28a823d007601ac04284d5034240a48688b1f05b219f431880ed03c229fc02889c881db09fc1468207155101c65ad80d5047a01ac05990d1163e0b6404284d500f604d4554813701da01c209bc23d00761354814413580f608f401d90d1163e0b6404284d503420a340f28507025303b436a902881db000c31b40d5816628cc01c8a0300f610ba059cadd03e607d45018fbb16ad025e0f581e716a62d5a035c0b5016601aa042c54f0a9a01ae55490c1166500ae13281ff0afe16d430d856900561a0437d8705048208fc3a685a10ba21314035869509d60a24143816f025207ac34c854309d200ec76286690cca192c33f80cf08461402035c5690b6a186c0ff826500561c142e885d3088e15fc37d85a1098a1a04120874d047e00ec0658689048e100424384ef01ce05c407686990a8601ac0cf88cf04ee3be2035c459083a033c326850080571a14348816c800f1254035802b08f611dc23a89771012201c23c8971010a025c17f824d0602001c1e7834107ca0ba422081370269025e23a802b08f60e844ad408588f611d4015808501aa256a042c475005611ec0358809100e11e44b8847712ee0ce4174824a80d7001c164800709be00ac23d847513a2256a015c085000e136426f84a700d6181c18180970332052c302802b05fa10dc795844907d205aa015c02b010b01ac303830311a2052c04280970332051c3048605000e11d41e78fb305ae05f41a6844109820f94207430388f211d40cc83c71309052e24a847508ee01ac0a5830308f226041308607000e0c444658f2b07c60472188c47508ee09a449c430380d611dc23c8475092a2604181809712cd) (q (ReplayFast.packedGroup 6 0xb84171824a84ff26e43b8424b9d460fe474c40d781ae06ee234859481af035c0dd84170826034425e84ab097212cc0b8827f04960abc3ca427f897a12ac25c84b301261e520ddc1470375035e0a380d703771cc41dc881481c3168c11b827481af06ec070813b028e03442348f1d01ae0acc15a879b027612f4013801703ca09c43a380e5042210642d1813f0495035e25e8027002e20dc0f282710ec61f34072821101ad06ee068817184fe0f140dd40e1828e111c17082e301c205c4408880d031e109423187e3103616d4275861f055a1a5c34880cb0e0a3d442b385d282e3038406882df05c60f4c20881710376092c1a583f917fe08e411b8c7107d22faa1a5cc03047208dc64083e917d9092e01184b905ba0b8c12583f91806318c50381e703c6307a125c02309720b7416f8c5f17fe281c0f381e3183505c620882dd05be0b841718441027e05c412583fd06960ffe73d83f91cdd0ff616f82e105c6357c1fc8d6684970b84171824b07f2359c67c823907d23a92125c2df05c2357c67b823907d23a6a0b8c13f082212f401382dd05be0b84171817107f2092c1f485a3193633bc0f984d7151608ac10882130b8a333a125c3f905ba0b7c1b48d511cf208e40f98037049505c620882dd05be0b8c2ea83e902e23a746b08e7104720d2e0f98a0682e304f40c7847907fa0ffc2ee861f05660ad41b4807305ba0b8c6aa8aed1d1200dc2e581710ac2198c25086b1218e0d2a2eec2dd05c60da46aa8e89047200dc26a895d02e1175609f84bd004e0b7417082e30b4633c464e81f3140e08ac108821319a6171621282711045110613f83c586d20b7416f82e307890f4e16e82df05c20b8c40f842508c61f9c41782ad04fe06ec1b483c59c820fe471e40e1828e0344070882d10220794189c759083226e43fd42898e620f0440a40e181a2051c093828901c106ee16f82e3189e0fe462940e1831e0b7c1708345082a10441e2875f0f6a202c0cd82c50626028407081bb05a50386130826f01c21f6a1e2c1e513721d3a1a2c4bd095612e4259881903ca0d2420f89b90fe90c4e39b81e50e390a26215813b01a2009c16e801705c611c41d1882d0aee0fcc0f280e484ff0b7c17082e31c9a0fe47284147828e11cc16f82e30812060c17088d10c260e7c40581770c0e0e8c770882c828f034416f82e31f9a11944688607081205dc0a3818305c2184c1cf817d0c1a111425e8027051210843ab875104fe1cec0af83e904220c4c3a3427f88ca108416f82e30812060c17088d10c260e7c3a8817d0c1a11143ab857b01ce09fc124868b031e049c05387428513034414488d10af60b7c1718fcd08ca181c2048177028e039c13f82490d16060c1708613073e05f430684450eb2207c40483450ef2062c09380a70f5d0d1625e802705c2057c1f482110f8e0c4e1a28deb1b9a08e4693428991a2181c16f82e310c6102213fc2df05c63f343ec83b90e55051e13082d281a30b7417180d108e6119414481470bd20fca0a3c4bd0956034e16e82e30af20fca068c4bd0956034c2c980d11ea217a42bc40d181a20fa40698147058e12f4013821105ba0b8413f859b078a36e213fc4bd004e08446e4855904ca1f4a0a3c01702b6009c78080e481a70b1c06940d78f06206c06685a281a7034425e8027095612e425982e105c6034c2e280d70422084c212814710320d241e9858904fe066c220427f87d23f542384147897a009c10884ab04fe17a42bc82cd028d09fe16e82e105c609fc18983f91d4a32041b48e8886270b7416f82e11d3631c41b48e7884ff0b7416f82e104fe0c4c1198e1d187a0da4706431385ba0b7c1708d511abe0da45ff427f85ba0b8417183f904fe08cc2ee8d5484ff0b7417082e31c4631041b48e1081af034416f82e301ae0c4c13a83e90ab208cc13f455985be0b8c6f783f91bd1035e2e28819097212cc06984ab097a0d2406b83e90b55035e2ac80d7102115667a884850bd215622e2c46f0b2b12ac25c82dd05c214cc549431385be0b8c2d18275046209fe6dd83f91b7d09d616f82e31a520fe469240d381a212f401384ab097212cc08282891ea2159c2f4857904ea105413f8fd3105e0adc3ca8533042614a4069427f882a0414144831304fe16542d1c2df05c633041fc8cbe8b2b0b8408683c486270c4c06684950ef10c4e17182e1097a009c1098425020a0a247a885e90ace0a8422383130ef2207c417818b0cb218744154313820a0a247a884bd095617a42bc80270422162431585ac8513009c00b85a284eb12f4013827506ae084213ac0d105ba09d46918db91bc608c4144427581a209d43b9815b06ea30ac5f1823117ed09d60828027002e04ec06680e51972098c1ab87d281a7371c6fe8d3104620fa466340d181a2034c0ad827506250f1661583691b790c4e013801701ca11943df4275897a009c00b8313160208441e28417082221a43e382750b123f52189c313078b26e43de431384fe0b7c17083130b8a379213fc2dd05be0b8c6ed83f91bb1034e7a880d1897a009c25585e907d215e42ca821104260a3413882e305c210943e1827f08e61efc16f85d507f20f1406980d11a72326c086811d0e8d034623987bf07f20b7c2fc8c3d17d6043406845f988e61efc16f85f90e8e106450381e903ee03e46d545f98882) (ReplayFast.packedGroup 6 0x1e8c092813b004a00543a080e50496098413887a101d207fc0b682488047029c3d1817103b21d040c5813701961e1422d80230cae1c2c10a87b0826f04ec05387a304960b1c09b424b835e06ac2d087a10f3e098c0ff80cd197107660b885c903b1085630e850683b30794053813b057d05c63d985690f3d029e0d781ad01a61d9c25f84ad0f3e029c7ab829705321edc0ba817f0302181415982d3026e07640f1857902e209ec066874083c706bc0d482151a9d05c60d781ad01a6029c7ab829702ea05fc0c082990c0a0b4c0ec87b7026e1d9c3cf82b302e1076600a82770d4105c625f84ad19da09e42bc41378ece1e7c15981af004a06a400a85690f6609ec3a080e5019a08fc64b40a78f3e06bc0d680d305420ae43c287b70ece06bc0d481ad129604dc2948093014e2a1461a8219181504e609c817080af0c5c0198051048a015c33786ad0c8640d417a41bb85360a5c28e85f6804f04c4069829d0ac6009a0cec4ef0996140a0c9c03d1e3e0b9a0b8c1af035a171c14f414b94da293a0a3c2b70505049e0cd862905720b4a073c61118fa3a141b78c6a81c331341b28c5081af09dc27440d3856e163a053c2c713c9009e302821104da0a0a011c2ad1eb1005e278802705ba005c171802301a611941f780e50046034c23984fd01a60b7c1718fcd097a009c10882bb014e098427440a781ae0b7c17180d3081205dc01188d10c0e124c232861305c2060c1cf81470c1a10f4073857b08e63f34070875f0fb6208c43487ed032604ac0ff82490d16029c3da40e181ae0b7c17180d3081205dc01188d10c0e124c232861305c2060c1cf814708f6183421e80e70af63f3421086230e921d5c3a3874b058616e40ff84870d121b6c29d874281af0b7c17180d3081205dc01188d10c0e124c073846508e63f3425e8027095612e416e84b3002e1d6441687d504ce0fb41f7856701963b4406b882f01ca1f1c15d87e703fe121c343868304820a8c3ca40d780460b8c16e80d308e60fb425e84ab0b9215e2069c02301a6035c0b884611056035c01180d302e211840dd882f0f8e092c0708779029611e425e802705c20b8c0f1861d024e109421e87e7042616c47af87d50b021a4a093c0d70046034c0b88461037620bc30e81e301c21de43e382b305c60b741f685670496052c23c844b103e049c2d98f2d0e161c1434d83fb0db1035e24280d702961044070827f01a609d40a5841100460b74171819d03760fb41f7856701960764226818f0c3e19620ddc02308bd067607080d3004606ec0ce861f03ca15dc49282be8377008c4ac419d8aee052c20880d300460b7417183ef0376067422c81d9937220020ddc14b082226e43fb419d8196159c17082e3084a19dc21e90cf024616c47af81d90ca2195c348870b0ba61f343f88fab0fbd052e07080d300460b7417082e30ee60fb41f7856701961efc0a58811031e05c42bb881b08b2187c1598659101a10943f190cf0d2e3d7c0ff87d282e3034c06b814b85c6008c16e83ed097a12ac0ce8a95092215e2070c0d300460b7417180df07dd034e01180d301c220440a5846d0e3613f20a5c0230985038601184c3004603840a5846d09f90386011871b0625034e07089b901a5038625e84ab097212cc208841f0691034e3fa84150e9d008e07089b901a6008c20887fd07821cba011c0231056008c4dc83b10ff5052e3ac841b1059051e40485230ea1008e235802281c30b7c171840902ee234430382dd1dc20ce4070846508e6051c3a740d381a6008e470802281a711ac011815d1022034c25e84ab09720b7425982df03ca0d2420f83370fe9034e25e84ab02b211bc0694023891a008a068c27d0239008e16e814b004605c425584b90a6603440dd87fb004610643ac83f7133a0d2c0b840d1804605c40dd83f701a2105420889b9133a1d3c1448345069717ac2f0834e868b07f47af87d108e210ac28781ff0f790a2625584b908de14ca13ac2a103c9092e16287ae83c714e43d7417185ba0b7c17181e302e209d41b7828918c5078e16f82e303c6092c1b48c7f07f231ba144c3f918bd09d616e82df05c20b8c1ff417187020d9c0b841e385ba0b7c1718e8707f239da0b8c2df05c20b8c63683f918e5052e16f8336828f1fec21087fe80470b7c01188d105c610240bb86071dc2008c16f88d10c260b84171840903060e7c232847301c2051c0a5882d0746202a0a5c2dd05be108419b87fa828f1d641d1875081c311cc070841f084620b2070c46508e61d6420e875e8047008c2ca82dd05c217ac54940238046038440d40238046052c3b980d103fa172440c84bd09560b7417087bf0af20acc2b48ecb1c960da472c40e1804611a406bc9b91339008e2c9862d01ae206c0a3802302ea03820a3c61d1029008e0a587730b26035c40d87a901a207f4223802309721e3c0f182b5052e2a0c49487e281af11a41a2881081a3051c06b80d10ee6052e23582891021038613c82d281a3034406b81bb02e20d2c1e283fd0882105425e84ab01c20f4c3af40e181a2035c0dd8171069603840f2874681c312f401380e102960842070c27501c208e41f48558888312f425584b9096620bc3e382b10f290ff625e84ab0b26106c209875907a7037c06943c581a2035c0dd846f06971de420984150efe079439d424b85be))))) (q (q (q (ReplayFast.packedGroup 6 0x54015819709d204cc01082a300460b1425f84ad097612d413c827704da1c843cb8791119a1cfc3c580a10a7211dc0744021802a00ac0cb813309d2008c16287250f921f04050853908ee04ac2dc827904ee09b44348745014e1ee200ac137004a1c7c0d781ad00563d5c3b78023004200543b2809503aa04e2012c025035e06b40158f570046008400a87210e5a025409140258222008c16284bf035e12b401084bb096a0054050818d026e3c740128125012a05bc103827904ee1e2c3c388cd0e7e07fc54c820482df048c011402582223c7409b81af035a00ac7ab80250352008400a80950f1a02346168bfb04ee03943dd822517cd048e0ea812282db087c6534137835e06b40158f57026d04460b78111035e06b40158f57004607540b687e4822304440b7c7210f260f043cb4111835e06b40158f5702221f940d781ad00563d5c0b6c72d07821fa2088c021002a02540918110827306b40488c16824706bc0d682a91b1e305c04682070e5207fc39241118eee0edc38f40d3806206ca015c023035e12b425d81ad040e05b401587d70222034c3e7852d0f16149415581d51b4504460b6802b040e1db40d484ad004212ec0d680150a5a02543c582b513c900ae015811102461f22088c02b097e06bc01281a9095a008425d81ad002a3b0c2bc862d03ca0a0c16980e502ea0a5c2968095022227944c982630e79048e78e872507821f12015c16d00460b1413b8279024614e430e802b0e4a21a43a280a10afe06440b881390f7616d40c5816f0c061c4c33d868d03f60a14200418b804614e4050819102721eec14587868273008c16281af035a04e414c829703161f020b8c16d02e21da415a878682e306bc0d68170805709dc13c84ad097e15e40d78025035206b400a802b084e03940b8c0d3022100ae0b6827704f212b425f8579024606bc25d81ad02e2034c0f1802b0ad214b43c685251cd9078e01181af035a1fac0ff8d8f03aa1e620b8c1af004a06a400a80e503c615a411f877d0eba033464b41238f921cd401180a1035e06b43ad8831032200ac3f4813901a60a5c410877b024611dc22982b30a3d05b610387390fba05b413b8171106505b60b684bf035e06a425685791d861f2a103c1af035609b40ecc25904ae181c0c7c17705a505c63b0819102da20d401180a1031e1fbc0b8879c831f18840118539058a06bc0d6813905320a5c412818b8b62048c23b871082e31d840b68835004607540fd86790d1210040ff87ca82db06bc01281ab035a005413c862d03ca0a0c16985a10ec21f2c3c080e502ea1f74066829704c60444665414983363d1209bc13702921e34157876e82930a8c1528764826f1e1c3dd82a90ed1044608887870f760aac3e5411182220a9c158878c82231e7415187ee820315dc2d540eb9946086c69840e98b7204ac053c1910c421c42036ce671a92089c6e840238f0a1e7c074806d0f4205243a080eb0f66099c09b8023014e1e8c0ff802b08021edc34382bd0d061d9c066824081d301b43d081490e8203ac3d98267026e029c3d181af035206b43cf81ff005636dc6908d8f0f6e03a40f487ab185a0b3c010801502660252075c06d0f4204dc0d780210356005431682790e4603ac1418767012a02346078c39048a30b2075c06d0f4205243a080eb04c61e7a075c1a904f201b43d080a70f4606bc3cf81ff02da347a036c26d02921d040d781ab02021e9c0758137014e1e8c01281a9035a00542d0825904ae1ecc2bd86130306106c03687b709d21d9c072879f0f0a04940668269192a04440f48cae80db1ecc09b8023014e1e8c2da861b0f6201b40b8878480db05243a08479014e1e8c16087090e0a1aec36c806d0a6e0bb41ce87a4829306bc0d58149081a1e820a4c1490f3d05c630e85250ba105260a4827b03ca029c3d181ff004606bc0d48021097606b400a87850f6205b46998d0b091234c429281f10f6e14145fb416d8f621e1401181af095a008425d81ad002a05b4118818b02e214b424484e91b2602540f48c3683171e140d78021035a07ac29281f7195a1edc60984e90cb505c60d78021035a331c6c881e9085e30d20b6c1af097606b46e48d8d091207ac6e34149826e008c05387a3097e06bc0d481ad0f6609dc3cf81ff04ca37246db8d8d1a3e3c846e381eb0f0904de05387a3026e1e7a011c79f0046029c3d1813785461e12011c79f00461edc2b487b304f21e7c01187b70ad21ecc05387a3035e06a425684bb035616843d081ff0f0a1ec429685251b8e08cc69840238f3e008c3b385670c520af42748f5b0f5603a605387a304f209dc13687b30e821e840ff8eff1f9e1002011c79f01d21d0401187b3027600940d4801504d20334072813702920b1c64b4149835e0b1c11f4137835e06a465c8227192903a601187b30276029c3d181af035200840d581ad002a1e7c13b8f550f421e1413281ff1a3e36340f480951855008e0d781a90f3e008c11e8229019a08d468f827b0e81008e01187b7014e1e8c09d8025002a29c43d680e9088e11343d585bf0d3a04dc3a080e5058e092a09bc56704f616aa074c0230f6e29c43d6818f0ace1e7c05387a3024a06bc0d481ab0292195432886890d2203a413d82070c4a1e842c38eff0f4e1eac3278463046611d2074c6510d221954344879f014e) (q (ReplayFast.packedGroup 6 0xc40328fc6831f18dc05bc3290515019678880b88073190405c400d801a0b1c01c400d801a019404e806b016e26c44d4823707d2269205bc00d00ca027403580b707d22b6452d823706a902de31b8335001a09bc032809d00d60fa41f2835502e2191435384e7149a08dc56540b1813a01ac1f28af4806b0cac1d0400d816201945358ae3046e2d3c01a8ab1147e00e404e806b07ce2c144e9832b001a0e840fa8b66816302c405b40b98062415a05bc065149208f450e809d00d618dc00183e715b22b2c4d88597092e3e5c21840b1816215340328039006a08e411d8a45016e2934269863714b60ca42cb89a9001a125c53386a30b9e431205bc239047609ec50840b180ca02c452b8b3f04722b52058c09d00d60f0c1ed83dd031d01960e8803980ca02dc5638039156608e411d80b08073019423f8483017200e452381bd13ce0dec56290a3157203bc1b48ab4807300e403280b7158e11fc04e806b08fa08f450c815b08e100e603280b7158e18dc263800308fe120401a8a97215a2aec2a682db013a01ac24185c90bd62b140d68a47034208f401c89e712be3c3c2b58ab912921bba0d6c065035a2ad404e806b0bd62b1405c81bd0702279a0d6c065016e2b1c0d6823d01de291a0d6c09d039a01aa05cc0b700ca2b1c04e806b017217ac0d68a4709ca08f40e6c3e7143106b604e806b0bd62b1425384e3156a11fc2418353039902e6253809d00d602e426e84e3035a0574032847f09060d4c43d41ad88fe0274035847d08e102e603280b7158e02740358a47047a28640ad80b907ce139205bc065006a2a5c04e806b030a185423f84830ab60bdc0df825d1da2084400f80b7055217a40d684a709be13641ad82ef156906b630586150b5a069205bc065006a2a5c2ad8615030a0bdc0df825d04fd00d603280350446088410f804f035902c60238a46809f027403583e906a900d604e806b016e08a401a8ae3136200bc31b82f700a22b64144833500d2191435384e707ca2b2a01ac0b7016218dc032809d00d608a456383db157608945238187030a05ec0c08055006a2adc14b8584806b019486189e7006a1384032809d00d617a40658187030a182c23e848102f6060430a8483023616142d6857907ca225c2588ab5061e0c3426482e7135e0a1c02790450d4d02c605b8225019607f404e806b0c6e074405882f704b226a4028833502e2191435384e707ca293214bc31f0531047e42188410826211a05bc1fd016e047c1aa427b813a0f9c03541ad958e0744535411f813a01ac1f4806509460b1c13d8ac681730274035847d08fe1bf205bc065156602dc14b81d1149102de1578a1c80cb047c31b84a3008e08d40d682f7016e03bc582831500ca1a9c3228261055a02e44e941ad823e011c11a8637053e03bc58281ad13a50a7e1308615023e011c10d8637013a01ac305817b0b5a0b4c1f285e912da26b454e81ad868e139a08fc11f035a08c41aa41ad823e28440d6809d00d6098415485e90c2a086c5228a5b0c1618dc2d6859f0e1e035453341ad835a29ac11a8a10835b08c41198a3e823f09840c282af053e032c0bd8039056a08cc1158a0f15622b8c08f81ac856b032c01c809d00d609840c2817b13b629140208159023e2c02157c09d07d201aa13fc21100263b7a05cc02f00d202e413f42ad958e28fc08489d285570aac01e803313490aae510802f13690aa615482ab143208ac50e42ab846208dc55942a9948e28441168a48853f087410c8a6a85330fe414c86ab1fd10a5e14b8ae3043e2ac214cc3f91dd10a5e11382391535063e23f8481016242b40c78a2a85170ccc4da42899362042c56c4287821604344d7428584fa16b213fc051016d09ee1138a4684b32a941128a5a831f2cfc11e8a56816302c451f8a11044e285a058c0b11562089453540a5896e12a4297409d814a0d7c04e40a5a14a063a04ec09d06e22baa04ec09d04b217bc1bc89f6813b09641bc89f7008a09ec2578b1b137a0c3c31b860b09021854241833f061a00640528309165616942cb809d1f7e03e2052c18508fa05ec24180cb02160464052427b84b209d626d852e84df014402980b684cf003c831425986ee0d7c593418f88fe120c787837706f2282a05dc62d031e02ea126cc8f03d236d2005c54f099a173c285856f0dde19c433e800a835b030418c40fb835a03ec204424b97f2312c1138c2a849308f465c42419a1607c4698423f83e235d210ac1951df6037c7a5420787ca0d020fdc49509320edc1da873480bf017c1d541e39b1e34840f58dd483ab353c1148d20836702ac01441ad880e122c2c582108353135411985750b39063603e818b808a02620b8c02f20d505be2798aa2802f005c1264139802e3e2a09bc0170b05007600b801c8267005c17940db802e036a095c0170b7903ce00b80f281e3005c07840ff802e03fa014c0170051049600b84c08247229c43441118b261522083c2a1084d03a60308286812b16fc2f6406384de0bf2015c4cb020d009601f85a6804713d430b40218156018a00ac0150f2e00941da8792802b008404a81ad004600540ea8da1095a12ec29783771b4500560d781ad00563d5c396801508da0edc3f240a79bc20dec6174095805611bc00a4025805611b400a4021835e06b40158f5700421cb41dc87e88043) (ReplayFast.packedGroup 6 0xa5e14b8d34888b34ec70282391c61110604d843d8c5a0a0a218cc391a6a07dc704442f87720ed4432442b82660e5a213c2251b9510960f98c8a837b27bc73441b5836a10940de43a787720e9a212c1f90b8504d65418134831f2f9c1b18ce0820f041c0c7442387fa352a161c17d0585107e0aa8151007110762528f6c8833084c48d80a287ff0ffc07c44179c72089c6e2440b8816105c44988a2882f105c211889e8823336469f82251b8910362658f811d890d664cf80c5818e031401c42c586b2145c162419d833a132c313440b9222227420d8918823f047c1dc883c827f320c09f8cfe86a32c1c1a8903287ff13642ed80d30a5d0ff61fe8237043e33121fecdd3044a33a21fbc3f707fa355c1b68bfc87fb0d941b48c0687ef30046a9837f1ad10b0e0bb815e80130cac004400b8446002a138c56307ed061e3148186817709c405d420585860812013c2b7004d0fee709835d1c490fe662183631c490f1611b823919b903b60768e8f06ea321a1c1c239044634b212dc25b120603ca178c38305e1075622283dd03a90dbe1b783c506f230ea1e2c36f1c290e2e1c58ce51a8e08946e742f1878a39fc17843f78522083a1e9c3d307ee22841fb8419123d0fde1e98411083e227a1edcbbf0666397a1e9c89d122a105448841118222277446d43c59cfe319a1e1cc0703da345a1d5c1f303ce308a1d1ce051a7607cc621438f9b42315c0f48d48871b29dc1c68c2103ce30121c6c1ed03e634521c1c37906be0dc4630436f86e20dd4622434b972a0d2c5cf435b9b2a34d40f58e0886ab0d8463c435383d607dc612434f869e2e140f78b8a869f07ac0fa8b9a826b279409a81ed03e6346a0decc05037a31521a5c1e717890d265098db0868f057471543459b32079c70441b59cc206d46b64339988a07dc69e431f83e6312218cc1f503ee30e2188c3110c8d0c4e60481f11a310c461b78ece861b2a1418681f115410c365fc81eb182903de07b8590861304340878b7885fb134c26b85211ae90bde03e839e85eb0d9475542bd857a020a178c35d18ed040e28e82f08033006408142f3a02e3bc418542f1852a3dca177c1df1ee60044253853485db32142cc8c8885cf013c04242299a86347c1148c9485c718bc38b42bf9a820afc66d42e1a0be241207dc16901f5025e7488e131bba3a3404b8d8685bf010c2a542dd97de0e3a16dcc430b2e311a08fc881023d0b061da82c0858b146c02342c1876e1d5215fc2251b8d040e00f8102857b0a4c01c407f80fe02b2157c2af057a39ac2cd8e5e857b16642cf8e62857714cc2dd8124856b336c5da810b1c5d0abe7058e070b2e381204bc599098e025a12bcf3d0426095a156c07b0376077a068c31101a10aae5ce810919650aa60bf819382f2058a004c10b13e6064c35380090c8a05c214fc4d90ac90a6611e82fe852f382c11e8cca851708f462e428980a213bc8284287846a353a13fc079013109ee060802884e7103c434426f846208d46b7425f89aa09ca07fc0ff0811097628a825e84b308f4731406b80d608420d3c1a704b231bc0f48daa84b307ac0fb8c1a83ab005c22141cd8e023bbc85641bd83ea06d60f98c86835b08941188dc0834f2ffc6b281f11a25045e0bc8116833303d401c418f8a56075464b405d80ba016401c418982fe3c3470c853d073900be0298321005d01a62638530805f04240178068830f170415c85f0830b065c09882b702bd046601c8139023106062c385ac80bf017c0c0810f021632520c0cb89021a2dda02fca3b1721000e001805e82df000c0b7417b80062b4208cc0030d41034e001840a817b000c05e40838006020a05bc0030331028e001838280f3000c03c409d80061572042c003118101d60018b0a80d7000c2af405580063f02027c0031e91011e00186188073000c0c4400d800605343504003800600e40278af5138a011c52d80310342003404e806b213a0f940da8b4f165e135416d854d00aa27fc022897f16360f9c51780b50d4a152c56c8a8f0a1a01d436881e70cc6034c36a863105e22d8a02ac47f09060dec1b18b4b21462c6a027c9eb138a011c52d800d05ca135c19c82ed16c6290c05789ff08fe120c1ae80a2807311f42418432800700e402389a9001a013c2b3805500060bfc4da4003808e26a4006809d00d60f9c4d2803b0005015604e806b030a182c23e848102f618541878055136a0f9c08c85a5112d0156172818e809f027403589d307ca26d40c7804700aa26a201cc331010a00e40278047001a0274035818508fa12040bd8869114e041408c83e907ce29ac77981ac809f00e400681bd10d1000e31b80030b2e409a01cc331008e182c30a85a5009e042c01c40b18062409a01cc09d00d60f6c31b800d00720f945268a57009e13247b740858662003404e806b030a182c0bd8615010a16941f48119114a003423e8481212224ca042c00d08fa12044998935082621a202ac00d05fd00e6006863705ee00e43664047808e0744006860b0c2a16a4434895f0c6d011e31b809d00d60f6c0e8800d008e128c02a83e501622ad415589b515e2043405b81a704de021202ac055013a01ac1ed8187030a05ec0c081cd04de0cb427386a7068e19140b88584839b00f400689af138227141c6864d034d06f62cb8636835b2c144e98ae100cb))) (q (ReplayFast.packedGroup 6 0x7a46fe8f7d1b2500160148bab1bf6010c699802b000a00bc36686650cfe199c34786690c86198c354803109960b8466483ad1bd2073c80b8dc904860424135402f85c2041a002c043005600140e78ec2800b04ec0218d330056375c002814d055a364c0f381cf1e3a12ac4834005975637ec66480050212073c6e44029805637ec021810500523324083809b02762eac002c0431a66001436640298056026c01780411bf606ac0218195029a01740dd802900ee01e40cc81131bea16ac2448dc90b3e21a2017c0d920bd00ae370829b039e37245d58dfb008634cc664802b0cd2190c0178de900c6405a14dc1cf1b9237ec0218d331756197466481ed805608c408486690cce190c347802f1bd2405c121826a817712e40004043817603bc6f181ed186e010c7fe8dfd06fa0d9c6fb83471bd507b604580ef1bc602ec1c0837f090a37f46fb84dd0a26416a05dc1d1097a10f40f684a11b9202ec0f2829b011e110461b429b90a220e4131885283db074425e862d05a605d46eb843505360bbc6c9844103da30da25ec1d11b9212f40e581d9097e18a407c8dfd0a4e14a406a894704ca24fa25fc1d11b9212f40e581d905a60a0c0cd809b1076024461b44bd83a23c741e24289815e0a2225cc10f1be912d60578baa800b1924002443188623aca259c0c51db506260c48f08895b01441d744ab92120f04428438d9b0a34241138d76827f0e340b3813f0941128e1f4819e8943125446b83b511b110e62898438849f2f845f881eb17bd05860718161008a0fba0bdc047049e05ea1d7c03113550a2e35b88e6801737c46d78eb500163aca0a1c3af093105065f3828b17f504fe0a08143027d05066728c55028239721b5c36b1cf9126648b83b512290ec65c9810b1941027e279809e875f0ebc1d889268513151414442c38586020c1618054892f042c65141bf88ae06fa17ecb6d06f62ea202bce4f177e373c7028e4300ae3602090c2fd024110fe0fc8b8a884f3e3c7a680848847137429742238446087c11c8baa8623109c6a242f586fa0bd2140c3fd0502108a073c11b01ce08e421f411b862218ea078c17f06b1036e07880db023506fe0df892286a707e4604431394a60c4c1a98a52878723541e1449383d630a2248c1eb1b39122e1b98b7481f7122c07d442b85f210aa224c449181911fe04d804108fd053e0a780e4815b01dc05644559c36089c6dc444f90961154427404f809e072212bcecd04ad064e0c988f511f6113c479448d9f5a23fc22b8998868b08ac1a244899f7a0a1a0c9c4570325002e0f7800a815702ac7c84453856e3e121a6c2b9069909ee28c8f6683ab06bc13d4017802e0752006c17500190b7613082dc88a308cc6ff43c39256248c22988d6830f3df40c38b4687570a1c5808ec2871f0eac1e1838e82cb04e40b2436580223a7a12bc08901bb038c06e8028837f114446b414983e629e40f38365183904ae13b8148818f031c82180f903f618a41a084db07ce04aa063c0f914e2031c1c94177837e074a063c0f90c52410c05280c709ba14d4077852f2112004c06981770b220fcc201833a82ef09b47a2817502ee072c12b40c781f20294083828704da08441078169018e3cf484484db07e50f161e283b508cf0edc42d43c590b20ee449343ab87560e3a14bc59900d10a1e14b822f88ce08bc1438c96845f08bc1168ca4852f0a5c1e28d4304763252233c231045608cc67643f59ec607221edccfd06630d8c5f9425984b215cc4648c9e8327116c0c9432f87b60bee1978331178504be17d853f072d0226097808884b3339412c8d4687af0f5c160427184e20a3c17343d7818a04cc1cd43a9872e0e6402c8964874f0ea424441b383660ed41db888e873b119c8084315862a2e92061c3ed01860f5a192c3a7064a0c9c5ee400382a6000a0c9c4511321016e02d80ac8187030c1fa4189873a06240c942a7854e0a944a943699c8a0da472944899d820ee41da8872890f00cc01e8b76874b0c2c775901685830b041d2444d82fe05e40af4323864611321d3cbd106663a521d2c3a710f20e943aa41b391160ee44cb40c5815206ca05bc0c5016d12166f58369186d0c8e1988323065e2f32095c12b0be1120e5e08e45065a3992240cd49074239121b6c36d06fe38fa1c1c1671e76298a036c38300d9088e5cb8223170d11262cb8c08854f23ec15388de87070e0c6b8821f1bed10be217848104461122240cdf5043e35ba217ce631b9e089c6a34393885e0e4a23fc15304fd0d6e1ad826304d2243223ec59b0b3e323223dcf67057911e603c865a88ef006c05680c486970d3c1a542f780ee0bda1adc89b1146099444c43458472386a001c0dd029a000c014431f863e0d141ad4473865a0e82235cbb7047a2df2234cd23043a3572232c465046608745c34465975608645cb44639b7234dc1138e1a88c3179407c445f87ca067a222c3a11bfd0f561ea844488b30b340818046889b11345ec83251795113619983271d1910c61b38ea6869310c41a481f503d6367a218c44d1ad905be023816f0b2108fe606823f1a390d160f781f51a190c7e1a28d40825304a4218831f1a810c6616682cb0206404c4908ed3008e095415e412988620c6409442db85b6312a226cd1503de351a225c3e31dd5111e1f5834087ab0f546a3822f1add) (q (ReplayFast.packedGroup 6 0x144c27b83e30312059a00ec5550bce005426c85e50aee11b4844801d09ee012c04480e302ce3fec1f580ff02c60c14180843282c7038436540ff82ce005412b40e38c26179c00a855509ee012c2f284d90aee022423690891f12038c1a083eb05520e6c16040e38bde073413989d706460a8c455894c8113179c2f28162803b10e426c85772086422430985e70bca11b400e808900820aa41cf82c08113184c26c90890aee11b42f285e72086007404c82f7058100762aa801502ce3b3404483e301c6037407f801d0b21001e003820484b7177c2ec80468423075412d40f79c6a34f41138dc281eb03dc07a40918122128207bc2f506d63a3a07ac4311d15020e7b98211010612bc25b80f501ed09265da837b16dd014e1c3805282c7037c0b14053a0fe014c2be41f1849e07c40fb8c90845308a412480bd044a0012124c2270491075e6ff8e051a6a00d45d641c3843208c466241c1923209a444e418f846602f209cc419003e11da059c62d0b120a12058c3290791022e09c81c28067021c0eb4025804a33ac019837b17cd00ce0458ce10066063466f408b804a0d8467540678b2e02f2019c02506e633aa012cb7f01162f9c012818d12ae026c23780f8804b022c5f38ce919be0b54264832d006607440e78c971952068427780b306e20d740338ce719c20704289829f200a3eec05e8ce3196200942a680b08067332c66f803319d20cb40458be719d20dc41ae8ce719c2144c14f9005017a338c2cc854d0e0e3ff4117408b8526022c05c818e85270dd466f422d80922c0210bc217045a353c0fb8e6c845b07cc0fc8d74842f303464781f518b905261158217045a324a070c3f7071e052414980e08537390c1c08e6080e701cc2848714851700c419a819c828b0a2c0a288f911290a562cc907683df07bc0fa81e7196907be65181ef192109d613a8a1482e303141cc406980a205c42cb806882e30cd40b840699e7e01a2149c36d06d109ee22682c284eb09d40fa849084eb34440f78d448423248422c420b96d210fc5ca41cd8222161c1e9417f86c205fa07dc0fb039905fe18183771d5a05fc1f38cfa82ff05fc754836106060ddc75683e51d5e0f64750820b016a08ec2a986f50c961bcc5eb420b8d4a39520bfc37b06a9053e0bf814e801b05fc006416b857205aa078c17501e101fe02c807e829306c40a440038082000a0b2c01502c9034613e80d0824b082c09281c7042109ae7c681d283db3c741d341d9916a20fc1e088b6830707ac6cd40bd970634140f68ca504d6341c05e81d903061a9c335852709fd060e682818309ce33d20f6cd0104ea060c67a826b1a0e133c5c181cb195634140f681d119b909d60c18cf500662e0a135c18319ea0dd41ae837101f22fcc67e8d03073a026a0c1cb8304d6341c0c180b919f9060e0c1833084d7341413580bd19b909ae68282610a8a07620f6c33505ae3cfc16441839a0a07b40c1854509b6341a0c1c0450a8a060c68341ed9a0a076405ec1d1039e02f465241d99a02341466e811d0b56167c08788d2837f01142a54183831a03e4052852f14e212ec091d06507ad02f665580b3017a33d40c180450362152c65b81e7024502ce19984cb0062014447480b3210d060e05e8cf517e60f6c1bd80b91a0d048e0148cec817b01441ba8bf30666132c1b883731a06341c7dd86a5196e33b40f3906d11d202ce33283b90639019e02884cb00620ccc337866d0c861b7c03383b90165025e10c800480af06fc250400b85be074404d80df02463fec020809900fa099c832847f0136054c0ab814d02b23ff407783ed1ff6060c7c184a901de009c53181cb03b202f420283cb00ae025c17a800a8247026c06f8159033e05647fd8041013201f423f8ffd02ae048c0e885aa824703bc7fd83ed0bea3e0c2548123080a09ac0f689d684d703bc434833d081d07b60d982b10789048e2fa86cb0246030c4eb82b121360a8c4568955083625420cac30f0741058e0ca8f2902c5075e1cb827b0731066607781d2829f05f415e40bf817e053a0c3cbb7044e2e8206cc0ef0681032e2248c04817702ec0fb81f5181d02ee6c181f3182102e628982748163075c36a407795fa0a1a01bc0370339010e1438868805f144415d402b81d20c2a014c2c703a500160218d33000a35ec6fd8bab066601440148c37015e0dd44748de303d207cc0fb8d931bae37f477e84db030d00a66fd8bab005604140148cc9008634cc0028d7b09de0ccc32e8dd7099601dc28086e70cd600bc27f81f51bf901de6fd85451bfa00be6fd8bab005604140148cc9008634cc00283330cba375c7dd81d31b2609e40f380c705c20f3c24c402b808634cc6fd80051af613bc5d5833300a2132c05c83af144e18fc322866d0dce3ec42b685031bfa09947dd8dc91b260b1c0f38dd68053010c6998dfb000a35ec5d5833300a2132c06585511b9200a4163810680530ccc02884cb0aa213bc3668a270162198c332810b0cda19fc7d88501080215fc2a385cc800b2eac0028cc91bf6010c69981cf03da3722002c005186e00ac01480431a6607cc6eb81e91b2607dc6fe85151f720a5414982b705960b341b2847b01ea0b9a015cbab039e372401780431a6637ec27f86690c8621c4015402f800a12d461b402b9bd203a4185830f017500a60218d3303ee) (ReplayFast.packedGroup 6 0x2445e240ad83620d3c0a4837717820f641f28bbd178e15340d48bad178e05240c58bc506e62ee41bb8bc1177e0cbc05681d8808705240d8802504c22efc02180b107ca2ee2120ce3b044e371a11fc23f04ba09320d1c2851bbe37641908ba282ff12541d3416f83ea07cc634402d834600b2034c06901223532034c16f07ca0f9c034416f86ee3522034cd4f0292351c5c58025008601a40e78d08829305bc0a48e6901223b1c723825f1a9605fc85b8acf13ad05fe0128299048105be0a48e690122391c1ba8c58829305bc0a4818d02fd097e07781491cd21374723835d0a5e144c72a424184fe39aa0ecc3e70049071e085802482df0dec62c414986e6391a08bc041022d020e0cd808281130a34044410180a60c3420540d389be012a05cc4b1038e3b52048c0f914e202441d340a584e60762048c0f914e2136c0c582e901720b0447580a50a5e097c28881010c52034c0b780ef0122094c13540e981d23d82048c07101f229c41c940718316090409b814900e20242120c3eb0481088604881498292073411b82211a3d09060c5813707ce03dc76186e106f2053206dc27d0481006e0fd801f0036036a120c5ab07d6047205fc4d50481003e00780be85470d4408d429f804a06d4085818882fb0e942038eeb081216340be808485370f9c2fa40eb81d6350211dc2310432331a05ec23b017a08e45bb423b846e08ec5cb4295896e155c2ad85b68527014c18f81108523086466141ef86120aaa045c14b1482043c186404581be026a00ac015008a022a0efc1ef004900ee01d8c988317062c148834109b607ec0ef82c1014a410c53a802f04be0b4413c826d02dd062e148818b0681045617c81148033000c00c82e08523077c1d3428984d2014a089c62d0225060e0c18e3a850b0a1418a8ba6850b0c5c1968de684ff03e400e809a83cf079c765427384e60ef41df88ce84e721141dd884284bb08fc0fb849284b70dec625424189a229ca114c48b16e507c613c843c83d31254233892682e3066c13b8f0a82af161c31682790b5904de09b8228822b04541cb415381360bc209bc1e9046607c208aca75066d044e09b85ac803304540898478800709b40ab815302b23e1c1e7801501be01040b8800300fa01e400c83a7002a12cc0c7417182ae054c0ac8f87002a010419f824102e201f413380dc84830f3c219421d812e053411f821d0481095e0e88134849f3c9404241ab853631520bacbef05ba014a0b1c4c70529012e02581a4807f00fc0b1414f82ea053a006c041001904960d581248497120c2404235812e115210dc257050d082e0358253014507c610e8235192507a605e8005043608a20f3c2c7029b092c04b814d1819024e047885d012621320dec85d04ca214a0dbc10b039904260a5830d021207c20c5c4950173029426d80b903f610ac16041898312082c0fb81f3178905de0e682371c1105ce11a82331945053610e8bf681ef05cc07b402d85b200b208bcf4f00f605340ea82ac80870abc2d58042812300944c9823104363482039c1bd00e610946b9407383ea0d4a034c33500d100b601684c500e5018e0cd8063022e0d62047c08f012105ce130809708e9014e5d98e2d00a638bc1bd8c4304e616ba029c17300a60d0405c83f880a705cc62180af005a29ec0bb8d7d039634ec0c58d97010e389442a80530746387c12e82f28317310c05781e910a905ce0bb8d7d036e072c69d84cb02e617bc78183fa82e73eec6cb81cb1a760d0424a833f0136011409d83c503ce381412d8157031607346e081ad02e505de0bb824f06c238bc7fe824f06860fe2127ce25036e3c0c7128e2f049e310c139c18d0ae1093e01684c506660a220c3c187171100f601f8486807700f401d86bc83e307c41278ca303d232d212fc0b914ea0e5a051c0470522028a12dc15504fd084e11b82390179025e1198096841f03e423085eb018d07361098be504b607347fe8c94839b06c40e641df94e203e20e6c21317ca083c666818d19a2077c1af8cd707ca073466a425b841e096c6664213841e33341bd8cdb06c602e4668420f85ca084c1078caf06ea2f941ae8371013603e4668830719ad083e1ba8be504be325410781e719961a941b88cd6841f097c1ba8be5041e2df41938c9506ba0dc46688cd70a261a9414f8287140d097e1b9835d19b6334426e8f0284b7336c1bd8be5031a0d8466841cd839a02f212bc28d0451084e666820f86e6336a0e6c567050e0732102c28d1fe5014e199805283bf0d7c1b18cd70d4a2f920e6c56719b216ac7fa41af84b610720ccc199024611aa0cccb8908522dda0c7c4950581062e128901681873cbc17340ad8b2e00ec11e825f204e199c24d86e9213102761f6809d0185016602c80ac83132dd45b481f516e105ee5f68fe917c5058e01889fa8267113c22b845b1115048e118818e81ff095401c40e383822402044c9210146007c0ef404b809617a415c88c68097156c15c820f0096096c12985df0bb205ec0cc404b89be156c15c8213002606bc09982eb041e1c04775801b13460cfa00ec5db0bae136400e88eb008d007602585e70bca059c00e83eb087217942a1404b8112010402590110aaa179c00a84d908da048a044c5e70bca1174236819700f2062c1a083a68097155430985e7002a1794372849f0096)))) (q (q (ReplayFast.packedGroup 6 0x3edc292801d02e9005e1dc8858800305c404c803d0002005c1e0885d0826215a00bc3c104ee3c0402981bd04ad00060b88277003a0c3c0048525023a3c0402d809f0782014c6c58bdb1d7201440008fdb1ada005c75b409f823a016c292801d0782095c7db84130ad221ac1328e3a81330b8c12f408b8166034405080da80fb01f424a885f077201f4498407f94e200741f5829a80fb0edc1da886080f70f5412b4079821e06da03bc0e100a501d605f8ec480e704fc18d406b843237ca030c25d082a21fa02fc0c7198e324c0fb8be280bb118c11a8468801b031c0b7800d03f2356a02dc009049901666ea81f71859013e06381b3189a07dc724404784f60452022c0970481010600481d2806708c4012401f843a0c3200dc1731a82061c71d40179ff618fc322866d0dce41e414b8243048a1c340024009892a0022008c4a5095e13d427c8113035d003607f8c4c801300740068011003e072c0e78103029e405c18c82b705720a3412b80090c2625a47ae825f06ca010405883c7008900260068011003e0c6414680e9202e073c12b82b9056e0b340a7810303960a8427d801b00120e6c03a8f67094e0f340f3807701f202bc00b8133008d007e00690171e02072c0e7801b003a01aa008c01d0036013c00d81cb058200340e78061003a00240f08257006605e40cb819b1f260e6c008801f03ba183c1d585b7024a137c54940338036072c160801d00e6073c09480091e8a0b4c304862d07363edc7b38599079a085a006c00d00660b02006c00d003a006c027c1cb0269003600d8009009e0b041d383a907320e5c09780ab039e072c16580a90c26003419d80490421013e0198103029e0b2c45d82cd00fe1162023c47101ed011612b801d0036002406a80ad04d2064c23881a2803705fc00d83408047088412b401b839e026c0119065008a02440e58027219a095c0588f7b037e01140e5825f00be07ac00d404587d6008e0e581cf0046002c1374023839e072c004802300b201141ca809b001601040ae80fb07e101160e581cf0016010404d804502ba03241f840238396073c005804105960b3401380470072094401180b6808f054404d4041826e095a004c05b00120fac1a0817e8013002404d81cb00b900360638109084e097a004c009013e0cfc0bf400980820024006819f067e0e9a004c00900f2107c13382cd008e183412a804e808f0024166815502a201f404c8041058a011c21d816080f301040e581cf018e021c10a806b8116097a020c0090396073c02d80c7010e05740ad81090452097a004c1cb018e021c1a5813500fa026404d818d008204ec1d9827503be00241a4405b8396073c02d807d013201040c680c7010e064412b811d068201aa02dc0c7010e0c4c02e805b04c208fc09a82cd0296095c10e80c1041602e428b8541013e0e140d3907f1dba058a02ec0c7010e016c1308109023a097a02dc1cf061901161668257041604da006c39100b5002e00c8045001a0b840cb800b00f601e406e805d03a501ee022801905c213a432e843d1e3a031c00580271fe601ec1a4831f0696043c12f407b9fe6197400c800b00f60b840ac865d0032095c020800b151203cc365807d07aa0fac07a407b84ae12241ad83eb03a610741fa829280d7050c052805f0036048c0f582b4804f009c15b809a804f026c098807b04da0b440dd906500d623b4013407b813604c40a38605053a0b7c04d8131028e181414e85f70c0e06a40f8826b04e601ec07e820904ae0f3408b822f043509ce04d8131028e181414e85f7095e065c04281d284df0a1c12b426b94e2007415c85c10cc217ca12fc25d04be12541db88ce84bf0ee412ec845092a0ed44214257892a0e4a126cffb03a504fe09f88ae843704dc10d908e83f72114433826310dd06460fd8f1c8143405c014400781420644003424989420a94159890f069a24ba114c3e90239088e10f800482e7048c0b98d74841f088c02140ff82de2ff203fc07f00ba03fc02741ef8456054a0e4ce171c6e0e04623408180a6042c0a9405b8102016a0d1c3391c65061e11e81cc82a7054c5d78091176a0d84124818d1761054e0a980c71769054e1728373175d04fe10c81a281db0cac076401b83de2e62009c013003504560c5825680ef01dc09b40f988ca061a051c2cd0145003e0e4800f010903861378123193d031e24a801c813b0fb411683f0803b007407c402f85b611f4176401d803a27841d3401da086024400e818b0a5e23ac0178513074e0b042d580c7041e04547cf85e3013900761d380f90aee036407c85e7003a136413f83ff08c210e484480e107d6054a070c18b023a024409f80e107de0cf420186ca836701a46a240db81b60cf201fc03f04520dec5e7403f86ea08a201ec495036500ee01e803f007508ee10f8cbc83f7026c0ae8155091d044e0fd8112805f07ec01740dd83f60372062c1fb0189005e0fd8016823307ec08c40f383f603ca0ecc10b16d1060e0c18d4283530adc764814681d734dc11e8e1a81630afc11d80ea815b3cd42214043815a2f14058804301de2e2a056c0911772010c5c5835d0846144c5dd4043829202b40218091178a15140d881e9037e0622058c373177102b605680439772010c1b98bc48087062c5d6837506e20d745b88bc11776403402140ad815a) (q (ReplayFast.packedGroup 6 0xbe1f5800d012e105a016c00d00a608ac10c8dce805306c40068071029a0dec022401b843208940e64007801a06b41488052800b095c006818b039e001416382cf000e010c00d821f00320bf2003c18b04ae00340d8800700520a040a48019043e377c61983811bf100a60c581b104ae003401b8029003200b409a802f043e0a8a017c00d005e07cc0fa8c34805f003402c402d83620ecc12b802d074200346bc821f1afd00b60188ec50cc619b4338800d08e641e4053821f040207fc1018c4d1c9200b483e8e3f010e3672014c18b04ae00340d8805708e600a40138ff3006500a612b818b036204d4043811b001a06c411b802e800f095c00683eb07fa062c12b800d036200a400383e5004e067c7f983c50067077c11b822503c5001e01e807d04ee09e40c58257001a06c40038047071600e401980128073117c00f8144800f13bc02884cb07be00c412b800d0362068476288e9075e1034331866d0d6641e41c580390216106c10f817b000e01bc660403d84ae00340d88335071500de0068ec7065a0cd410f8ddc80670a7c085802f843e017a014c00d005208dc0b64029801a00f200dc00d008608dc10f8b7a800b073c0c58257001a06c400d82c7041e041c0a4838d003210bc0f382fb005200dc002859707c211cc7254029803600340d8821703ee0252002c2fb0062052405f800d00ea00dc25686630b2e106c35980051fd2396a00dc00d0472088a006c00d0036024412b81b10016009c3808ff3005200cc017831f007d00be014801b0016003412b81b104ee01241098259092a00e401780a48053006c01387010016003412b81b105960b1c1668495005209c408e800906ae3bac36580d300ed00fe048803302a6014c0e68177006201e411b84d11d8a380c33480b50c96033c09d849d06c2380200dc01b001a0fac12b803f00660124031804102a607340298079046e0bec01d4049818e137c13c826d034a3ffc1f2816a807f006c2ad800d0362034c16582c7059a1d4c01483570185006e00681b10036012478e826f03a601ec1f080090b5600fc1f3809d0d96065c71383d10705012600d8257001a062c1368277009601240608fa901ca0f9c229404b8362012a00dc257001a06c404882cb058e0b34014827100363c040e28251009203041f380e503aa046422980a90271012e109814106f610b200dc1b10036048c0e6823d04b500fe082804e8073071c021402588961b2a006c03f031606c41d981cf04ae01f401c81fd03420c8c00680250472012c0b48ed1003213b410b8ec50742198c6358e891d2a2f446c4866d033a41e425686f900a201bc003404b84da00fa012c00d064600fc0e78257031600e40d8814904da006476881ab004a04d404380e6804b010c1d08e4b1afe165c145400d864600fc0e78257031601f401c81fd04da0b3c13c8277001a08dc10980f11ffe009c0af8341009a0e8448c890b0942215444e8be9027a001a006c16904ae00fc0c580390362010c01283f301e23ffc013815f0356012c085800d00ca02ea026c1f303ea2fc2025c4a1019a00ea01fc04b007206c414181f1032e13a4302803f01be002c02681d3219e3b441e682511f6a0152026cf1d003a095c0d8807b010a01340ca8110809b06c4026404f802607b2006c00d009d012e02581b103a6405c00480391e3a0cf40a1404d842e08cc094404b809a00e40d881d30012012c8678257018e3c74780835707d20f8c7eb816b1dd60f0c365824b0456014a025c1b103a6002401c825700960e84042c34508a2392a026c039007f00fc020c1b1008100fe12b803302a6073411b8dff02920cb4222403b8026227201cc2c7068206c40e9803b0072031c060804d219e3b444e6825107c60b2c78082b708f200fa026c0390362074c05c804d051e0b2c042404d8072012c12b80c70362074c004803b05960b34780800b011200fc0e083dd06dd012e12b8325046629f201dc0390b560d5c7684039858e00ec01c8027011900e616682cb0362013401d811d0ab61d4c06381d3011209c41ab825104a6012c01c808b01920d0401f408b81460314462403f801206c41d2817d0712038c080403b858e022c01d81b1018e095c1028123007e07341d0823d0305022e0d88257033200fc195807680770b1c01d403f8362048c0c38436807706c401d8123018e073400d823d011603aa01dc0c7007600fc07682fe8077047401d809904bd00ee0d8803b024206e4334864b023a054c5b98b8117960434123825c81333c645114095844e375202bc1b100ad023683290cc81170e046254033845600ca041c1b10386104201ec03d0049015e02b82370621015e11d8024807b08946bb401f8012007c0e9813b074e007c04d801d058e06d4017c27904ee005a00fc0d9074d005e19f811f05f20b02009c099003a097c00080d704ee049c09580170106007c12b8f01033618a4009811d041a0d041f383eb01de03dc04a8056803f095c7808277023a002c02d8fa901b2007a000c25f0002005e04581e4800309dc0008f011ef605c404c801711ee23f4478803d11b9005e0008099005e3edc0f48277023a016c0058f0102e2005c43f886f007b104c029826504ad00be13b800103d2047402d800b0132221c4ca8017811a00ba000c0990002005c1dc888a802f09dc00b811d00b6) (ReplayFast.packedGroup 4 0x2e00382c7059e095c0e7800b06820ba41f381651c4e00840c7400b830a04b4083826d0419002600b8258800f095c0e882c704f209b413b80070032009c82f8495041a0032003c013058e074412b800b0682001413b827900d208b40248259017a001c00482488017004c13b8279058e074412b800f06810026002800b0011003e0078a7100fe0032007c005001e0fac1f3806d033e04cc246808f0195003e0028069020e0e2c26f80090af20f940498295033e1084153400d802e0e2a004c0050011002e0c481f9092d00260ec8bde800f00141d8810b00cd001612b800d000a001c0188257000a001c01b80c7001600340d882cb001200cc0e984a300b6004400781c9004a01aa004c257000a001c0178036800f001412b800d0362001c78e80231d8600d400e83eb0059001e0d8800503a6002412b82cb003600ac0638007001600cc2518011001e3c041ab802500a60d04071400f849e003a012cf0106ae009200dc00904ae001c00583eb0051001e00d811d000e0cd403c803a806f0034041403583de010a016c02d0362074c0048035043e08640eb40358362074c00680350456372c1b98dd4806b002400680351b7100ae00681b1061e00ac0394033801a06c40a680450702017200dc01b001a054c1188b7a80630524115821f1b89))) (q (ReplayFast.packedGroup 3 0x16ac4cd40098772003400f8001001213a44cd8357128d00160828012800312542e4817f04ae00142b4800104ae097c0058f15001d00162e4817f000205fc06c8004802323f447b8157082a23c2004c8fd06ae2372002c3b904be00340638257076e14a44ca8009000a098c0ab8357128610544a2400f818e095c13480051c763fec003400d892a0f12005c4210511000608280008007062c0014005800a3502004c0051ad9001e04081cc8007001c00183a6800f0b441678ee08007001c005800300120b1c167834104ce0052004c0070016000c0e882c704ae09dc13c84950011002e0e88007058e002c223820702cd) (q (ReplayFast.packedGroup 2 0x4140298593002d00260bf825704d2004a003c495001a05fc004805300260414003805b0b56005a004c17f000a000412b825d04c60ed4000888906ae21b2000c495000200340bf8257003e0ee4004800f0016004a007c99709d223da004c0090772003400f800102fe095c009826300a6001c008805b09d2) (ReplayFast.packedGroup 1 0x1800102fe001c002888d0012014c0098105092a076a002c00702fe000424a862d030200141ab888700c207ec0294007892a05fc00380090026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22394 : (runProg 6 (evenMask 217) (s22394,get4 s22394 0) p22394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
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
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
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
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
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
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h40 h68 h84 h86 h88 h90 h96 h102 h104 h106 h108 h116
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u96 (R u88 (R u84 Z1213 84) 88) 96)
  have u72 := (R u96 (R u88 (R u84 Z1225 84) 88) 96)
  have u120 := (R u96 (R u88 (R u84 Z1226 84) 88) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s22394 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4588,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1238,Z6087,Z1238,Z1238⟩,⟨Z2214,Z6909,Z2214,Z2214⟩,⟨(R u63 Z3244 63),Z7635,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4892 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1452,Z6287,Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),Z7026,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3563,(R Z7745 u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z5330 u86 86) u90 90),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1800,Z6564,Z1800,Z1800⟩,⟨(R Z2670 u20 20),(R Z7166 u108 108),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3866⟩,⟨⟨(R u79 Z750 79),Z5853,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z1943 38),(R Z6738 u68 68),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u63 Z3037 63),(R Z7348 u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4186⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4698 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1294,Z6132,Z1294,Z1294⟩,⟨Z2261,(R Z6941 u108 108),Z2261,Z2261⟩,⟨(R u63 Z3269 63),(R Z7657 u116 116),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4948 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1500,Z6420,Z1500,Z1500⟩,⟨(R u49 Z2518 49),(R Z7050 u116 116),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3633,(R Z7805 u116 116),Z3633,Z3633⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R Z5406 u86 86),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨Z1828,(R Z6619 u116 116),Z1828,Z1828⟩,⟨Z2753,Z7216,Z2753,Z2753⟩,(R (R Z3986 u72 72) u86 86)⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5955 u68 68),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 (R u38 Z2031 38) 40),(R Z6806 u68 68),(R u40 (R u38 Z2031 38) 40),(R u40 (R u38 Z2031 38) 40)⟩,⟨Z3093,Z7440,Z3093,Z3093⟩,(R Z4318 u87 87)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4745 u72 72),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1311,Z6172,Z1311,Z1311⟩,⟨Z2344,Z6976,Z2344,Z2344⟩,⟨Z3352,Z7691,Z3352,Z3352⟩⟩,⟨⟨(R u65 Z440 65),(R Z5033 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6480,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z7101,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3726⟩,⟨⟨Z689,Z5639,Z689,Z689⟩,⟨(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R Z6675 u108 108),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1870 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R (R Z2855 u87 87) u120 120),Z7236,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,(R Z4062 u87 87)⟩,⟨⟨(R Z940 u20 20),(R Z6008 u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u40 Z2050 40),(R Z6835 u68 68),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R u127 Z3154 127),(R Z7573 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4402 u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z4810 u72 72) u87 87) u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1394,(R Z6223 u116 116),Z1394,Z1394⟩,⟨Z2377,Z6993,Z2377,Z2377⟩,⟨Z3467,(R Z7725 u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u106 Z500 106),Z5151,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6524 u116 116),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z7120,(R u113 Z2576 113),(R u113 Z2576 113)⟩,Z3794⟩,⟨⟨Z719,Z5775,Z719,Z719⟩,⟨(R u40 (R u38 Z1927 38) 40),(R Z6707 u116 116),(R u40 (R u38 Z1927 38) 40),(R u40 (R u38 Z1927 38) 40)⟩,⟨(R u113 Z2955 113),Z7259,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z4118⟩,⟨⟨(R (R Z1071 u86 86) u87 87),Z6044,(R (R Z1071 u86 86) u87 87),(R (R Z1071 u86 86) u87 87)⟩,⟨(R u106 Z2171 106),Z6886,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3217,Z7595,Z3217,Z3217⟩,Z4476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4636,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1273,Z6095,Z1273,Z1273⟩,⟨(R Z2237 u108 108),(R Z6914 u116 116),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3250 127),Z7641,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z244,(R Z4899 u72 72),Z244,Z244⟩,⟨Z1470,Z6312,Z1470,Z1470⟩,⟨Z2466,(R Z7030 u108 108),Z2466,Z2466⟩,⟨Z3575,Z7758,Z3575,Z3575⟩⟩,⟨⟨Z579,(R (R (R Z5337 u86 86) u90 90) u120 120),Z579,Z579⟩,⟨Z1813,Z6579,Z1813,Z1813⟩,⟨(R u49 Z2706 49),Z7177,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3876⟩,⟨⟨(R (R u79 Z757 79) u95 95),Z5859,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u40 Z1983 40),(R Z6752 u68 68),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u127 Z3051 127),Z7361,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4260 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4710 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1298,Z6147,Z1298,Z1298⟩,⟨(R Z2266 u42 42),Z6945,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7673 u108 108),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4975 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1508,Z6436,Z1508,Z1508⟩,⟨(R u113 Z2527 113),Z7057,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3642,(R (R Z7809 u108 108) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z630 15),(R Z5413 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1832,Z6627,Z1832,Z1832⟩,⟨(R u38 Z2773 38),Z7221,(R u38 Z2773 38),(R u38 Z2773 38)⟩,(R Z3998 u72 72)⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5964 u68 68),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z2038 40),(R Z6816 u68 68),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R Z3120 u108 108),Z7451,(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4348 u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4762 u72 72),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1364,Z6192,Z1364,Z1364⟩,⟨(R u38 Z2350 38),Z6980,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3417,Z7695,Z3417,Z3417⟩⟩,⟨⟨(R u65 Z452 65),Z5045,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1645 96),Z6495,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u49 Z2544 49),Z7106,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3732⟩,⟨⟨Z694,Z5652,Z694,Z694⟩,⟨Z1886,(R Z6683 u108 108),Z1886,Z1886⟩,⟨(R Z2881 u24 24),Z7244,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z4072⟩,⟨⟨(R Z969 u87 87),(R Z6016 u68 68),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2105 u42 42),(R Z6839 u68 68),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3177,Z7577,Z3177,Z3177⟩,(R (R Z4410 u90 90) u120 120)⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4824 u72 72) u90 90),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1410,Z6231,Z1410,Z1410⟩,⟨(R u106 Z2386 106),Z6999,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3495,(R Z7730 u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z518 15),Z5156,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u106 Z1753 106),Z6539,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2595 49),(R Z7125 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,Z3823⟩,⟨⟨Z723,Z5781,Z723,Z723⟩,⟨(R u38 Z1931 38),(R Z6714 u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2978,Z7268,Z2978,Z2978⟩,(R Z4134 u90 90)⟩,⟨⟨Z1082,Z6059,Z1082,Z1082⟩,⟨(R u106 Z2181 106),Z6891,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3222,Z7604,Z3222,Z3222⟩,(R Z4502 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4680,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1285 u90 90),Z6104,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2247,Z6930,Z2247,Z2247⟩,⟨(R u127 Z3255 127),Z7646,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u38 Z263 38),Z4911,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1480,Z6336,Z1480,Z1480⟩,⟨(R Z2503 u108 108),Z7038,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3589,(R Z7762 u108 108),Z3589,Z3589⟩⟩,⟨⟨Z588,(R Z5376 u86 86),Z588,Z588⟩,⟨(R u40 Z1819 40),Z6588,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u113 Z2731 113),Z7192,(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3881⟩,⟨⟨(R u15 Z763 15),Z5865,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2016,(R (R Z6759 u68 68) u108 108),Z2016,Z2016⟩,⟨Z3068,Z7421,Z3068,Z3068⟩,(R Z4294 u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4722 u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1302,Z6155,Z1302,Z1302⟩,⟨Z2304,Z6962,Z2304,Z2304⟩,⟨Z3317,(R Z7681 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z406,Z5015,Z406,Z406⟩,⟨Z1518,Z6448,Z1518,Z1518⟩,⟨(R u113 Z2531 113),Z7071,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3661,Z7817,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z5503 u87 87) u120 120),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u40 Z1836 40),Z6659,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R Z2803 u86 86) u102 102) u120 120),Z7225,(R (R (R Z2803 u86 86) u102 102) u120 120),(R (R (R Z2803 u86 86) u102 102) u120 120)⟩,(R Z4028 u72 72)⟩,⟨⟨Z864,(R Z5988 u68 68),Z864,Z864⟩,⟨(R u40 (R u38 Z2042 38) 40),(R Z6821 u68 68),(R u40 (R u38 Z2042 38) 40),(R u40 (R u38 Z2042 38) 40)⟩,⟨Z3124,(R Z7481 u108 108),Z3124,Z3124⟩,(R (R Z4358 u87 87) u120 120)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4785 u72 72) u86 86) u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1381,Z6203,Z1381,Z1381⟩,⟨(R u38 Z2357 38),Z6984,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3451,Z7706,Z3451,Z3451⟩⟩,⟨⟨(R Z482 u42 42),Z5052,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u96 (R u88 Z1650 88) 96),Z6504,(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2548 49),Z7110,(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3756⟩,⟨⟨Z705,Z5697,Z705,Z705⟩,⟨Z1917,(R Z6691 u116 116),Z1917,Z1917⟩,⟨(R u49 Z2926 49),Z7248,(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z4092⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R Z6027 u68 68),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R u106 Z2112 106),(R Z6847 u68 68),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3199,Z7584,Z3199,Z3199⟩,Z4432⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4836 u72 72),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u96 Z1427 96),Z6248,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2398 u102 102),Z7008,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3517,Z7735,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z539 79),(R Z5180 u120 120),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1785,Z6548,Z1785,Z1785⟩,⟨(R u49 Z2610 49),Z7131,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3843⟩,⟨⟨(R u15 Z737 15),Z5824,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u40 (R u38 Z1935 38) 40),(R Z6720 u68 68),(R u40 (R u38 Z1935 38) 40),(R u40 (R u38 Z1935 38) 40)⟩,⟨(R Z2991 u42 42),Z7289,(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z4152⟩,⟨⟨Z1086,Z6067,Z1086,Z1086⟩,⟨(R (R u106 Z2185 106) u108 108),Z6899,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3226,(R Z7623 u108 108),Z3226,Z3226⟩,Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4688,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1290,Z6124,Z1290,Z1290⟩,⟨Z2251,Z6936,Z2251,Z2251⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7650,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R (R Z4938 u86 86) u90 90),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R Z1495 u95 95),Z6407,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u49 Z2514 49),Z7043,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3596,Z7774,Z3596,Z3596⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R Z5380 u86 86),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u40 Z1823 40),(R Z6611 u108 108),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u113 Z2739 113),(R Z7199 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3885⟩,⟨⟨(R u79 Z788 79),Z5871,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2025 u104 104),(R Z6781 u68 68),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3086,Z7432,Z3086,Z3086⟩,(R Z4306 u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4735 u72 72) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1306,Z6163,Z1306,Z1306⟩,⟨Z2329,Z6971,Z2329,Z2329⟩,⟨Z3325,(R Z7686 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z424 1),Z5019,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u96 Z1530 96),Z6464,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u113 Z2535 113),Z7095,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3706,(R Z7848 u108 108),Z3706,Z3706⟩⟩,⟨⟨(R u79 Z660 79),(R Z5577 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R (R Z1866 u68 68) u104 104) u108 108),Z6667,(R (R (R Z1866 u68 68) u104 104) u108 108),(R (R (R Z1866 u68 68) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),Z7229,(R u63 Z2815 63),(R u63 Z2815 63)⟩,(R Z4046 u72 72)⟩,⟨⟨(R Z888 u20 20),(R Z5996 u68 68),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 (R u38 Z2046 38) 40),(R Z6829 u68 68),(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨(R u63 Z3140 63),Z7568,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4370 u90 90)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4795 u72 72) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1389 u95 95),(R Z6215 u108 108),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2364,(R Z6989 u116 116),Z2364,Z2364⟩,⟨Z3458,Z7711,Z3458,Z3458⟩⟩,⟨⟨Z486,(R (R Z5085 u86 86) u120 120),Z486,Z486⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6516 u108 108),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R Z7115 u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,Z3771⟩,⟨⟨Z715,Z5763,Z715,Z715⟩,⟨(R Z1922 u102 102),Z6699,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2946 113),(R Z7254 u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z4108⟩,⟨⟨Z1046,Z6035,Z1046,Z1046⟩,⟨(R u106 Z2167 106),(R (R (R Z6875 u68 68) u108 108) u116 116),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z3210,Z7588,Z3210,Z3210⟩,(R Z4460 u120 120)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4879 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u96 (R u84 Z1438 84) 96),Z6264,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7013 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3539,Z7740,Z3539,Z3539⟩⟩,⟨⟨(R u79 Z550 79),Z5188,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1796,Z6556,Z1796,Z1796⟩,⟨(R u113 Z2635 113),Z7146,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3854⟩,⟨⟨(R u79 Z744 79),Z5830,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u40 (R u38 Z1939 38) 40),(R Z6733 u68 68),(R u40 (R u38 Z1939 38) 40),(R u40 (R u38 Z1939 38) 40)⟩,⟨(R Z3013 u90 90),Z7322,(R Z3013 u90 90),(R Z3013 u90 90)⟩,Z4176⟩,⟨⟨Z1096,Z6079,Z1096,Z1096⟩,⟨Z2191,Z6905,Z2191,Z2191⟩,⟨(R u63 Z3235 63),(R Z7630 u116 116),(R u63 Z3235 63),(R u63 Z3235 63)⟩,Z4574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4628,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1239,Z6088,Z1239,Z1239⟩,⟨Z2229,Z6911,Z2229,Z2229⟩,⟨(R u63 Z3247 63),Z7637,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4893 u72 72),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1456,Z6288,Z1456,Z1456⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7027 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3564,Z7746,Z3564,Z3564⟩⟩,⟨⟨Z562,(R (R Z5332 u86 86) u90 90),Z562,Z562⟩,⟨Z1808,Z6567,Z1808,Z1808⟩,⟨(R Z2671 u20 20),Z7169,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3868⟩,⟨⟨(R u79 Z751 79),Z5855,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z1944 38),(R Z6747 u68 68),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u127 Z3045 127),Z7351,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z4188⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4704,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1295,Z6136,Z1295,Z1295⟩,⟨Z2262,Z6942,Z2262,Z2262⟩,⟨(R u63 Z3270 63),Z7661,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4950 u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1505,Z6428,Z1505,Z1505⟩,⟨(R u49 Z2524 49),Z7051,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3637,Z7806,Z3637,Z3637⟩⟩,⟨⟨Z618,(R Z5408 u86 86),Z618,Z618⟩,⟨(R u40 Z1829 40),(R Z6620 u116 116),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u38 Z2767 38),Z7217,(R u38 Z2767 38),(R u38 Z2767 38)⟩,(R (R Z3990 u72 72) u87 87)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5956 u68 68),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 (R u38 Z2032 38) 40),(R Z6808 u68 68),(R u40 (R u38 Z2032 38) 40),(R u40 (R u38 Z2032 38) 40)⟩,⟨Z3094,Z7442,Z3094,Z3094⟩,(R Z4322 u87 87)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4747 u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1341,Z6176,Z1341,Z1341⟩,⟨Z2345,(R Z6977 u108 108),Z2345,Z2345⟩,⟨Z3357,(R Z7692 u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z441 65),Z5034,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6487,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,(R Z7102 u108 108),Z2541,Z2541⟩,Z3727⟩,⟨⟨Z690,(R Z5640 u120 120),Z690,Z690⟩,⟨Z1871,(R Z6676 u108 108),Z1871,Z1871⟩,⟨Z2860,Z7237,Z2860,Z2860⟩,(R Z4064 u87 87)⟩,⟨⟨(R Z941 u20 20),(R (R Z6011 u68 68) u108 108),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,(R (R Z6836 u68 68) u116 116),Z2083,Z2083⟩,⟨(R u127 Z3162 127),Z7574,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4404 u90 90)⟩⟩,⟨⟨⟨(R Z139 u68 68),(R (R Z4813 u72 72) u90 90),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1397,(R Z6224 u116 116),Z1397,Z1397⟩,⟨(R u106 Z2380 106),Z6995,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3488,(R Z7726 u108 108),Z3488,Z3488⟩⟩,⟨⟨(R u106 Z503 106),Z5152,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6532,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),Z7122,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3797⟩,⟨⟨Z720,(R Z5776 u120 120),Z720,Z720⟩,⟨(R u40 (R u38 Z1928 38) 40),(R Z6708 u116 116),(R u40 (R u38 Z1928 38) 40),(R u40 (R u38 Z1928 38) 40)⟩,⟨(R u113 Z2956 113),(R Z7262 u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z4120⟩,⟨⟨(R (R Z1072 u86 86) u87 87),Z6051,(R (R Z1072 u86 86) u87 87),(R (R Z1072 u86 86) u87 87)⟩,⟨(R u106 Z2172 106),Z6888,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3218,Z7596,Z3218,Z3218⟩,Z4492⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4644,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1274,Z6096,Z1274,Z1274⟩,⟨(R Z2238 u108 108),Z6915,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3251 127),Z7642,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z247,(R Z4900 u72 72),Z247,Z247⟩,⟨Z1471,Z6316,Z1471,Z1471⟩,⟨Z2467,(R Z7034 u116 116),Z2467,Z2467⟩,⟨Z3578,(R Z7759 u108 108),Z3578,Z3578⟩⟩,⟨⟨Z580,(R Z5342 u86 86),Z580,Z580⟩,⟨Z1815,Z6580,Z1815,Z1815⟩,⟨(R u49 Z2707 49),Z7189,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3878⟩,⟨⟨(R u15 Z759 15),(R Z5860 u120 120),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1989,(R Z6753 u68 68),Z1989,Z1989⟩,⟨(R u127 Z3056 127),(R Z7390 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4262 u86 86)⟩⟩,⟨⟨⟨Z35,(R Z4712 u120 120),Z35,Z35⟩,⟨Z1299,Z6148,Z1299,Z1299⟩,⟨Z2295,Z6959,Z2295,Z2295⟩,⟨(R u127 Z3296 127),(R Z7678 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4992,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1509,(R Z6440 u116 116),Z1509,Z1509⟩,⟨(R u113 Z2528 113),Z7067,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3647,(R Z7810 u108 108),Z3647,Z3647⟩⟩,⟨⟨(R u15 Z634 15),(R Z5414 u86 86),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1833,Z6628,Z1833,Z1833⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z7222 u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,(R Z4000 u72 72)⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5968 u68 68),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2039 40),(R Z6817 u68 68),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R (R Z3121 u108 108) u116 116),Z7459,(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4350 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4764 u72 72),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1366,Z6195,Z1366,Z1366⟩,⟨Z2351,Z6981,Z2351,Z2351⟩,⟨Z3418,Z7696,Z3418,Z3418⟩⟩,⟨⟨Z459,Z5047,Z459,Z459⟩,⟨(R u96 (R u88 Z1646 88) 96),Z6496,(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R u49 Z2545 49),Z7107,(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3735⟩,⟨⟨Z695,Z5668,Z695,Z695⟩,⟨Z1897,(R Z6684 u108 108),Z1897,Z1897⟩,⟨Z2912,(R Z7245 u116 116),Z2912,Z2912⟩,Z4076⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R Z6019 u68 68) u116 116),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R Z2107 u42 42),(R (R Z6843 u68 68) u108 108),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z3184,Z7578,Z3184,Z3184⟩,(R Z4418 u90 90)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4832 u72 72),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R Z1415 u20 20) u32 32),Z6232,(R (R Z1415 u20 20) u32 32),(R (R Z1415 u20 20) u32 32)⟩,⟨(R u106 Z2387 106),Z7000,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3496,(R Z7731 u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z519 15),Z5166,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1761 u102 102),Z6540,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2596 49),Z7126,(R u49 Z2596 49),(R u49 Z2596 49)⟩,Z3829⟩,⟨⟨(R u15 Z730 15),(R Z5783 u120 120),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u38 Z1932 38),(R Z6716 u68 68),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2986 u42 42),Z7270,(R Z2986 u42 42),(R Z2986 u42 42)⟩,(R Z4136 u90 90)⟩,⟨⟨Z1083,Z6060,Z1083,Z1083⟩,⟨(R u106 Z2182 106),Z6892,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3223,Z7611,Z3223,Z3223⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4682 u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1286 u90 90),Z6108,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2248,Z6933,Z2248,Z2248⟩,⟨(R u127 Z3257 127),(R Z7647 u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u38 Z267 38),Z4916,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1481,Z6344,Z1481,Z1481⟩,⟨(R Z2504 u104 104),Z7040,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3591,(R Z7766 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z594,(R Z5377 u86 86),Z594,Z594⟩,⟨Z1820,Z6596,Z1820,Z1820⟩,⟨(R u113 Z2732 113),Z7193,(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3882⟩,⟨⟨(R u15 Z765 15),Z5868,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2019,(R (R Z6761 u68 68) u116 116),Z2019,Z2019⟩,⟨Z3071,Z7422,Z3071,Z3071⟩,(R Z4298 u86 86)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4726 u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1303,Z6156,Z1303,Z1303⟩,⟨Z2317,(R Z6968 u116 116),Z2317,Z2317⟩,⟨Z3318,Z7683,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z414 1),Z5016,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1519,Z6452,Z1519,Z1519⟩,⟨(R u113 Z2532 113),(R Z7077 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3697,(R Z7844 u108 108),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z648 79),(R Z5545 u90 90),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u40 Z1837 40),Z6660,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R (R Z2804 u86 86) u102 102),Z7226,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,(R Z4034 u72 72)⟩,⟨⟨(R Z885 u20 20),(R Z5991 u68 68),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u40 (R u38 Z2043 38) 40),(R (R Z6824 u68 68) u108 108),(R u40 (R u38 Z2043 38) 40),(R u40 (R u38 Z2043 38) 40)⟩,⟨(R u63 Z3127 63),(R Z7486 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4362 u87 87)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4786 u72 72) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1382,Z6204,Z1382,Z1382⟩,⟨Z2358,Z6986,Z2358,Z2358⟩,⟨Z3452,Z7708,Z3452,Z3452⟩⟩,⟨⟨(R Z483 u42 42),(R Z5054 u120 120),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z6511,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2549 49),Z7112,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3763⟩,⟨⟨Z708,Z5704,Z708,Z708⟩,⟨(R Z1918 u102 102),(R Z6692 u116 116),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2932 49),Z7249,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z4098⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z6028 u68 68),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R u106 Z2115 106),(R (R Z6851 u68 68) u108 108),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z3200,(R Z7585 u116 116),Z3200,Z3200⟩,Z4448⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4864 u72 72),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u84 Z1428 84),Z6252,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2401,Z7010,Z2401,Z2401⟩,⟨Z3521,(R Z7736 u108 108),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z543 79),Z5183,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1786,(R Z6551 u108 108),Z1786,Z1786⟩,⟨(R u113 Z2632 113),(R Z7132 u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3847⟩,⟨⟨(R u15 Z741 15),(R Z5825 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 (R u38 Z1936 38) 40),(R Z6721 u68 68),(R u40 (R u38 Z1936 38) 40),(R u40 (R u38 Z1936 38) 40)⟩,⟨(R u106 Z2994 106),(R Z7290 u116 116),(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z4168⟩,⟨⟨Z1093,Z6068,Z1093,Z1093⟩,⟨(R (R u106 Z2186 106) u108 108),Z6900,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3227,(R (R Z7624 u108 108) u116 116),Z3227,Z3227⟩,Z4565⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1291,Z6127,Z1291,Z1291⟩,⟨Z2252,Z6937,Z2252,Z2252⟩,⟨(R u63 Z3265 63),Z7651,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4939 u86 86),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R Z1496 u95 95),Z6408,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u49 Z2515 49),Z7044,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3613,Z7775,Z3613,Z3613⟩⟩,⟨⟨(R Z614 u108 108),(R Z5391 u86 86),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨(R u40 Z1824 40),(R Z6612 u108 108),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u113 Z2743 113),Z7200,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3886⟩,⟨⟨(R u96 (R u79 Z790 79) 96),(R Z5872 u120 120),(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R Z2027 u104 104),(R Z6782 u68 68),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3087,Z7433,Z3087,Z3087⟩,(R Z4308 u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4737 u72 72) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1307,Z6164,Z1307,Z1307⟩,⟨Z2338,Z6972,Z2338,Z2338⟩,⟨Z3326,Z7687,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z426 1),Z5020,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1536,Z6472,Z1536,Z1536⟩,⟨(R u113 Z2536 113),Z7096,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3719,(R Z7852 u116 116),Z3719,Z3719⟩⟩,⟨⟨Z671,(R (R Z5581 u90 90) u120 120),Z671,Z671⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6668,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2826 63),(R Z7233 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z4052⟩,⟨⟨Z889,(R Z5999 u68 68),Z889,Z889⟩,⟨(R u40 Z2047 40),(R Z6831 u68 68),(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u127 Z3151 127),Z7569,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4374 u90 90)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R Z4796 u72 72) u86 86) u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z1390 u95 95),(R Z6216 u108 108),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R u38 Z2368 38),Z6990,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3462,Z7722,Z3462,Z3462⟩⟩,⟨⟨(R u106 Z489 106),(R Z5087 u86 86),(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6519,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z7116,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3773⟩,⟨⟨Z716,Z5764,Z716,Z716⟩,⟨Z1923,Z6700,Z1923,Z1923⟩,⟨(R u113 Z2947 113),Z7255,(R u113 Z2947 113),(R u113 Z2947 113)⟩,(R Z4110 u120 120)⟩,⟨⟨Z1048,Z6036,Z1048,Z1048⟩,⟨(R u106 Z2168 106),(R (R Z6876 u68 68) u108 108),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z3214,Z7591,Z3214,Z3214⟩,Z4464⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4880 u72 72) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u96 Z1439 96),Z6272,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z7014,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3540,Z7742,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z551 79),Z5189,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1797,(R Z6559 u116 116),Z1797,Z1797⟩,⟨(R u113 Z2636 113),(R Z7149 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3858⟩,⟨⟨(R u79 Z746 79),(R Z5832 u120 120),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u40 (R u38 Z1940 38) 40),(R Z6735 u68 68),(R u40 (R u38 Z1940 38) 40),(R u40 (R u38 Z1940 38) 40)⟩,⟨Z3018,Z7331,Z3018,Z3018⟩,(R Z4178 u120 120)⟩,⟨⟨(R Z1153 u24 24),Z6080,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2192,Z6906,Z2192,Z2192⟩,⟨(R u63 Z3237 63),(R Z7631 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩,Z4576⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4630,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1259,(R Z6091 u116 116),Z1259,Z1259⟩,⟨Z2230,(R Z6912 u108 108),Z2230,Z2230⟩,⟨(R u127 Z3248 127),(R Z7638 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4894 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1464,Z6292,Z1464,Z1464⟩,⟨Z2454,(R (R Z7028 u108 108) u116 116),Z2454,Z2454⟩,⟨Z3572,Z7747,Z3572,Z3572⟩⟩,⟨⟨Z565,(R (R Z5335 u86 86) u90 90),Z565,Z565⟩,⟨Z1809,Z6568,Z1809,Z1809⟩,⟨(R Z2673 u20 20),(R Z7171 u116 116),(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3873⟩,⟨⟨(R u79 Z753 79),(R Z5857 u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1977,(R Z6749 u68 68),Z1977,Z1977⟩,⟨(R u127 Z3049 127),Z7352,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R (R Z4254 u86 86) u87 87)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4706,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1296,Z6139,Z1296,Z1296⟩,⟨(R Z2263 u42 42),(R Z6943 u116 116),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3291 127),(R Z7662 u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4969 u90 90),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1506,(R Z6432 u108 108),Z1506,Z1506⟩,⟨(R u113 Z2525 113),Z7052,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3639,Z7807,Z3639,Z3639⟩⟩,⟨⟨(R u15 Z621 15),(R Z5411 u86 86),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u40 Z1830 40),Z6623,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2768,Z7218,Z2768,Z2768⟩,(R (R Z3994 u72 72) u90 90)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5960 u68 68),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z6809 u68 68),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R (R Z3118 u108 108) u116 116),Z7444,(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4338 u87 87)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4748 u72 72) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1343,Z6184,Z1343,Z1343⟩,⟨Z2347,Z6978,Z2347,Z2347⟩,⟨Z3359,Z7693,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z446 65),Z5043,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6488,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2542 49),(R Z7104 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3729⟩,⟨⟨Z691,(R Z5647 u120 120),Z691,Z691⟩,⟨(R u38 Z1873 38),(R (R Z6679 u108 108) u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u40 Z2871 40),Z7238,(R u40 Z2871 40),(R u40 Z2871 40)⟩,(R Z4066 u90 90)⟩,⟨⟨(R u84 Z951 84),(R (R Z6012 u68 68) u108 108),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2096,(R Z6837 u68 68),Z2096,Z2096⟩,⟨(R u127 Z3164 127),(R Z7575 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4406 u90 90)⟩⟩,⟨⟨⟨Z163,(R (R Z4822 u72 72) u90 90),Z163,Z163⟩,⟨Z1398,Z6227,Z1398,Z1398⟩,⟨(R u106 Z2381 106),(R Z6996 u108 108),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3489,(R Z7727 u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z506 u90 90),Z5153,(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1712,Z6535,Z1712,Z1712⟩,⟨(R Z2593 u116 116),(R Z7123 u108 108),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3799⟩,⟨⟨Z721,Z5777,Z721,Z721⟩,⟨(R u38 Z1929 38),Z6711,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2958 113),Z7263,(R u113 Z2958 113),(R u113 Z2958 113)⟩,(R Z4126 u86 86)⟩,⟨⟨(R Z1075 u87 87),Z6052,(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u106 Z2179 106),Z6889,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z3220,Z7597,Z3220,Z3220⟩,Z4498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4676,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1282 u90 90),Z6099,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2240 u108 108),Z6916,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3253 127),Z7643,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z261,(R (R Z4901 u72 72) u120 120),Z261,Z261⟩,⟨Z1478,Z6320,Z1478,Z1478⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z7035 u116 116),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3579,(R (R Z7760 u108 108) u116 116),Z3579,Z3579⟩⟩,⟨⟨Z581,(R Z5350 u86 86),Z581,Z581⟩,⟨Z1817,(R Z6583 u108 108),Z1817,Z1817⟩,⟨(R u49 Z2719 49),Z7190,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3879⟩,⟨⟨(R u15 Z760 15),(R Z5863 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1990,(R Z6754 u68 68),Z1990,Z1990⟩,⟨(R u127 Z3061 127),Z7411,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4266 u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1300,(R Z6151 u108 108),Z1300,Z1300⟩,⟨Z2300,Z6960,Z2300,Z2300⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7679 u108 108) u116 116),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z5001,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1510,Z6443,Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z7069,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3649,(R Z7812 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5415 u86 86) u120 120),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1834,(R Z6655 u108 108),Z1834,Z1834⟩,⟨(R (R Z2801 u86 86) u120 120),Z7223,(R (R Z2801 u86 86) u120 120),(R (R Z2801 u86 86) u120 120)⟩,(R Z4002 u72 72)⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5980 u68 68),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2040 40),(R Z6818 u68 68),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3122 u108 108) u116 116),Z7477,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R Z4354 u87 87)⟩⟩,⟨⟨⟨(R Z87 u68 68),(R Z4766 u72 72),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z1369,Z6196,Z1369,Z1369⟩,⟨Z2352,Z6982,Z2352,Z2352⟩,⟨Z3420,Z7697,Z3420,Z3420⟩⟩,⟨⟨Z471,Z5049,Z471,Z471⟩,⟨(R u96 (R u88 Z1647 88) 96),Z6500,(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R u49 Z2546 49),Z7108,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3739⟩,⟨⟨Z702,Z5670,Z702,Z702⟩,⟨Z1911,(R Z6687 u108 108),Z1911,Z1911⟩,⟨(R u49 Z2920 49),Z7246,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z4081⟩,⟨⟨(R u84 Z998 84),(R (R Z6020 u68 68) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R Z2108 u42 42),(R (R Z6845 u68 68) u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z3194,Z7580,Z3194,Z3194⟩,(R Z4420 u90 90)⟩⟩,⟨⟨⟨(R Z167 u20 20),(R Z4834 u72 72),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R u96 (R u84 Z1425 84) 96),Z6236,(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2390,Z7001,Z2390,Z2390⟩,⟨Z3498,Z7732,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z524 15),Z5178,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1765,Z6545,Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z7127,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3830⟩,⟨⟨(R u15 Z731 15),Z5784,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u38 Z1933 38),(R Z6718 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2989 u42 42),(R Z7285 u108 108),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z4138⟩,⟨⟨Z1084,Z6063,Z1084,Z1084⟩,⟨(R (R u106 Z2183 106) u108 108),Z6895,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3224,(R Z7620 u116 116),Z3224,Z3224⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4684 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1287,Z6112,Z1287,Z1287⟩,⟨Z2249,Z6934,Z2249,Z2249⟩,⟨(R u127 Z3258 127),Z7648,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),Z4917,(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨Z1482,Z6348,Z1482,Z1482⟩,⟨(R (R Z2505 u104 104) u108 108),Z7041,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3593,(R Z7767 u116 116),Z3593,Z3593⟩⟩,⟨⟨Z603,(R Z5378 u86 86),Z603,Z603⟩,⟨Z1821,Z6600,Z1821,Z1821⟩,⟨(R u113 Z2733 113),(R Z7197 u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3883⟩,⟨⟨(R u79 Z785 79),(R Z5869 u120 120),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2022,(R Z6762 u68 68),Z2022,Z2022⟩,⟨Z3082,Z7423,Z3082,Z3082⟩,(R Z4300 u86 86)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4730,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1304,(R Z6159 u116 116),Z1304,Z1304⟩,⟨Z2318,Z6969,Z2318,Z2318⟩,⟨Z3320,Z7684,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z415 1),Z5017,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1520,Z6456,Z1520,Z1520⟩,⟨(R u113 Z2533 113),Z7080,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3703,(R Z7845 u108 108),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z657 79),(R Z5547 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1838,(R Z6663 u116 116),Z1838,Z1838⟩,⟨(R (R (R Z2805 u86 86) u102 102) u120 120),Z7227,(R (R (R Z2805 u86 86) u102 102) u120 120),(R (R (R Z2805 u86 86) u102 102) u120 120)⟩,(R (R Z4038 u72 72) u120 120)⟩,⟨⟨(R Z886 u20 20),(R Z5992 u68 68),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u40 (R u38 Z2044 38) 40),(R Z6827 u68 68),(R u40 (R u38 Z2044 38) 40),(R u40 (R u38 Z2044 38) 40)⟩,⟨(R u63 Z3128 63),Z7488,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4364 u87 87)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4789 u72 72) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1387,Z6211,Z1387,Z1387⟩,⟨(R u38 Z2362 38),(R Z6987 u108 108),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3454,(R Z7709 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z484 u42 42),(R Z5083 u86 86),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6512,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),(R Z7113 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3765⟩,⟨⟨Z711,Z5707,Z711,Z711⟩,⟨(R Z1919 u102 102),Z6695,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2940 113),Z7251,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z4100⟩,⟨⟨Z1025,Z6031,Z1025,Z1025⟩,⟨(R u106 Z2116 106),(R (R Z6853 u68 68) u116 116),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3201,Z7586,Z3201,Z3201⟩,Z4456⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4865 u72 72) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1430,Z6256,Z1430,Z1430⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z7011 u108 108),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3524,(R Z7738 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z544 79),Z5186,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1788,(R Z6552 u108 108),Z1788,Z1788⟩,⟨(R u113 Z2633 113),Z7136,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3848⟩,⟨⟨(R u79 Z742 79),Z5826,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 (R u38 Z1937 38) 40),(R Z6729 u68 68),(R u40 (R u38 Z1937 38) 40),(R u40 (R u38 Z1937 38) 40)⟩,⟨(R u106 Z2997 106),Z7292,(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z4172⟩,⟨⟨Z1094,Z6071,Z1094,Z1094⟩,⟨(R (R u106 Z2188 106) u108 108),Z6902,(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨Z3228,(R Z7626 u108 108),Z3228,Z3228⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4694,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1292,Z6128,Z1292,Z1292⟩,⟨Z2259,Z6938,Z2259,Z2259⟩,⟨(R u63 Z3266 63),Z7652,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4942 u86 86),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R Z1497 u95 95),Z6412,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u49 Z2516 49),Z7047,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3620,Z7786,Z3620,Z3620⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R Z5393 u86 86),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨(R u40 Z1825 40),Z6615,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u113 Z2744 113),Z7201,(R u113 Z2744 113),(R u113 Z2744 113)⟩,(R Z3976 u72 72)⟩,⟨⟨(R u79 Z791 79),Z5890,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R Z2028 u104 104),(R (R Z6788 u68 68) u108 108),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z3088,Z7434,Z3088,Z3088⟩,(R Z4310 u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4738 u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1308,Z6167,Z1308,Z1308⟩,⟨Z2342,Z6973,Z2342,Z2342⟩,⟨Z3328,Z7688,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z434 65),Z5030,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u96 Z1542 96),(R Z6475 u108 108),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨(R u113 Z2537 113),Z7097,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3722⟩,⟨⟨Z679,(R (R Z5584 u90 90) u120 120),Z679,Z679⟩,⟨(R (R (R Z1868 u68 68) u108 108) u116 116),Z6671,(R (R (R Z1868 u68 68) u108 108) u116 116),(R (R (R Z1868 u68 68) u108 108) u116 116)⟩,⟨(R u127 Z2846 127),Z7234,(R u127 Z2846 127),(R u127 Z2846 127)⟩,(R Z4058 u86 86)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z6000 u68 68),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u40 Z2048 40),(R Z6833 u68 68),(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R u127 Z3152 127),Z7570,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4384 u90 90)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4797 u72 72) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1392 u95 95),Z6219,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R Z2371 u42 42),Z6991,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨Z3463,(R Z7723 u108 108),Z3463,Z3463⟩⟩,⟨⟨(R u106 Z492 106),(R Z5124 u120 120),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6520,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2574 113),Z7117,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3774⟩,⟨⟨Z717,(R Z5765 u120 120),Z717,Z717⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z6703 u116 116),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩,⟨(R u113 Z2952 113),Z7256,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z4114⟩,⟨⟨Z1069,Z6040,Z1069,Z1069⟩,⟨(R u106 Z2169 106),(R (R Z6882 u68 68) u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3215,(R Z7592 u108 108),Z3215,Z3215⟩,Z4466⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4890 u72 72),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u84 Z1440 84),(R Z6276 u108 108),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z7015,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3553,(R Z7743 u108 108),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z555 79),(R Z5190 u120 120),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1798,(R Z6560 u116 116),Z1798,Z1798⟩,⟨Z2664,Z7151,Z2664,Z2664⟩,Z3861⟩,⟨⟨(R u79 Z747 79),(R Z5835 u120 120),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u38 Z1941 38),(R Z6736 u68 68),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u63 Z3024 63),(R Z7338 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z4182⟩,⟨⟨Z1235,(R Z6083 u108 108),Z1235,Z1235⟩,⟨Z2197,Z6907,Z2197,Z2197⟩,⟨(R u63 Z3239 63),Z7632,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R Z4580 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4634,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1260,(R Z6092 u116 116),Z1260,Z1260⟩,⟨(R Z2236 u108 108),Z6913,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3249 127),(R Z7640 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4898 u72 72) u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1469,Z6311,Z1469,Z1469⟩,⟨(R u40 Z2465 40),(R Z7029 u108 108),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3574,Z7757,Z3574,Z3574⟩⟩,⟨⟨Z567,(R (R Z5336 u86 86) u90 90),Z567,Z567⟩,⟨Z1812,Z6572,Z1812,Z1812⟩,⟨Z2700,Z7172,Z2700,Z2700⟩,Z3875⟩,⟨⟨(R u79 Z755 79),Z5858,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1978 40),(R Z6751 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u127 Z3050 127),(R Z7357 u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4258 u86 86) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1297,Z6140,Z1297,Z1297⟩,⟨(R Z2264 u42 42),Z6944,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3293 127),Z7665,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4973 u90 90),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1507,Z6435,Z1507,Z1507⟩,⟨(R u113 Z2526 113),Z7055,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3641,(R Z7808 u108 108),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5412 u86 86) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u40 Z1831 40),Z6624,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u38 Z2769 38),Z7219,(R u38 Z2769 38),(R u38 Z2769 38)⟩,(R (R Z3996 u72 72) u90 90)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5963 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 (R u38 Z2034 38) 40),(R (R Z6815 u68 68) u116 116),(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R Z3119 u116 116),Z7447,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4346 u87 87)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4749 u72 72),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1363,Z6188,Z1363,Z1363⟩,⟨Z2348,(R Z6979 u116 116),Z2348,Z2348⟩,⟨Z3413,(R Z7694 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z449 65),(R Z5044 u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u96 (R u88 Z1643 88) 96),Z6492,(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R u49 Z2543 49),Z7105,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3730⟩,⟨⟨Z692,(R Z5651 u120 120),Z692,Z692⟩,⟨Z1885,(R (R Z6680 u108 108) u116 116),Z1885,Z1885⟩,⟨(R u40 Z2876 40),(R Z7243 u108 108),(R u40 Z2876 40),(R u40 Z2876 40)⟩,(R Z4068 u90 90)⟩,⟨⟨(R u84 Z952 84),(R Z6015 u68 68),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2104 u42 42),(R Z6838 u68 68),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3166 127),Z7576,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4408 u90 90)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z4823 u72 72) u90 90) u120 120),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1404,Z6228,Z1404,Z1404⟩,⟨Z2384,Z6997,Z2384,Z2384⟩,⟨Z3493,Z7729,Z3493,Z3493⟩⟩,⟨⟨Z512,Z5155,Z512,Z512⟩,⟨(R Z1736 u42 42),Z6536,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2594,Z7124,Z2594,Z2594⟩,Z3800⟩,⟨⟨Z722,Z5779,Z722,Z722⟩,⟨(R u38 Z1930 38),Z6712,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨Z2965,Z7266,Z2965,Z2965⟩,(R Z4130 u87 87)⟩,⟨⟨Z1081,Z6056,Z1081,Z1081⟩,⟨(R u106 Z2180 106),Z6890,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3221,(R Z7602 u116 116),Z3221,Z3221⟩,Z4500⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4678,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1283 u90 90),Z6100,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2241,Z6921,Z2241,Z2241⟩,⟨(R u127 Z3254 127),Z7644,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4902 u72 72) u120 120),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1479,(R Z6332 u108 108),Z1479,Z1479⟩,⟨(R (R Z2502 u104 104) u108 108),Z7036,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3585,(R Z7761 u108 108),Z3585,Z3585⟩⟩,⟨⟨Z585,(R Z5361 u86 86),Z585,Z585⟩,⟨Z1818,(R Z6584 u108 108),Z1818,Z1818⟩,⟨(R u113 Z2727 113),Z7191,(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3880⟩,⟨⟨(R u15 Z762 15),Z5864,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,(R Z6755 u68 68),Z2015,Z2015⟩,⟨(R u127 Z3063 127),Z7412,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4292 u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4720,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1301,(R Z6152 u108 108),Z1301,Z1301⟩,⟨Z2303,Z6961,Z2303,Z2303⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7680 u108 108),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u40 Z366 40),Z5013,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1517,Z6444,Z1517,Z1517⟩,⟨(R u113 Z2530 113),Z7070,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3651,(R Z7816 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u79 Z646 79),(R Z5417 u86 86),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u40 Z1835 40),(R Z6656 u108 108),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R (R (R Z2802 u86 86) u102 102) u120 120),(R Z7224 u116 116),(R (R (R Z2802 u86 86) u102 102) u120 120),(R (R (R Z2802 u86 86) u102 102) u120 120)⟩,(R Z4012 u72 72)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5984 u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R u38 Z2041 38) 40),(R Z6819 u68 68),(R u40 (R u38 Z2041 38) 40),(R u40 (R u38 Z2041 38) 40)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z7479 u108 108),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,(R Z4356 u87 87)⟩⟩,⟨⟨⟨Z88,(R Z4767 u72 72),Z88,Z88⟩,⟨Z1371,Z6200,Z1371,Z1371⟩,⟨(R u38 Z2356 38),Z6983,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3433,(R Z7700 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R Z481 u42 42),(R Z5051 u120 120),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u96 (R u88 Z1649 88) 96),Z6503,(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R u49 Z2547 49),Z7109,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3745⟩,⟨⟨Z703,Z5694,Z703,Z703⟩,⟨Z1912,(R Z6688 u108 108),Z1912,Z1912⟩,⟨(R u49 Z2921 49),Z7247,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z4084⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z6023 u68 68),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R u106 Z2110 106),(R Z6846 u68 68),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z3195,(R Z7583 u108 108),Z3195,Z3195⟩,Z4422⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4835 u72 72) u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1426 96),Z6244,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u106 Z2393 106),Z7007,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3505,Z7733,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z531 15),Z5179,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1783,Z6547,Z1783,Z1783⟩,⟨(R u49 Z2598 49),Z7128,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3842⟩,⟨⟨(R u15 Z734 15),(R Z5786 u120 120),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u38 Z1934 38),(R Z6719 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2990 u42 42),(R Z7286 u108 108),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z4142⟩,⟨⟨Z1085,Z6064,Z1085,Z1085⟩,⟨(R (R u106 Z2184 106) u108 108),(R Z6896 u108 108),(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨Z3225,Z7622,Z3225,Z3225⟩,Z4510⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4686,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1289,Z6120,Z1289,Z1289⟩,⟨Z2250,Z6935,Z2250,Z2250⟩,⟨(R u127 Z3260 127),(R Z7649 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z4919,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R Z1494 u95 95),Z6404,(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨(R u49 Z2509 49),Z7042,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3595,Z7768,Z3595,Z3595⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z5379 u86 86) u120 120),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1822,Z6608,Z1822,Z1822⟩,⟨(R u113 Z2738 113),Z7198,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3884⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z5870 u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨(R Z2024 u104 104),(R Z6763 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3085,(R Z7429 u108 108),Z3085,Z3085⟩,(R (R Z4302 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4732,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1305,(R Z6160 u116 116),Z1305,Z1305⟩,⟨Z2326,Z6970,Z2326,Z2326⟩,⟨Z3324,(R Z7685 u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u1 Z421 1),(R Z5018 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u96 Z1529 96),Z6460,(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u113 Z2534 113),Z7081,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3704,(R (R Z7846 u108 108) u116 116),Z3704,Z3704⟩⟩,⟨⟨(R u79 Z659 79),(R Z5573 u90 90),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),(R Z6664 u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨(R u63 Z2814 63),Z7228,(R u63 Z2814 63),(R u63 Z2814 63)⟩,(R Z4044 u72 72)⟩,⟨⟨(R Z887 u20 20),(R Z5995 u68 68),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u40 (R u38 Z2045 38) 40),(R Z6828 u68 68),(R u40 (R u38 Z2045 38) 40),(R u40 (R u38 Z2045 38) 40)⟩,⟨(R u63 Z3136 63),Z7567,(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4366 u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4793 u72 72) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1388 u95 95),Z6212,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R u38 Z2363 38),Z6988,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3456,Z7710,Z3456,Z3456⟩⟩,⟨⟨(R Z485 u42 42),(R Z5084 u86 86),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6515 u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z7114,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3767⟩,⟨⟨Z714,Z5762,Z714,Z714⟩,⟨(R Z1920 u102 102),Z6696,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2943 113),Z7253,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z4104⟩,⟨⟨Z1027,Z6032,Z1027,Z1027⟩,⟨Z2135,(R (R Z6860 u68 68) u116 116),Z2135,Z2135⟩,⟨Z3208,Z7587,Z3208,Z3208⟩,(R Z4458 u120 120)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4877 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 (R u84 Z1437 84) 96),Z6260,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z7012,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3538,Z7739,Z3538,Z3538⟩⟩,⟨⟨(R u79 Z545 79),(R Z5187 u120 120),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1789,Z6555,Z1789,Z1789⟩,⟨(R u113 Z2634 113),Z7137,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3849⟩,⟨⟨(R u79 Z743 79),Z5828,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 (R u38 Z1938 38) 40),(R Z6731 u68 68),(R u40 (R u38 Z1938 38) 40),(R u40 (R u38 Z1938 38) 40)⟩,⟨(R u106 Z3003 106),Z7321,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z4174⟩,⟨⟨Z1095,Z6072,Z1095,Z1095⟩,⟨Z2189,Z6904,Z2189,Z2189⟩,⟨Z3229,Z7629,Z3229,Z3229⟩,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4696,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1293,Z6131,Z1293,Z1293⟩,⟨Z2260,Z6940,Z2260,Z2260⟩,⟨(R u63 Z3267 63),(R Z7655 u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4946 u86 86),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨(R Z1499 u95 95),Z6416,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u49 Z2517 49),(R Z7048 u108 108),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3632,(R (R Z7788 u108 108) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R Z5404 u86 86),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨Z1826,Z6616,Z1826,Z1826⟩,⟨(R u113 Z2745 113),Z7215,(R u113 Z2745 113),(R u113 Z2745 113)⟩,(R Z3978 u72 72)⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5930,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z2029,(R Z6791 u68 68),Z2029,Z2029⟩,⟨Z3091,(R Z7439 u108 108),Z3091,Z3091⟩,(R (R Z4314 u87 87) u90 90)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4741 u72 72),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1310,Z6168,Z1310,Z1310⟩,⟨Z2343,Z6974,Z2343,Z2343⟩,⟨Z3351,Z7689,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z437 65),Z5032,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z6476 u108 108),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u113 Z2538 113),Z7098,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3725⟩,⟨⟨Z688,(R (R Z5585 u90 90) u120 120),Z688,Z688⟩,⟨(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),Z6672,(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116),(R (R (R (R Z1869 u68 68) u104 104) u108 108) u116 116)⟩,⟨(R u127 Z2849 127),(R Z7235 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩,(R Z4060 u86 86)⟩,⟨⟨Z917,(R Z6007 u68 68),Z917,Z917⟩,⟨(R u40 Z2049 40),(R (R Z6834 u68 68) u108 108),(R u40 Z2049 40),(R u40 Z2049 40)⟩,⟨(R u127 Z3153 127),Z7572,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4400 u90 90)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4809 u72 72) u87 87),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1393 u95 95),Z6220,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u106 Z2375 106),Z6992,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3465,(R (R Z7724 u108 108) u116 116),Z3465,Z3465⟩⟩,⟨⟨(R u106 Z498 106),Z5134,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6523 u116 116),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z7118,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3793⟩,⟨⟨Z718,Z5766,Z718,Z718⟩,⟨(R u40 (R u38 Z1926 38) 40),(R Z6704 u116 116),(R u40 (R u38 Z1926 38) 40),(R u40 (R u38 Z1926 38) 40)⟩,⟨(R u113 Z2953 113),Z7257,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z4116⟩,⟨⟨(R (R Z1070 u86 86) u87 87),Z6043,(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨(R u106 Z2170 106),Z6884,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3216,(R Z7594 u116 116),Z3216,Z3216⟩,Z4468⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4891 u72 72) u120 120),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1447,Z6280,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z7025,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3557,Z7744,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z556 79),Z5192,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1799,Z6563,Z1799,Z1799⟩,⟨Z2668,(R Z7163 u108 108),Z2668,Z2668⟩,Z3862⟩,⟨⟨(R u79 Z748 79),Z5837,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u38 Z1942 38),(R Z6737 u68 68),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z3025 63),Z7343,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4184⟩,⟨⟨Z1236,(R Z6084 u108 108),Z1236,Z1236⟩,⟨Z2198,Z6908,Z2198,Z2198⟩,⟨(R u63 Z3242 63),Z7633,(R u63 Z3242 63),(R u63 Z3242 63)⟩,Z4584⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22394 ok22394)
