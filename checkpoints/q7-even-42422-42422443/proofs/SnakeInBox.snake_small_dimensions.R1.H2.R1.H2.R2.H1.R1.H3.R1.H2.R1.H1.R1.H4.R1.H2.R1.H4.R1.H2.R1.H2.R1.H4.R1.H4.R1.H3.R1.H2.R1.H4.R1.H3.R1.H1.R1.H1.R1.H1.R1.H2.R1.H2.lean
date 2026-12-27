import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s29791 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 13153894460) (lf 57349)) (node (lf 1008911880453062800) (lf 900805692213133336) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 58829979639883) (lf 7600959383852160712768) (lf 58829979639883) (lf 58829979639883)) (node (lf 7584211023) (lf 6567707497755597504520) (lf 7584211023) (lf 7584211023))) (node (node (lf 109960827576452) (lf 3375473) (lf 753752) (lf 109960827576452)) (node (lf 92487031301390908245950482) (lf 1135019264605519896) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14161584277) (lf 1008918474770874444) (lf 14161584277) (lf 14161584277)) (node (lf 8121147479) (lf 9395535884) (lf 8121147479) (lf 8121147479))) (node (node (lf 720655664502898824) (lf 963877533110681628) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 66524816023607) (lf 8265060165114212745244) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1004411578487455764) (lf 778331) (lf 778331)) (node (lf 1007727) (lf 909820588183601188) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 8264843985735028801552) (lf 12550643867) (lf 12550643867)) (node (lf 565315) (lf 7527172400960118521908) (lf 565315) (lf 565315)) (node (lf 66528037642343) (lf 14966030396) (lf 66528037642343) (lf 66528037642343)) (node (lf 3473689) (lf 9002920928561263624234) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1597587) (lf 3408207) (lf 115454627168316) (lf 1597587)) (node (lf 7046897701) (lf 981880382318559256) (lf 7046897701) (lf 7046897701)) (node (lf 8634004080183119200394) (lf 927847084408291392) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161132323242088) (lf 1062924286098178056) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 15944059559941) (lf 3424633) (lf 15944059559941) (lf 15944059559941)) (node (lf 31339638579237) (lf 138546787581976) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 1135024762164019286) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 107761535320076) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 14161436819) (lf 927847081589604387) (lf 14161436819) (lf 14161436819)) (node (lf 105565532897460) (lf 9298140883638609985564) (lf 105565532897460) (lf 105565532897460)) (node (lf 843877) (lf 122608700391460) (lf 843877) (lf 843877)) (node (lf 1958079) (lf 1062950674377408548) (lf 1958079) (lf 1958079))) (node (node (lf 85837127663781805736280076) (lf 7379508356586416799760) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13490495621) (lf 8265105214304626065460) (lf 13490495621) (lf 13490495621)) (node (lf 131957033582792) (lf 1004413780866187334) (lf 131957033582792) (lf 131957033582792)) (node (lf 3309861) (lf 1044932977064640562) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000375941) (lf 3277145) (lf 13154058308) (lf 10000375941)) (node (lf 102816082649227) (lf 864791188308672536) (lf 102816082649227) (lf 102816082649227)) (node (lf 112713566560397) (lf 1135012667536113728) (lf 112713566560397) (lf 112713566560397)) (node (lf 7718199347) (lf 74772965195784) (lf 7718199347) (lf 7718199347))) (node (node (lf 10537246853) (lf 3441023) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299813) (lf 9297969746852769595420) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426767385) (lf 1004400582565707784) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599003) (lf 801722100888141844) (lf 16980599003) (lf 16980599003))) (node (node (lf 12147990677) (lf 1008919579315667022) (lf 12147990677) (lf 12147990677)) (node (lf 1126004372998078618) (lf 8855337970971087274030) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1990851) (lf 11409285162) (lf 1990851) (lf 1990851)) (node (lf 17249050817) (lf 13288128548) (lf 17249050817) (lf 17249050817))) (node (node (lf 516111) (lf 7600923328666862616592) (lf 516111) (lf 516111)) (node (lf 127008023109831) (lf 8855337975369133785142) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 14966997074) (lf 15772246187) (lf 15772246187)) (node (lf 3309875) (lf 909828284765143096) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13745036271623) (lf 3490145) (lf 13288276038) (lf 13745036271623)) (node (lf 11745452175) (lf 1080969471201902616) (lf 11745452175) (lf 11745452175)) (node (lf 999912930287337614) (lf 9298140907827865796680) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13724936103172250681444) (lf 9127559176) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892706443) (lf 105557613084696) (lf 13892706443) (lf 13892706443)) (node (lf 11437512784544570728470) (lf 8043645193033766928412) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 68725987057755) (lf 1044909887320743944) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792889672658419772) (lf 107762072190996) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 48932092846101) (lf 900799095143333904) (lf 48932092846101) (lf 48932092846101)) (node (lf 516155) (lf 7084387492795500675124) (lf 516155) (lf 516155)) (node (lf 15906676933) (lf 1004410481391730744) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 134148203937828) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 8265105194513416765456) (lf 2214830105) (lf 2214830105)) (node (lf 57729259970569) (lf 7896125300132025040954) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 1099000918718709842) (lf 139104127639757) (lf 139104127639757)) (node (lf 3277117) (lf 909828285973217336) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 155655) (lf 3293511) (lf 1062957271447273532) (lf 155655)) (node (lf 6778429477) (lf 981870486713761816) (lf 6778429477) (lf 6778429477)) (node (lf 99740291233316286277107722) (lf 900825486644019264) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16175194343) (lf 666607517815701512) (lf 16175194343) (lf 16175194343))) (node (node (lf 5033517067) (lf 3482023) (lf 15570108508) (lf 5033517067)) (node (lf 133602945179827) (lf 981902372551442456) (lf 133602945179827) (lf 133602945179827)) (node (lf 14094467220) (lf 1135019264605880396) (lf 14094467220) (lf 14094467220)) (node (lf 16577781975) (lf 97865930522636) (lf 16577781975) (lf 16577781975))) (node (node (lf 5570224147) (lf 1135014318951071772) (lf 5570224147) (lf 5570224147)) (node (lf 4362543157) (lf 7896134290838605381660) (lf 4362543157) (lf 4362543157)) (node (lf 1827035) (lf 1004418175557320724) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 97860561813540) (lf 2105595) (lf 2105595))) (node (node (lf 12550627467) (lf 6641611572038928285712) (lf 12550627467) (lf 12550627467)) (node (lf 1614019) (lf 8855337974269622157364) (lf 1614019) (lf 1614019)) (node (lf 7584161893) (lf 891820491177246788) (lf 7584161893) (lf 7584161893)) (node (lf 3391773) (lf 129753781469226) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 134148203937852) (lf 1409359877)) (node (lf 162734700691492) (lf 1135002771930857496) (lf 162734700691492) (lf 162734700691492)) (node (lf 51132458688581) (lf 8855401031261475225664) (lf 51132458688581) (lf 51132458688581)) (node (lf 1657395039200706664) (lf 97865662087176) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9887797105876965343236) (lf 3539321) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 33538661834773) (lf 7600842270470639566876) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951382) (lf 1135026961187274842) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445145505848) (lf 111060070252556) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 29139004497941) (lf 1008911876090257472) (lf 29139004497941) (lf 29139004497941)) (node (lf 12886417588) (lf 1080949680529866780) (lf 12886417588) (lf 12886417588)) (node (lf 942183) (lf 778276) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 5906071588) (lf 8658067577) (lf 8658067577))) (node (node (lf 720662262378037388) (lf 8264952072126085890064) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630279) (lf 8855419039062914973748) (lf 1630279) (lf 1630279)) (node (lf 8255283307) (lf 122608834773062) (lf 8255283307) (lf 8255283307)) (node (lf 3244331) (lf 8560172053591711318066) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3473755) (lf 134153572876356) (lf 1105927)) (node (lf 15906201741) (lf 100063611633688) (lf 15906201741) (lf 15906201741)) (node (lf 112713499443340) (lf 8855355999663247949896) (lf 112713499443340) (lf 112713499443340)) (node (lf 16443662547) (lf 107761266884616) (lf 16443662547) (lf 16443662547))) (node (node (lf 7526974222789667537028) (lf 79167186206736) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 93091568025198314593337364) (lf 819740902141902876) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1794139) (lf 882780300131205128) (lf 1794139) (lf 1794139)) (node (lf 16846250203) (lf 1044916484390027284) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691192343) (lf 1135024766928781398) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311931) (lf 918829989548884014) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 1099000916034355242) (lf 7047258181) (lf 7047258181)) (node (lf 3162371) (lf 111056580591652) (lf 3162371) (lf 3162371))) (node (node (lf 1319055) (lf 8855301925681393827856) (lf 1319055) (lf 1319055)) (node (lf 8486430125394151096454) (lf 1080963974181027894) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129722712141) (lf 1826908) (lf 62129722712141) (lf 62129722712141)) (node (lf 3359031) (lf 101161244262456) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1140924421) (lf 3195235) (lf 134153707094086) (lf 1140924421)) (node (lf 1974447) (lf 963880277192015896) (lf 1974447) (lf 1974447)) (node (lf 1728595) (lf 1080973869785677896) (lf 1728595) (lf 1728595)) (node (lf 13724936101522781798452) (lf 8560235080896750436360) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 7600842263877932630150) (lf 112155286855704) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12416639127) (lf 9298023790048298139676) (lf 12416639127) (lf 12416639127)) (node (lf 68725718605853) (lf 1004403881369075724) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067245805) (lf 111060607123476) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 84628054252200188107210772) (lf 981863889643962384) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564859) (lf 8855274923874838855732) (lf 1564859) (lf 1564859)) (node (lf 7449944167) (lf 14966784056) (lf 7449944167) (lf 7449944167)) (node (lf 3457297) (lf 1062977062656868388) (lf 3457297) (lf 3457297))) (node (node (lf 2214797329) (lf 8265123208911926280208) (lf 2214797329) (lf 2214797329)) (node (lf 128106595147973) (lf 9298077849736501100602) (lf 128106595147973) (lf 128106595147973)) (node (lf 16175177957) (lf 134155384815704) (lf 16175177957) (lf 16175177957)) (node (lf 3408193) (lf 127555697705016) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 111056849027132) (lf 1106053)) (node (lf 15503581319) (lf 1134992876326060056) (lf 15503581319) (lf 15503581319)) (node (lf 113813212455051) (lf 8043699256020504772672) (lf 113813212455051) (lf 113813212455051)) (node (lf 16040911055) (lf 828737101985251336) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624254603) (lf 3178869) (lf 134155988795496) (lf 13624254603)) (node (lf 133603213631667) (lf 1135024762163740696) (lf 133603213631667) (lf 133603213631667)) (node (lf 1761367) (lf 9298167932724164952142) (lf 1761367) (lf 1761367)) (node (lf 66528440393817) (lf 828739303424589836) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 10134659219) (lf 918841538447507508) (lf 10134659219) (lf 10134659219)) (node (lf 8120639541) (lf 927827293198991388) (lf 8120639541) (lf 8120639541)) (node (lf 12987084341976450695256) (lf 1099000914557960212) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 2105535) (lf 1044932977064558628) (lf 2105535) (lf 2105535))) (node (node (lf 1286173) (lf 7600842263873569800208) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 8043699249423435006004) (lf 1613893) (lf 1613893)) (node (lf 8121032777) (lf 14966882372) (lf 8121032777) (lf 8121032777)) (node (lf 3408159) (lf 828760191998033970) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483134469) (lf 3277139) (lf 108864805060676) (lf 2483134469)) (node (lf 1400875) (lf 918833285130780696) (lf 1400875) (lf 1400875)) (node (lf 51132458688525) (lf 8855419045659984740416) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177961) (lf 7231952413996934955016) (lf 16175177961) (lf 16175177961))) (node (node (lf 86321394720907) (lf 3391869) (lf 86321394720907) (lf 86321394720907)) (node (lf 64324987412501) (lf 7379508363183486566428) (lf 64324987412501) (lf 64324987412501)) (node (lf 66526963769431) (lf 1135039055815180400) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615707) (lf 127552744914956) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182836929063844724740) (lf 105561169854499) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665754) (lf 8264952088618760306734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1925349) (lf 14966030372) (lf 1925349) (lf 1925349)) (node (lf 8658034801) (lf 134148203708452) (lf 8658034801) (lf 8658034801))) (node (node (lf 87971467526284) (lf 7084369458605781860368) (lf 87971467526284) (lf 87971467526284)) (node (lf 98531217785703672605851654) (lf 9298167918430513791028) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 13556768842) (lf 16040960235) (lf 16040960235)) (node (lf 3359023) (lf 127555295051826) (lf 3359023) (lf 3359023)))) (node (node (node (lf 10134560903) (lf 3277149) (lf 1062957271447437380) (lf 10134560903)) (node (lf 1360121175480811534) (lf 102262634922008) (lf 1360121175480811534) (lf 1360121175480811534)) (node (lf 129756131000460) (lf 8043744296414825070664) (lf 129756131000460) (lf 129756131000460)) (node (lf 16846315731) (lf 8707745983091911983112) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 878307490117713936) (lf 3154255887) (lf 3154255887)) (node (lf 134702591025301) (lf 8264979100320919928860) (lf 134702591025301) (lf 134702591025301)) (node (lf 138003407855819) (lf 12818907144) (lf 138003407855819) (lf 138003407855819)) (node (lf 2072701) (lf 9002812830075578630164) (lf 2072701) (lf 2072701))) (node (node (lf 12282159239) (lf 123158389522528) (lf 12282159239) (lf 12282159239)) (node (lf 35738221977629) (lf 963865985822670894) (lf 35738221977629) (lf 35738221977629)) (node (lf 7315693605) (lf 1004411580500721714) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 720932) (lf 3285391) (lf 3285391))) (node (node (lf 1269903) (lf 8855337954478412857360) (lf 1269903) (lf 1269903)) (node (lf 48933166964805) (lf 8265006138411358617658) (lf 48933166964805) (lf 48933166964805)) (node (lf 110016824881924623630630988) (lf 15571083368) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3506487) (lf 7453367412465659838520) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4899151881) (lf 3342691) (lf 13556744266) (lf 4899151881)) (node (lf 1974465) (lf 109959216431128) (lf 1974465) (lf 1974465)) (node (lf 12470512453668770955282) (lf 927853681478058060) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662517) (lf 1044909887320719368) (lf 16443662517) (lf 16443662517))) (node (node (lf 10035172900632860393480) (lf 123158389325848) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651925142) (lf 8043681221830785957916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725718491165) (lf 9396019212) (lf 68725718491165) (lf 68725718491165)) (node (lf 140754468946164) (lf 127553281785876) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 1269787) (lf 1134986279256260624) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568160) (lf 7527136372163099492404) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15638257863) (lf 1062972119954849848) (lf 15638257863) (lf 15638257863)) (node (lf 3195157) (lf 101166478721066) (lf 3195157) (lf 3195157))) (node (node (lf 6509830161) (lf 9298167898639304491024) (lf 6509830161) (lf 6509830161)) (node (lf 127556839325892) (lf 8265123232001670463546) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104127590605) (lf 5460866824533992112136) (lf 139104127590605) (lf 139104127590605)) (node (lf 3522881) (lf 1044936275599753272) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 753724) (lf 1138823)) (node (lf 15436464262) (lf 900815587817930776) (lf 15436464262) (lf 15436464262)) (node (lf 120410416439435) (lf 9298077853035035983936) (lf 120410416439435) (lf 120410416439435)) (node (lf 1974385) (lf 9127100424) (lf 1974385) (lf 1974385))) (node (node (lf 13624500363) (lf 3342709) (lf 1062977062656868440) (lf 13624500363)) (node (lf 1089973376486105234) (lf 1080987063388209176) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 47834326425623) (lf 1008923972329013334) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306077785) (lf 909804095509331980) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 12013723795) (lf 107214598504502) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023577) (lf 963856090218020892) (lf 66524816023577) (lf 66524816023577)) (node (lf 12987084341976450662432) (lf 122607894986788) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 2023663) (lf 12348489764) (lf 2023663) (lf 2023663))) (node (node (lf 51131384569877) (lf 8855220860888101011472) (lf 51131384569877) (lf 51131384569877)) (node (lf 11953940559313576148996) (lf 9298077846437966217268) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1080992019110461640) (lf 122608700588100) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3522847) (lf 882803388063383602) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630814725) (lf 3424599) (lf 909834882774548548) (lf 4630814725)) (node (lf 90068884532267569981440010) (lf 1008905279020367896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 59928551661581) (lf 1008911877701107776) (lf 59928551661581) (lf 59928551661581)) (node (lf 1990771) (lf 8560117987306438590472) (lf 1990771) (lf 1990771))) (node (node (lf 86321394720901) (lf 3539325) (lf 86321394720901) (lf 86321394720901)) (node (lf 31339638464533) (lf 8043591149838238384156) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882073) (lf 1004384089891045384) (lf 66526426882073) (lf 66526426882073)) (node (lf 8255266875) (lf 1044912086343942156) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537312403) (lf 963880284506996808) (lf 10537312403) (lf 10537312403)) (node (lf 138001260109979) (lf 7527136368864564609070) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990887) (lf 1004400584847409194) (lf 1990887) (lf 1990887)) (node (lf 8657969217) (lf 107758045659172) (lf 8657969217) (lf 8657969217))) (node (node (lf 221207) (lf 7527109330774125920272) (lf 221207) (lf 221207)) (node (lf 127007486189767) (lf 8855274924974350483510) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040943819) (lf 1044946177043005514) (lf 16040943819) (lf 16040943819)) (node (lf 3522863) (lf 97862709608498) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1237127) (lf 3375457) (lf 9003074065242245660740) (lf 1237127)) (node (lf 1433771) (lf 927847081589604376) (lf 1433771) (lf 1433771)) (node (lf 100949364644899552838074382) (lf 9298122893429356281928) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2007157) (lf 111059801817096) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 107214463729688) (lf 9731956875) (lf 9731956875)) (node (lf 134152768102548) (lf 7379562406379015110684) (lf 134152768102548) (lf 134152768102548)) (node (lf 1126021967331868826) (lf 74773166751752) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 68727329366077) (lf 9932603412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13745439023113) (lf 810727101253746704) (lf 13745439023113) (lf 13745439023113)) (node (lf 11658900736126696767540) (lf 1080959576134516782) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 15906709733) (lf 122607492595762) (lf 15906709733) (lf 15906709733)) (node (lf 3457287) (lf 16375513124) (lf 3457287) (lf 3457287))) (node (node (lf 1826967) (lf 8265060158517142978576) (lf 1826967) (lf 1826967)) (node (lf 48933166964745) (lf 7527172404258653405242) (lf 48933166964745) (lf 48933166964745)) (node (lf 13429788191944845590604) (lf 122609640079442) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3440955) (lf 9002893914660080746552) (lf 3440955) (lf 3440955)))) (node (node (node (lf 900799099506311300) (lf 3260781) (lf 9003074068540780544074) (lf 900799099506311300)) (node (lf 32439284441139) (lf 981896874993221656) (lf 32439284441139) (lf 32439284441139)) (node (lf 16309248211) (lf 963882478497087564) (lf 16309248211) (lf 16309248211)) (node (lf 1135041812513980596) (lf 828739301008506892) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1224996691971768328) (lf 878307490923020316) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 31339772813337) (lf 9298059818845317169180) (lf 31339772813337) (lf 31339772813337)) (node (lf 12839492372788972978204) (lf 122605478903828) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 1056891) (lf 81370035191828) (lf 1056891) (lf 1056891))) (node (node (lf 3959644171) (lf 7084252365015470014480) (lf 3959644171) (lf 3959644171)) (node (lf 11806492703664705568800) (lf 8265006135112823734324) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577781959) (lf 122609103093820) (lf 16577781959) (lf 16577781959)) (node (lf 3326229) (lf 882798991359115306) (lf 3326229) (lf 3326229))) (node (node (lf 15100813469) (lf 810733698323546136) (lf 15100813469) (lf 15100813469)) (node (lf 127556839325832) (lf 1080966173204283450) (lf 127556839325832) (lf 127556839325832)) (node (lf 9298240007368016167116) (lf 630578720528236552) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3227973) (lf 1098979471933538360) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 945863679390810172) (lf 90117)) (node (lf 303139) (lf 918820090991050776) (lf 303139) (lf 303139)) (node (lf 99740291233317385855918146) (lf 7896107289032050409536) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 7584210991) (lf 666607515668217864) (lf 7584210991) (lf 7584210991))) (node (node (lf 1138699) (lf 3408241) (lf 15570108504) (lf 1138699)) (node (lf 92487031319405306755432466) (lf 963883575726948376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443400341) (lf 9298167931624653324364) (lf 16443400341) (lf 16443400341)) (node (lf 8121147447) (lf 76971719819276) (lf 8121147447) (lf 8121147447))) (node (node (lf 1204243) (lf 981891931620196380) (lf 1204243) (lf 1204243)) (node (lf 3825655833) (lf 8855355975473992138780) (lf 3825655833) (lf 3825655833)) (node (lf 778327) (lf 1004413777510744084) (lf 778327) (lf 778327)) (node (lf 974959) (lf 11408850980) (lf 974959) (lf 974959))) (node (node (lf 14698127515) (lf 8855139796094808195088) (lf 14698127515) (lf 14698127515)) (node (lf 581699) (lf 7600959377255090946100) (lf 581699) (lf 581699)) (node (lf 7584161895) (lf 127556167467068) (lf 7584161895) (lf 7584161895)) (node (lf 3490073) (lf 11409227818) (lf 3490073) (lf 3490073)))) (node (node (node (lf 873778601320824964) (lf 3440975) (lf 6174736444) (lf 873778601320824964)) (node (lf 7046733833) (lf 1008901980485435416) (lf 7046733833) (lf 7046733833)) (node (lf 8634058123378647646346) (lf 9298086860234290741312) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1657386792662171752) (lf 1098953083654012936) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 42332338626565) (lf 3449251) (lf 42332338626565) (lf 42332338626565)) (node (lf 31339638579221) (lf 6641611578635998052380) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 1008926171352268890) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943288) (lf 8560172032700990390284) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 7748434236364146507923) (lf 927847081589628992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105565532897460) (lf 8855446047466539712540) (lf 105565532897460) (lf 105565532897460)) (node (lf 876645) (lf 122608834625572) (lf 876645) (lf 876645)) (node (lf 1827007) (lf 1098979471933243428) (lf 1827007) (lf 1827007))) (node (node (lf 86322065875085) (lf 7527082309176361648144) (lf 86322065875085) (lf 86322065875085)) (node (lf 15369609413) (lf 8855401024664405458996) (lf 15369609413) (lf 15369609413)) (node (lf 131957033566408) (lf 13288333382) (lf 131957033566408) (lf 131957033566408)) (node (lf 3326245) (lf 1098976173398392882) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 13154091076) (lf 13221601413)) (node (lf 1053944579064422538) (lf 918834384642424856) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 130305886871693) (lf 7600977402648716738632) (lf 130305886871693) (lf 130305886871693)) (node (lf 111830139851395719213236274) (lf 1044909887320457224) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 112710479093893) (lf 3473791) (lf 112710479093893) (lf 112710479093893)) (node (lf 64325524299797) (lf 7084369465202851627036) (lf 64325524299797) (lf 64325524299797)) (node (lf 12691900407449987498056) (lf 105012487749640) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16980598971) (lf 81367887282196) (lf 16980598971) (lf 16980598971))) (node (node (lf 12147925125) (lf 113262784872526) (lf 12147925125) (lf 12147925125)) (node (lf 1126004372998013082) (lf 900815591039369262) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1089999768121016514) (lf 1004418177033715754) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 17248952545) (lf 108857557303332) (lf 17248952545) (lf 17248952545))) (node (node (lf 86441664369572614215221262) (lf 7896071233846752313360) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211393151111) (lf 918834387595395126) (lf 118211393151111) (lf 118211393151111)) (node (lf 9224444023324234301610) (lf 778328) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326259) (lf 12348522552) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1140924423) (lf 3514795) (lf 13288308806) (lf 1140924423)) (node (lf 16040452267) (lf 105561169854488) (lf 16040452267) (lf 16040452267)) (node (lf 1071978770998050958) (lf 8855446071655795523656) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 112434676557187077582389300) (lf 127552476479496) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 11745222791) (lf 107215269134360) (lf 11745222791) (lf 11745222791)) (node (lf 12416639155) (lf 8265006121918684200988) (lf 12416639155) (lf 12416639155)) (node (lf 53332555816989) (lf 1099000913752653832) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 882786896731209748) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48932092846089) (lf 918813493921251344) (lf 48932092846089) (lf 48932092846089)) (node (lf 516151) (lf 7379535397975390371892) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1004411580903374904) (lf 16443547845) (lf 16443547845)) (node (lf 3326221) (lf 127550328897572) (lf 3326221) (lf 3326221))) (node (node (lf 2214830097) (lf 8855401004873196158992) (lf 2214830097) (lf 2214830097)) (node (lf 57730333745161) (lf 8265060181606887161914) (lf 57730333745161) (lf 57730333745161)) (node (lf 16980484331) (lf 14966030424) (lf 16980484331) (lf 16980484331)) (node (lf 3309885) (lf 115461069619256) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 155659) (lf 3424585) (lf 13288128572) (lf 155659)) (node (lf 10773348927598900822020) (lf 1008892084880637976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 9298059838636526469184) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175194319) (lf 8559955857719852957704) (lf 16175194319) (lf 16175194319))) (node (node (lf 9597722763) (lf 3506545) (lf 15838576732) (lf 9597722763)) (node (lf 102816485367955) (lf 1008923970718318616) (lf 102816485367955) (lf 102816485367955)) (node (lf 16376283284) (lf 8265105228598277226574) (lf 16376283284) (lf 16376283284)) (node (lf 16577781943) (lf 828739301277106188) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 95665565057059) (lf 3422773267) (lf 3422773267)) (node (lf 35737953542169) (lf 8043708243428550230044) (lf 35737953542169) (lf 35737953542169)) (node (lf 1827031) (lf 122605479329812) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 11945787428) (lf 2105591) (lf 2105591))) (node (node (lf 14698111115) (lf 6715398548333900709904) (lf 14698111115) (lf 14698111115)) (node (lf 1630403) (lf 9298059832039456702516) (lf 1630403) (lf 1630403)) (node (lf 66528037642313) (lf 1004411581708681284) (lf 66528037642313) (lf 66528037642313)) (node (lf 3490077) (lf 134151828045866) (lf 3490077) (lf 3490077)))) (node (node (node (lf 2483101701) (lf 3162451) (lf 129749620588604) (lf 2483101701)) (node (lf 162734700527624) (lf 819754091852234776) (lf 162734700527624) (lf 162734700527624)) (node (lf 59928551710789) (lf 963875881427320896) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192107241) (lf 801715506368626696) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 9887797112474236461066) (lf 3187075) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 64325524299827) (lf 783712105122873372) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553853078) (lf 1080987063925211232) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955257345633878072) (lf 9002920912068589207564) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 83417800140907063963435012) (lf 1008913531800387648) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 9298239962830412316700) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1826852) (lf 942187) (lf 942187)) (node (lf 8658067569) (lf 6174507044) (lf 8658067569) (lf 8658067569))) (node (node (lf 87971467575444) (lf 8855247882485865283600) (lf 87971467575444) (lf 87971467575444)) (node (lf 47834058006599) (lf 981883682867068980) (lf 47834058006599) (lf 47834058006599)) (node (lf 7315742795) (lf 122608834805830) (lf 7315742795) (lf 7315742795)) (node (lf 3260715) (lf 909824987169898546) (lf 3260715) (lf 3260715)))) (node (node (node (lf 4764803079) (lf 3490139) (lf 945863679793578052) (lf 4764803079)) (node (lf 1941645) (lf 864793387331960856) (lf 1941645) (lf 1941645)) (node (lf 1062962225558880396) (lf 918844283200045128) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16443662515) (lf 882780299661443080) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 79169333690384) (lf 1171471) (lf 1171471)) (node (lf 101716973740181) (lf 7084387479601361141788) (lf 101716973740181) (lf 101716973740181)) (node (lf 51133398278219) (lf 1004410478170505224) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846250171) (lf 1098959680723779604) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838675991) (lf 1008926176385433690) (lf 5838675991) (lf 5838675991)) (node (lf 33539064504349) (lf 8265069182209072152622) (lf 33539064504349) (lf 33539064504349)) (node (lf 7047258149) (lf 1004403883919212594) (lf 7047258149) (lf 7047258149)) (node (lf 3187075) (lf 111056849027108) (lf 3187075) (lf 3187075))) (node (node (lf 1564833) (lf 864770301345923088) (lf 1564833) (lf 1564833)) (node (lf 8486466154191170060422) (lf 7379562422871689527354) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 68727060930661) (lf 15570108479) (lf 68727060930661) (lf 68727060930661)) (node (lf 3408183) (lf 1044936275599523896) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1677860873) (lf 3228003) (lf 1044943972181147718) (lf 1677860873)) (node (lf 12953444497) (lf 981894675969933336) (lf 12953444497) (lf 12953444497)) (node (lf 12470512453668972421186) (lf 9298239987019668127816) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 13724936103172250566708) (lf 74772965425160) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1187857) (lf 113262784528408) (lf 1187857) (lf 1187857)) (node (lf 16577405111) (lf 7527172387765978988572) (lf 16577405111) (lf 16577405111)) (node (lf 68725987057741) (lf 122604942229516) (lf 68725987057741) (lf 68725987057741)) (node (lf 141304224719085) (lf 909808494495481876) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84628054252196339615170568) (lf 1008885487810838544) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564855) (lf 837768494790950964) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1004418177973239864) (lf 7047274567) (lf 7047274567)) (node (lf 3490065) (lf 1099005860212703268) (lf 3490065) (lf 3490065))) (node (node (lf 4362346521) (lf 9298140877041540218896) (lf 4362346521) (lf 4362346521)) (node (lf 110514274869385) (lf 9298086856935755857978) (lf 110514274869385) (lf 110514274869385)) (node (lf 139104396091597) (lf 129757338239068) (lf 139104396091597) (lf 139104396091597)) (node (lf 3440961) (lf 129754720993336) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1062960569982206012) (lf 1138821)) (node (lf 15503646855) (lf 810743593928343576) (lf 15503646855) (lf 15503646855)) (node (lf 129207314784459) (lf 8265060184905422045248) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040911023) (lf 74770817515528) (lf 16040911023) (lf 16040911023))) (node (node (lf 11476787339) (lf 3195253) (lf 134156257230956) (lf 11476787339)) (node (lf 837769598330101906) (lf 1008926169741606936) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 48934106587207) (lf 8265123247394833252438) (lf 48934106587207) (lf 48934106587207)) (node (lf 66528440393785) (lf 8560117989505461846028) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10403094675) (lf 107214464286772) (lf 10403094675) (lf 10403094675)) (node (lf 66524279119897) (lf 9298086840443081441308) (lf 66524279119897) (lf 66524279119897)) (node (lf 12986944728738600517664) (lf 105015306240036) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 2056439) (lf 1098976173398310948) (lf 2056439) (lf 2056439))) (node (node (lf 33537319477269) (lf 7895990169053459496976) (lf 33537319477269) (lf 33537319477269)) (node (lf 11953940561512800755778) (lf 8265060178308352278580) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 108807751488355205487820872) (lf 1004418178778546244) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3440927) (lf 101167015591986) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 891820484265033796) (lf 4630618117)) (node (lf 10994736881380318601250) (lf 927840484519739416) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 59928551710733) (lf 981890279936835648) (lf 59928551710733) (lf 59928551710733)) (node (lf 17248952557) (lf 101164197019656) (lf 17248952557) (lf 17248952557))) (node (node (lf 112709673787531) (lf 3416479) (lf 112709673787531) (lf 112709673787531)) (node (lf 33538930286629) (lf 7527082315773431414812) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348761) (lf 14965792828) (lf 53332287348761) (lf 53332287348761)) (node (lf 8389615675) (lf 129751768203276) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182836931262867980292) (lf 105561169879104) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 94905178124558541550600218) (lf 810743598491795502) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990885) (lf 127556167467044) (lf 1990885) (lf 1990885)) (node (lf 8658034785) (lf 891820483057057828) (lf 8658034785) (lf 8658034785))) (node (node (lf 270363) (lf 8855256889685120040976) (lf 270363) (lf 270363)) (node (lf 98531217821732469624815622) (lf 1080962874669400116) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16846266603) (lf 14966931530) (lf 16846266603) (lf 16846266603)) (node (lf 3440943) (lf 129754318340146) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1122439) (lf 3293533) (lf 1044942872669552708) (lf 1122439)) (node (lf 1360147564766552106) (lf 1135009369000722456) (lf 1360147564766552106) (lf 1360147564766552106)) (node (lf 1695823) (lf 8265105225299742343240) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 108860778528776) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 95660598911000) (lf 5301739535) (lf 5301739535)) (node (lf 101167217918100) (lf 8855274910680699322396) (lf 101167217918100) (lf 101167217918100)) (node (lf 138003407790235) (lf 9127583752) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 828743699323617300) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 14429642887) (lf 1135030264486920288) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311925) (lf 981880384332185646) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852564549) (lf 1004413779524010034) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 753700) (lf 3293443) (lf 3293443))) (node (node (lf 1564827) (lf 900799098364952592) (lf 1564827) (lf 1564827)) (node (lf 57729259987013) (lf 8855301948771138011194) (lf 57729259987013) (lf 57729259987013)) (node (lf 13429788193594314408036) (lf 15838576735) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3522871) (lf 107764488110136) (lf 3522871) (lf 3522871)))) (node (node (node (lf 110510650499207) (lf 3211625) (lf 127556905664586) (lf 110510650499207)) (node (lf 1974417) (lf 1135017065582231576) (lf 1974417) (lf 1974417)) (node (lf 14698602707) (lf 8043744298613848326220) (lf 14698602707) (lf 14698602707)) (node (lf 16980549861) (lf 8707908112678497615880) (lf 16980549861) (lf 16980549861))) (node (node (lf 1224988445433233416) (lf 13087211544) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 1515577) (lf 8265042150715703230492) (lf 1515577) (lf 1515577)) (node (lf 12839492374438441861196) (lf 14966423564) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 140754468946156) (lf 129752305074196) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 3959660571) (lf 6420169578360718196752) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 7600923348458071916596) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908967) (lf 1099000916973879352) (lf 1908967) (lf 1908967)) (node (lf 3227925) (lf 8560118005998136262698) (lf 3227925) (lf 3227925))) (node (node (lf 6510092321) (lf 1080943083460100112) (lf 6510092321) (lf 6510092321)) (node (lf 110514207752328) (lf 9298140900131284402234) (lf 110514207752328) (lf 110514207752328)) (node (lf 16980484325) (lf 6789032397843495747592) (lf 16980484325) (lf 16980484325)) (node (lf 3547567) (lf 1098979471933505592) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 15570108476) (lf 1204359)) (node (lf 15436529798) (lf 918829986595848216) (lf 15436529798) (lf 15436529798)) (node (lf 129207314768011) (lf 8043708263219759530048) (lf 129207314768011) (lf 129207314768011)) (node (lf 62129856946281) (lf 74772696563720) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 1062977062656868444) (lf 7453250302387237781643)) (node (lf 1089973376620322962) (lf 123153356161048) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 103367511432038939215151174) (lf 9298167937122211463254) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306077753) (lf 9395732492) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 14161207443) (lf 1008913531397734458) (lf 14161207443) (lf 14161207443)) (node (lf 8120639513) (lf 9298122869240100470812) (lf 8120639513) (lf 8120639513)) (node (lf 17181712606) (lf 12818284580) (lf 17181712606) (lf 17181712606)) (node (lf 2023647) (lf 101160975794212) (lf 2023647) (lf 2023647))) (node (node (lf 51131384569869) (lf 783705508053106704) (lf 51131384569869) (lf 51131384569869)) (node (lf 11953940561512599404548) (lf 7896134304032744914996) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131957033582820) (lf 1044942878508122180) (lf 131957033582820) (lf 131957033582820)) (node (lf 3178789) (lf 11945869362) (lf 3178789) (lf 3178789)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 8560199085085080240196) (lf 9463472261)) (node (lf 12550791339) (lf 1080962874132037656) (lf 12550791339) (lf 12550791339)) (node (lf 59929625468941) (lf 9298167925027583557696) (lf 59929625468941) (lf 59929625468941)) (node (lf 7852679251) (lf 882780298319200264) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537279629) (lf 3359103) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864357) (lf 8264952078723155656732) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769417) (lf 74773166325768) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 1062926485121859596) (lf 8255135803) (lf 8255135803))) (node (node (lf 12147925139) (lf 1080973869248479267) (lf 12147925139) (lf 12147925139)) (node (lf 138001260044443) (lf 864786794020339758) (lf 138001260044443) (lf 138001260044443)) (node (lf 1892547) (lf 1004410480452206634) (lf 1892547) (lf 1892547)) (node (lf 8657838145) (lf 107758314094628) (lf 8657838145) (lf 8657838145))) (node (node (lf 221199) (lf 9297996761853464100880) (lf 221199) (lf 221199)) (node (lf 113812943986823) (lf 7527136373262611120182) (lf 113812943986823) (lf 113812943986823)) (node (lf 16040943787) (lf 1062972121162809418) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 1044932977064869938) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355901063) (lf 3408225) (lf 111063962566726) (lf 13355901063)) (node (lf 16040452267) (lf 963875879145439256) (lf 16040452267) (lf 16040452267)) (node (lf 131405532717255) (lf 8265123239698251857992) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867123) (lf 8560199052099731406856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 107214597963800) (lf 9731956871) (lf 9731956871)) (node (lf 1499191) (lf 7527136358968959959068) (lf 1499191) (lf 1499191)) (node (lf 1126021967331803290) (lf 122604674023432) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 68727329235005) (lf 81369766526996) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48929945346069) (lf 819734300642705424) (lf 48929945346069) (lf 48929945346069)) (node (lf 11658900734477227950108) (lf 1135002771931463726) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 16443580645) (lf 122607492628530) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 115454627168292) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 918813496874467344) (lf 1564815) (lf 1564815)) (node (lf 57729259986953) (lf 8855337977568157040698) (lf 57729259986953) (lf 57729259986953)) (node (lf 13429788193594314358860) (lf 122609640112210) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3522875) (lf 108863999754296) (lf 3522875) (lf 3522875)))) (node (node (node (lf 900799099506311300) (lf 3309933) (lf 14093582418) (lf 900799099506311300)) (node (lf 32439150206995) (lf 1008918473160097816) (lf 32439150206995) (lf 32439150206995)) (node (lf 14698569875) (lf 8265123241897275113548) (lf 14698569875) (lf 14698569875)) (node (lf 2023543) (lf 76969840771084) (lf 2023543) (lf 2023543))) (node (node (lf 9731956873) (lf 918820090991108124) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136309) (lf 7600977378459460927516) (lf 66524279136309) (lf 66524279136309)) (node (lf 12839492374438441746460) (lf 1004400583371014164) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 1056887) (lf 1044916484390453268) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 7379400270195359711248) (lf 6107389979) (lf 6107389979)) (node (lf 12953526433) (lf 8855301945472603127860) (lf 12953526433) (lf 12953526433)) (node (lf 2023655) (lf 778300) (lf 2023655) (lf 2023655)) (node (lf 3375385) (lf 882798991627550762) (lf 3375385) (lf 3375385))) (node (node (lf 12953329809) (lf 819740897712504856) (lf 12953329809) (lf 12953329809)) (node (lf 127556839309448) (lf 9298239979323086733370) (lf 127556839309448) (lf 127556839309448)) (node (lf 1957999) (lf 630578720796672008) (lf 1957999) (lf 1957999)) (node (lf 3260741) (lf 9003056044246666379320) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 107758045659196) (lf 155653)) (node (lf 352291) (lf 927827290380009496) (lf 352291) (lf 352291)) (node (lf 99739700883462732043010058) (lf 8265042170506912530496) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7449731119) (lf 7231790284410349322248) (lf 7449731119) (lf 7449731119))) (node (node (lf 2885787659) (lf 3441009) (lf 15838576728) (lf 2885787659)) (node (lf 102816619602099) (lf 1008919572671741976) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443285653) (lf 1080976068808933452) (lf 16443285653) (lf 16443285653)) (node (lf 16577880279) (lf 1044912086343516172) (lf 16577880279) (lf 16577880279))) (node (node (lf 3422724115) (lf 1008892084880957468) (lf 3422724115) (lf 3422724115)) (node (lf 8120639543) (lf 918820093944234012) (lf 8120639543) (lf 8120639543)) (node (lf 778319) (lf 9932890132) (lf 778319) (lf 778319)) (node (lf 909375) (lf 93464394285092) (lf 909375) (lf 909375))) (node (node (lf 12550627475) (lf 702640714760290320) (lf 12550627475) (lf 12550627475)) (node (lf 614467) (lf 8043681235024925491252) (lf 614467) (lf 614467)) (node (lf 8121032807) (lf 129757338239036) (lf 8121032807) (lf 8121032807)) (node (lf 3522841) (lf 11409260586) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1089541) (lf 3457359) (lf 127550328864828) (lf 1089541)) (node (lf 7046897673) (lf 1080959575597105176) (lf 7046897673) (lf 7046897673)) (node (lf 8634058124478159274122) (lf 8043744292016778559552) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657395039200723052) (lf 93467615510536) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 42333143965709) (lf 3473785) (lf 42333143965709) (lf 42333143965709)) (node (lf 64325255864371) (lf 7379481341585722294300) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 9298167939321234718810) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950812216) (lf 9002893890470824935436) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1220629) (lf 927848738507571264) (lf 1220629) (lf 1220629)) (node (lf 12416630964) (lf 1008892086491807772) (lf 12416630964) (lf 12416630964)) (node (lf 942181) (lf 122609103093796) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 107756703416356) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 88521223348365) (lf 7896017190651223769104) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758931077) (lf 963869284357554228) (lf 13758931077) (lf 13758931077)) (node (lf 1925227) (lf 14966898758) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 107764085456946) (lf 3424553) (lf 3424553)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 127556503011396) (lf 13221666949)) (node (lf 1400973) (lf 1008906378532012056) (lf 1400973) (lf 1400973)) (node (lf 130305886822541) (lf 8043699260418551283784) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577896691) (lf 1062924286098374664) (lf 16577896691) (lf 16577896691))) (node (node (lf 13758472325) (lf 3506559) (lf 13758472325) (lf 13758472325)) (node (lf 64324987297813) (lf 7527091322972686172188) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438467608) (lf 122604673794056) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16846315739) (lf 882786895388770324) (lf 16846315739) (lf 16846315739))) (node (node (lf 810733704834072708) (lf 1008923977362178134) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 35738222026805) (lf 8265060175009817395246) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315726437) (lf 122606955757610) (lf 7315726437) (lf 7315726437)) (node (lf 17248821441) (lf 1044943972181000228) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319067) (lf 8043645186436697161744) (lf 1319067) (lf 1319067)) (node (lf 8486466157489772093634) (lf 927841586850152502) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1941613) (lf 1826904) (lf 1941613) (lf 1941613)) (node (lf 3375413) (lf 945857082320977976) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1677795335) (lf 3539297) (lf 127556637229126) (lf 1677795335)) (node (lf 1581231) (lf 1135012667535654936) (lf 1581231) (lf 1581231)) (node (lf 1071978770998018190) (lf 1008916275747618888) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13724936103172250681396) (lf 129751499767816) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 13892706439) (lf 109964249595928) (lf 13892706439) (lf 13892706439)) (node (lf 101717107957911) (lf 8855301932278463594524) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605901) (lf 1004384090159480844) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672121417788) (lf 8560172037099036901396) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84626873552489231146975240) (lf 927820693310210064) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516143) (lf 7527109350565335220276) (lf 516143) (lf 516143)) (node (lf 1099008067021611204) (lf 1004413779926663224) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3375377) (lf 129749620588580) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 963849493148254224) (lf 4362346525) (lf 4362346525)) (node (lf 12101532535098123534344) (lf 8855355991966666555450) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726093) (lf 127550328922200) (lf 15906726093) (lf 15906726093)) (node (lf 3350935) (lf 12348751928) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548875) (lf 3457353) (lf 13556596796) (lf 548875)) (node (lf 12282355847) (lf 1080949679992307736) (lf 12282355847) (lf 12282355847)) (node (lf 120410416455883) (lf 7600977398250670227520) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040943823) (lf 765686706262540296) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403029131) (lf 3539313) (lf 16375513180) (lf 10403029131)) (node (lf 133603213615283) (lf 1080981565829988376) (lf 133603213615283) (lf 133603213615283)) (node (lf 134154513055892) (lf 963883578008715342) (lf 134154513055892) (lf 134154513055892)) (node (lf 16577650871) (lf 101164465455116) (lf 16577650871) (lf 16577650871))) (node (node (lf 5570256915) (lf 95665565229102) (lf 5570256915) (lf 5570256915)) (node (lf 66524816023605) (lf 8265069172313467502620) (lf 66524816023605) (lf 66524816023605)) (node (lf 1827023) (lf 122605479362580) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 97862440861732) (lf 2105583) (lf 2105583))) (node (node (lf 14698373275) (lf 7379481334988652527632) (lf 14698373275) (lf 14698373275)) (node (lf 1663171) (lf 7600977391653600460852) (lf 1663171) (lf 1663171)) (node (lf 8121098345) (lf 1004413780731969604) (lf 8121098345) (lf 8121098345)) (node (lf 3522845) (lf 93464663097386) (lf 3522845) (lf 3522845)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 134148203970620) (lf 4630585349)) (node (lf 162734700691464) (lf 864790088797028376) (lf 162734700691464) (lf 162734700691464)) (node (lf 42336231399437) (lf 9298122889031309770816) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194349) (lf 9002812823478508863496) (lf 16175194349) (lf 16175194349))) (node (node (lf 9887797112474035109892) (lf 3219847) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 29140480991253) (lf 6862999529118679597084) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 9298240000213807661152) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 9395961868) (lf 2056315) (lf 2056315))) (node (node (lf 10182728842672787832836) (lf 1080969471201927232) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 33539064487979) (lf 1134992876326813724) (lf 33539064487979) (lf 33539064487979)) (node (lf 106994141370981130044981282) (lf 122609640030244) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067553) (lf 127550328635428) (lf 8658067553) (lf 8658067553))) (node (node (lf 87971467575436) (lf 810727105817378832) (lf 87971467575436) (lf 87971467575436)) (node (lf 98531217821735768226848834) (lf 8855446060660679245876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7315742763) (lf 1044943978019749958) (lf 7315742763) (lf 7315742763)) (node (lf 3309867) (lf 11946098738) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9666409158693288476679) (lf 3178845) (lf 107758314258500) (lf 9666409158693288476679)) (node (lf 15839084684) (lf 918836583665713176) (lf 15839084684) (lf 15839084684)) (node (lf 129756131049612) (lf 9298077857433082495048) (lf 129756131049612) (lf 129756131049612)) (node (lf 16577880275) (lf 882780299929878536) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973579) (lf 864770297587589136) (lf 1140973579) (lf 1140973579)) (node (lf 134702591025331) (lf 7379535384781250838556) (lf 134702591025331) (lf 134702591025331)) (node (lf 104576584825608357357961242) (lf 891817738707189768) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846119099) (lf 97866467393556) (lf 16846119099) (lf 16846119099))) (node (node (lf 12282159251) (lf 119859854639194) (lf 12282159251) (lf 12282159251)) (node (lf 68723570860085) (lf 927837188803641390) (lf 68723570860085) (lf 68723570860085)) (node (lf 7852630117) (lf 122607492366386) (lf 7852630117) (lf 7852630117)) (node (lf 3219847) (lf 1062960569982205988) (lf 3219847) (lf 3219847))) (node (node (lf 1826977) (lf 9298023783451228373008) (lf 1826977) (lf 1826977)) (node (lf 8486466157489704943750) (lf 7527136375461634375738) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129722662989) (lf 15570821224) (lf 62129722662989) (lf 62129722662989)) (node (lf 3424567) (lf 1062950674377441336) (lf 3424567) (lf 3424567)))) (node (node (node (lf 40133852274697) (lf 3260771) (lf 1062958370959065158) (lf 40133852274697)) (node (lf 16174817455) (lf 1008916274136809496) (lf 16174817455) (lf 16174817455)) (node (lf 12470404365078690807826) (lf 1135017065582624840) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16980549875) (lf 1044909887320686600) (lf 16980549875) (lf 16980549875))) (node (node (lf 9346855575561) (lf 117660831105048) (lf 9346855575561) (lf 9346855575561)) (node (lf 12282388631) (lf 7600959364060951412764) (lf 12282388631) (lf 12282388631)) (node (lf 53332555702301) (lf 1004410478438940684) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609606975724) (lf 9932832788) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84628054252200188107210760) (lf 1080943082922508304) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564847) (lf 9297996781644673400884) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 122607895248952) (lf 16040927463) (lf 16040927463)) (node (lf 3522833) (lf 1099008059235991588) (lf 3522833) (lf 3522833))) (node (node (lf 6509830169) (lf 8855446040869469945872) (lf 6509830169) (lf 6509830169)) (node (lf 128106595147913) (lf 8265105217603160948794) (lf 128106595147913) (lf 128106595147913)) (node (lf 16980517101) (lf 134155384815708) (lf 16980517101) (lf 16980517101)) (node (lf 3473729) (lf 134152767569976) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 14093533244) (lf 1204357)) (node (lf 12215238790) (lf 819750793317302296) (lf 12215238790) (lf 12215238790)) (node (lf 120410282221707) (lf 8855355995265201438784) (lf 120410282221707) (lf 120410282221707)) (node (lf 16040714415) (lf 882780298319003656) (lf 16040714415) (lf 16040714415))) (node (node (lf 11476885643) (lf 3277173) (lf 115454895652946) (lf 11476885643)) (node (lf 1089973376620331187) (lf 119854821228568) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 65426915254343) (lf 981902374564741206) (lf 65426915254343) (lf 65426915254343)) (node (lf 70926621122649) (lf 9002839847275296391180) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 12013707411) (lf 1135014320561684532) (lf 12013707411) (lf 12013707411)) (node (lf 4362543129) (lf 8043744272225569259548) (lf 4362543129) (lf 4362543129)) (node (lf 106390194929471084095537184) (lf 122607492284452) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2056431) (lf 101159096746020) (lf 2056431) (lf 2056431))) (node (node (lf 33537050976269) (lf 8043564121643404345360) (lf 33537050976269) (lf 33537050976269)) (node (lf 11953832472922519257092) (lf 8855355988668131672116) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 132506789404873) (lf 107758515585092) (lf 132506789404873) (lf 132506789404873)) (node (lf 3473695) (lf 8560118010396182773810) (lf 3473695) (lf 3473695)))) (node (node (node (lf 2483200005) (lf 3342675) (lf 8707755023276515573828) (lf 2483200005)) (node (lf 10994736874783047434250) (lf 963869282075574296) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625468997) (lf 9298140903429819285568) (lf 59929625468997) (lf 59929625468997)) (node (lf 17248952553) (lf 828737104132898824) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537246859) (lf 3473789) (lf 10537246859) (lf 10537246859)) (node (lf 33538930286613) (lf 7600869292068403839004) (lf 33538930286613) (lf 33538930286613)) (node (lf 66526426882121) (lf 1004379691844468744) (lf 66526426882121) (lf 66526426882121)) (node (lf 8255332443) (lf 134149814779916) (lf 8255332443) (lf 8255332443))) (node (node (lf 10182836931263069331460) (lf 107215269593152) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 102816351084699) (lf 9297969756748374245422) (lf 102816351084699) (lf 102816351084699)) (node (lf 1876163) (lf 129749620613156) (lf 1876163) (lf 1876163)) (node (lf 8658034753) (lf 909834881834975268) (lf 8658034753) (lf 8658034753))) (node (node (lf 270359) (lf 819734305072136208) (lf 270359) (lf 270359)) (node (lf 98531217821735768159698950) (lf 9298239976024551850036) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726091) (lf 122609103208522) (lf 15906726091) (lf 15906726091)) (node (lf 3457327) (lf 134152364916786) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355786375) (lf 3342685) (lf 1062957271447470148) (lf 13355786375)) (node (lf 11142328850567594852366) (lf 900825483422728216) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12322920488879339945998) (lf 8855401035659521736776) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16309182643) (lf 891787498916200456) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301723147) (lf 95662008287256) (lf 5301723147) (lf 5301723147)) (node (lf 134152768102578) (lf 837755300651417628) (lf 134152768102578) (lf 134152768102578)) (node (lf 1126021967331868874) (lf 945830694914506760) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 68727732019293) (lf 101165002326036) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 14429905047) (lf 702640708586242064) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 8855446057362144362542) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564517) (lf 11946156082) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 15570108452) (lf 3318163) (lf 3318163))) (node (node (lf 1826971) (lf 9298059812248247402512) (lf 1826971) (lf 1826971)) (node (lf 40136939708425) (lf 864793391090106426) (lf 40136939708425) (lf 40136939708425)) (node (lf 13429734148749317144652) (lf 15839518828) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3359035) (lf 882806688208945208) (lf 3359035) (lf 3359035)))) (node (node (node (lf 110510650499205) (lf 3178861) (lf 129755928952906) (lf 110510650499205)) (node (lf 131954281660560) (lf 927853678659469336) (lf 131954281660560) (lf 131954281660560)) (node (lf 16309215443) (lf 8265105227498765598796) (lf 16309215443) (lf 16309215443)) (node (lf 16980549813) (lf 9003056017858387312648) (lf 16980549813) (lf 16980549813))) (node (node (lf 1224996691971784716) (lf 878300893853155356) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 35737953558581) (lf 8855337961075482624028) (lf 35737953558581) (lf 35737953558581)) (node (lf 12839366271999406604316) (lf 122604942458892) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 139105000128748) (lf 134150351650836) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 6107144219) (lf 6641530507245635469328) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 7896071253637961613364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16040911047) (lf 122608700391484) (lf 16040911047) (lf 16040911047)) (node (lf 3277077) (lf 882798990016872490) (lf 3277077) (lf 3277077))) (node (node (lf 10805813393) (lf 9298239956233342550032) (lf 10805813393) (lf 10805813393)) (node (lf 1044945627757707400) (lf 1008908579166224442) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15906676941) (lf 630578718649188360) (lf 15906676941) (lf 15906676941)) (node (lf 3178821) (lf 1044936275599786040) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597575) (lf 3490125) (lf 15838576700) (lf 1597575)) (node (lf 126456052433030) (lf 927837185984806936) (lf 126456052433030) (lf 126456052433030)) (node (lf 8634058124478226456770) (lf 8265069192104676802624) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 70926084186217) (lf 74772964999176) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1155085) (lf 3375481) (lf 1099008059235991644) (lf 1155085)) (node (lf 1482805) (lf 1135030259721961496) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1080981566367072342) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528305946681) (lf 76971720015884) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 12013756563) (lf 107214866939962) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 8265123215508996046876) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101313184) (lf 14965768228) (lf 15101313184) (lf 15101313184)) (node (lf 2023615) (lf 101161244229668) (lf 2023615) (lf 2023615))) (node (node (lf 85837127537679366701088780) (lf 9297942718657935556624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 13758963909) (lf 927840487338524724) (lf 13758963909) (lf 13758963909)) (node (lf 1080992019110461640) (lf 1062972120760156228) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3227941) (lf 97862440943666) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3178841) (lf 9002920942854914785348) (lf 10000343173)) (node (lf 12550758539) (lf 98964099989528) (lf 12550758539) (lf 12550758539)) (node (lf 12249124504285601103884) (lf 1080969471739166784) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7852679219) (lf 9127297032) (lf 7852679219) (lf 7852679219))) (node (node (lf 112710479126669) (lf 3383707) (lf 112710479126669) (lf 112710479126669)) (node (lf 64325255864341) (lf 8855247889082935050268) (lf 64325255864341) (lf 64325255864341)) (node (lf 53332287234073) (lf 122604673597448) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599027) (lf 1044912086343974924) (lf 16980599027) (lf 16980599027))) (node (node (lf 99516339626117) (lf 109964249989192) (lf 99516339626117) (lf 99516339626117)) (node (lf 855786745484361882) (lf 7527172397661583638574) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1990891) (lf 1004411579963850794) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 1044942872669356068) (lf 17249050865) (lf 17249050865))) (node (node (lf 778267) (lf 7379562399781945344016) (lf 778267) (lf 778267)) (node (lf 127008023060679) (lf 7600923349557583544374) (lf 127008023060679) (lf 127008023060679)) (node (lf 16846250187) (lf 1099000918181838922) (lf 16846250187) (lf 16846250187)) (node (lf 3227955) (lf 1098976173398655026) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1630343) (lf 3440993) (lf 8560199086184591867974) (lf 1630343)) (node (lf 1433743) (lf 981890277923356696) (lf 1433743) (lf 1433743)) (node (lf 131405532684431) (lf 8855419050058031251528) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867109) (lf 115457848393736) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 13892722831) (lf 107214866432024) (lf 13892722831) (lf 13892722831)) (node (lf 11437512784544570728498) (lf 7600923335263932383260) (lf 11437512784544570728498) (lf 11437512784544570728498)) (node (lf 9224371956382669815962) (lf 122604674056200) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68726792364093) (lf 1044916484390223892) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 31337759285257) (lf 837748699420622864) (lf 31337759285257) (lf 31337759285257)) (node (lf 11658900736126696718364) (lf 7084369478396991160372) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15638241477) (lf 1044940128856637490) (lf 15638241477) (lf 15638241477)) (node (lf 3244301) (lf 6174736420) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627507527822) (lf 9298077826646756917264) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 57730333745221) (lf 9298059835337991585850) (lf 57730333745221) (lf 57730333745221)) (node (lf 139104396091627) (lf 1044950569250971730) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178813) (lf 8560181064089500958776) (lf 3178813) (lf 3178813)))) (node (node (node (lf 109960357789828) (lf 3342701) (lf 14093615186) (lf 109960357789828)) (node (lf 92484965266054652776169490) (lf 1080976068271767576) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 8929206034056095482002) (lf 981896877006602316) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8121147507) (lf 882782497342259212) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731940489) (lf 918820090991370268) (lf 9731940489) (lf 9731940489)) (node (lf 4362543159) (lf 7896125283639350624284) (lf 4362543159) (lf 4362543159)) (node (lf 1826911) (lf 122605479100436) (lf 1826911) (lf 1826911)) (node (lf 1056879) (lf 1062930883168403476) (lf 1056879) (lf 1056879))) (node (node (lf 10537361555) (lf 7526974222785304559632) (lf 10537361555) (lf 10537361555)) (node (lf 17248559289) (lf 864790092555223092) (lf 17248559289) (lf 17248559289)) (node (lf 1892551) (lf 122609640030268) (lf 1892551) (lf 1892551)) (node (lf 3408153) (lf 8560172049193664806954) (lf 3408153) (lf 3408153))) (node (node (lf 15100813457) (lf 837755296490422296) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1135009369001230394) (lf 1663051) (lf 1663051)) (node (lf 7584211051) (lf 8559919828922833928200) (lf 7584211051) (lf 7584211051)) (node (lf 3293509) (lf 9003074058645175894072) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 90119) (lf 3260743) (lf 107758314094652) (lf 90119)) (node (lf 417827) (lf 963856087935844376) (lf 417827) (lf 417827)) (node (lf 99740291179273090748661770) (lf 8855337980866691924032) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194347) (lf 81372987424776) (lf 16175194347) (lf 16175194347))) (node (node (lf 5033271307) (lf 3457393) (lf 16375513176) (lf 5033271307)) (node (lf 100617462112403) (lf 113257751363608) (lf 100617462112403) (lf 100617462112403)) (node (lf 16376283332) (lf 9298239989218691383372) (lf 16376283332) (lf 16376283332)) (node (lf 16577880247) (lf 1062926485121433612) (lf 16577880247) (lf 16577880247))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136281) (lf 9298077833243826683932) (lf 66524279136281) (lf 66524279136281)) (node (lf 1843423) (lf 14966489108) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 828760191729549348) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14698111123) (lf 9297861653864642740240) (lf 14698111123) (lf 14698111123)) (node (lf 680003) (lf 8265042163909842763828) (lf 680003) (lf 680003)) (node (lf 66528037642341) (lf 134155384815676) (lf 66528037642341) (lf 66528037642341)) (node (lf 3375389) (lf 127554758180906) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3490127) (lf 129749620555836) (lf 872488965)) (node (lf 162731479302152) (lf 95665565057048) (lf 162731479302152) (lf 162731479302152)) (node (lf 1679437) (lf 8265105220901695832128) (lf 1679437) (lf 1679437)) (node (lf 1657395039200723048) (lf 8560054936911655288840) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9887580933094851559428) (lf 3506553) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538661834789) (lf 7527055294175667142684) (lf 33538661834789) (lf 33538661834789)) (node (lf 999917328870719638) (lf 1080983765390327898) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643491687329514818043960) (lf 108861046964236) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 15944596496403) (lf 981891934036115520) (lf 15944596496403) (lf 15944596496403)) (node (lf 12886417590) (lf 9298167905236374257692) (lf 12886417590) (lf 12886417590)) (node (lf 876647) (lf 1564708) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 491556) (lf 2105473) (lf 2105473))) (node (node (lf 720662262378037388) (lf 8043591143241168617488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412634141899923931268) (lf 8265123228703135580212) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449976939) (lf 1004418178912763974) (lf 7449976939) (lf 7449976939)) (node (lf 3162411) (lf 882803389405626418) (lf 3162411) (lf 3162411)))) (node (node (node (lf 882786900221427845) (lf 3440987) (lf 129755526299716) (lf 882786900221427845)) (node (lf 1941675) (lf 1080963973643681816) (lf 1941675) (lf 1941675)) (node (lf 129756131049668) (lf 8265060189303468556360) (lf 129756131049668) (lf 129756131049668)) (node (lf 16846332147) (lf 7305793433487435923464) (lf 16846332147) (lf 16846332147))) (node (node (lf 13758603405) (lf 3539327) (lf 13758603405) (lf 13758603405)) (node (lf 93091568025198314593337380) (lf 8855256896282189807644) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12691900403601495359512) (lf 882810539452432392) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16846315707) (lf 9932406804) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 117660831383638) (lf 1237015) (lf 1237015)) (node (lf 35738222026781) (lf 8855355985369596788782) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 1044940128319766570) (lf 7852597349) (lf 7852597349)) (node (lf 1157563658807279808) (lf 13556596772) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 1319063) (lf 8265006115321614434320) (lf 1319063) (lf 1319063)) (node (lf 7896134315035445444742) (lf 8855401025763917086774) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 68727060930667) (lf 778332) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391797) (lf 101160975827000) (lf 3391797) (lf 3391797)))) (node (node (node (lf 13745036271621) (lf 3162467) (lf 129755660517446) (lf 13745036271621)) (node (lf 1433745) (lf 918844280247222296) (lf 1433745) (lf 1433745)) (node (lf 8781650092016033906830) (lf 9298167929425630068808) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13724918087124272316468) (lf 134149546344456) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 13892968591) (lf 112155286593560) (lf 13892968591) (lf 13892968591)) (node (lf 135802102669491) (lf 864776898415689756) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398229021) (lf 122604942032908) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792886373586534460) (lf 108861583835156) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 84628054144109948558278664) (lf 963849490866044944) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1581247) (lf 8264979113515059462196) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 12348809272) (lf 1892455) (lf 1892455)) (node (lf 3440913) (lf 134148203970596) (lf 3440913) (lf 3440913))) (node (node (lf 6509830173) (lf 9298122862643030704144) (lf 6509830173) (lf 6509830173)) (node (lf 12101532535098123517960) (lf 918836586618650682) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132507057823949) (lf 129757338239064) (lf 132507057823949) (lf 132507057823949)) (node (lf 3375425) (lf 12348784696) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539273) (lf 111056580591676) (lf 77978150488493595035746308)) (node (lf 15503646895) (lf 85769960259608) (lf 15503646895) (lf 15503646895)) (node (lf 129206509478091) (lf 7896125303430559924288) (lf 129206509478091) (lf 129206509478091)) (node (lf 16040943791) (lf 801715503818375176) (lf 16040943791) (lf 16040943791))) (node (node (lf 11476770955) (lf 3539315) (lf 129757942218856) (lf 11476770955)) (node (lf 102816619585683) (lf 117655797940248) (lf 102816619585683) (lf 102816619585683)) (node (lf 16376168596) (lf 1008919574282502222) (lf 16376168596) (lf 16376168596)) (node (lf 1112522164304265398) (lf 828739303156154380) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 5570453523) (lf 107214061633582) (lf 5570453523) (lf 5570453523)) (node (lf 3825639449) (lf 8855364982673246896156) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 1044916484390510612) (lf 1843297) (lf 1843297)) (node (lf 2105567) (lf 97862709297188) (lf 2105567) (lf 2105567))) (node (node (lf 8043618171440365453450) (lf 7527055287578597376016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1728707) (lf 7896125296833490157620) (lf 1728707) (lf 1728707)) (node (lf 7584161865) (lf 13154115652) (lf 7584161865) (lf 7584161865)) (node (lf 3359007) (lf 1044928579018358826) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 1099005860212703292) (lf 1409392645)) (node (lf 1333122668064702472) (lf 900818886352863256) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 59929625469003) (lf 8265123235300205346880) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194345) (lf 828737102253850632) (lf 16175194345) (lf 16175194345))) (node (node (lf 9887797112474236461060) (lf 3375485) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 64324987412517) (lf 7084360458003596869660) (lf 64324987412517) (lf 64324987412517)) (node (lf 53332287348809) (lf 1135030259722158176) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615731) (lf 9395994636) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182836931263069331474) (lf 1080971125838446656) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 94905178124558541550665770) (lf 7084360467899201519662) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1892581) (lf 14965997604) (lf 1892581) (lf 1892581)) (node (lf 8658067521) (lf 129749620326436) (lf 8658067521) (lf 8658067521))) (node (node (lf 86321998758028) (lf 9297969740255699828752) (lf 86321998758028) (lf 86321998758028)) (node (lf 98530627489893313900199942) (lf 1008905280631341108) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7181262891) (lf 1099000917913403462) (lf 7181262891) (lf 7181262891)) (node (lf 3326251) (lf 11946131506) (lf 3326251) (lf 3326251)))) (node (node (node (lf 9597689991) (lf 3244381) (lf 1044942872669519940) (lf 9597689991)) (node (lf 1433647) (lf 1008908577555300376) (lf 1433647) (lf 1433647)) (node (lf 1062962225558880396) (lf 8855365006862502707272) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16577880243) (lf 8560172030501967134728) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 864770297789153296) (lf 1140973575) (lf 1140973575)) (node (lf 134702322573461) (lf 7527109337371195686940) (lf 134702322573461) (lf 134702322573461)) (node (lf 104576584825608357357895706) (lf 1004411577682149384) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 9298289549712696230074) (lf 8560090972305744085012) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642899) (lf 1135026965952036954) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 8265105211006091182126) (lf 68723570860061) (lf 68723570860061)) (node (lf 7315693637) (lf 1004410480989077554) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 14093533220) (lf 3227907) (lf 3227907))) (node (node (lf 1269911) (lf 7527172381168909221904) (lf 1269911) (lf 1269911)) (node (lf 1646665) (lf 7600923351756606799930) (lf 1646665) (lf 1646665)) (node (lf 68727060930637) (lf 15570108511) (lf 68727060930637) (lf 68727060930637)) (node (lf 3473719) (lf 1098979471933276216) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4899086345) (lf 3309923) (lf 13556711498) (lf 4899086345)) (node (lf 1581201) (lf 1080973869248479256) (lf 1581201) (lf 1581201)) (node (lf 12470512451469747699730) (lf 7896134317226884448332) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 139104664576181) (lf 1062924286098604040) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10035172900632860393480) (lf 119859854393368) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 16577388723) (lf 7896107269240841109532) (lf 16577388723) (lf 16577388723)) (node (lf 68725987057693) (lf 1004411577950584844) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606975724) (lf 9932865556) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 84628054252200188107194376) (lf 79172890460176) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1581121) (lf 7379562419573154644020) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 122607895281720) (lf 16577798375) (lf 16577798375)) (node (lf 3178773) (lf 828755793951522858) (lf 3178773) (lf 3178773))) (node (node (lf 4362346513) (lf 1008885489422041104) (lf 4362346513) (lf 4362346513)) (node (lf 128106595131529) (lf 8855401027962940342330) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175177933) (lf 1099008066416705644) (lf 16175177933) (lf 16175177933)) (node (lf 3506497) (lf 8560235107285029503032) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1597573) (lf 3260747) (lf 720956) (lf 1597573)) (node (lf 15436529838) (lf 864786790262095896) (lf 15436529838) (lf 15436529838)) (node (lf 129207314800843) (lf 918839885153534016) (lf 129207314800843) (lf 129207314800843)) (node (lf 8855513644349823500462) (lf 891787497707962376) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13624369291) (lf 3309941) (lf 129749620588632) (lf 13624369291)) (node (lf 1089971177462849682) (lf 1135026961187029016) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 65426915254295) (lf 8855446079352376918102) (lf 65426915254295) (lf 65426915254295)) (node (lf 70926621122617) (lf 882782497342455820) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 14161191059) (lf 878307492667850806) (lf 14161191059) (lf 14161191059)) (node (lf 8120705081) (lf 8265105201110486532124) (lf 8120705081) (lf 8120705081)) (node (lf 12987084341976450695200) (lf 105015708942372) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056415) (lf 882806686598234148) (lf 2056415) (lf 2056415))) (node (node (lf 51129237020685) (lf 8264925050528321617936) (lf 51129237020685) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 918833288083767348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 122608700555332) (lf 132506789388489) (lf 132506789388489)) (node (lf 3490079) (lf 9002839868166017318962) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 111063828348996) (lf 4630683653)) (node (lf 10994736881380117200906) (lf 981883680853491736) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132458639373) (lf 8855446067257749012544) (lf 51132458639373) (lf 51132458639373)) (node (lf 1153054011731837160) (lf 828737104401334280) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13758472331) (lf 3506557) (lf 13758472331) (lf 13758472331)) (node (lf 64325524332597) (lf 7896017197248293535772) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106505241) (lf 666607518017028104) (lf 48934106505241) (lf 48934106505241)) (node (lf 8255332411) (lf 76971988680716) (lf 8255332411) (lf 8255332411))) (node (node (lf 99516339626131) (lf 1135014321366990912) (lf 99516339626131) (lf 99516339626131)) (node (lf 138001260109995) (lf 7527109347266800336942) (lf 138001260109995) (lf 138001260109995)) (node (lf 1925351) (lf 134155384815652) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 13153894436) (lf 8657969249) (lf 8657969249))) (node (node (lf 270351) (lf 7084387473004291375120) (lf 270351) (lf 270351)) (node (lf 118211393167559) (lf 1135006070466347060) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906726059) (lf 122609103241290) (lf 15906726059) (lf 15906726059)) (node (lf 3506479) (lf 945853784188928050) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1171591) (lf 3318163) (lf 8707908145663846449220) (lf 1171591)) (node (lf 1360147564766552078) (lf 918839882200645656) (lf 1360147564766552078) (lf 1360147564766552078)) (node (lf 12322920488879339913230) (lf 963880279473832008) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9224480056519836713138) (lf 8707754990291166740488) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 107214061027352) (lf 5301985295) (lf 5301985295)) (node (lf 134152566751380) (lf 9297996768450533867548) (lf 134152566751380) (lf 134152566751380)) (node (lf 999919527894007962) (lf 1004418174752014344) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 68727329366109) (lf 882786895388966932) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 963870385950048390) (lf 783705503086870544) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570810909) (lf 1008901982096457774) (lf 68723570810909) (lf 68723570810909)) (node (lf 6778560549) (lf 1004418177570586674) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 15838576676) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 7896125277042280857616) (lf 1237135) (lf 1237135)) (node (lf 57730333745223) (lf 9298023806540972556346) (lf 57730333745223) (lf 57730333745223)) (node (lf 13429788193594314408012) (lf 16375513183) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3391803) (lf 8560172056890246201400) (lf 3391803) (lf 3391803)))) (node (node (node (lf 79174032212100) (lf 3244397) (lf 134153975529546) (lf 79174032212100)) (node (lf 1466419) (lf 963882476215304216) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 8855401037858544992332) (lf 14430134419) (lf 14430134419)) (node (lf 16443547829) (lf 81373255860236) (lf 16443547829) (lf 16443547829))) (node (node (lf 1224996691971784712) (lf 864776894858919964) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 3825655861) (lf 900805695434719260) (lf 3825655861) (lf 3825655861)) (node (lf 12839492374438441861148) (lf 1044957718492545036) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 140754468897004) (lf 945837291514511380) (lf 140754468897004) (lf 140754468897004))) (node (node (lf 3959644179) (lf 6862891436130552741904) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601568) (lf 8043645206227906461748) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1958119) (lf 122608834625596) (lf 1958119) (lf 1958119)) (node (lf 3293461) (lf 107763548586026) (lf 3293461) (lf 3293461))) (node (node (lf 12953329821) (lf 783712100156669976) (lf 12953329821) (lf 12953329821)) (node (lf 1044945627757707400) (lf 9298167921729048674362) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16980484301) (lf 76974940848136) (lf 16980484301) (lf 16980484301)) (node (lf 3195205) (lf 1062950674377703480) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 16375513148) (lf 1204363)) (node (lf 3825508361) (lf 963865983540641816) (lf 3825508361) (lf 3825508361)) (node (lf 8043708269824413548682) (lf 8855365002464456196160) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132323242088) (lf 1044909887320260616) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 42332338626571) (lf 3408249) (lf 42332338626571) (lf 42332338626571)) (node (lf 33538930286643) (lf 131949449314328) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038939215052822) (lf 9298239994716249522262) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66527500640313) (lf 1062926485121630220) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161240211) (lf 900827140743299136) (lf 14161240211) (lf 14161240211)) (node (lf 105565532897460) (lf 981870488727535644) (lf 105565532897460) (lf 105565532897460)) (node (lf 140752589668512) (lf 107764957872164) (lf 140752589668512) (lf 140752589668512)) (node (lf 1958111) (lf 1044936275599491108) (lf 1958111) (lf 1958111))) (node (node (lf 85837127663781805736280084) (lf 7084360451406527102992) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15369576645) (lf 9298086853637220974644) (lf 15369576645) (lf 15369576645)) (node (lf 128108541542600) (lf 1099000917779185732) (lf 128108541542600) (lf 128108541542600)) (node (lf 3260709) (lf 97862709379122) (lf 3260709) (lf 3260709)))) (node (node (node (lf 13221568645) (lf 3211609) (lf 115461874925636) (lf 13221568645)) (node (lf 15772115115) (lf 1135006070465789976) (lf 15772115115) (lf 15772115115)) (node (lf 130305886871749) (lf 9298239982621621616704) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986896947) (lf 74772696760328) (lf 7986896947) (lf 7986896947))) (node (node (lf 13758505101) (lf 3408255) (lf 13758505101) (lf 13758505101)) (node (lf 33538661720085) (lf 810733702887145500) (lf 33538661720085) (lf 33538661720085)) (node (lf 66526963769369) (lf 860285394489851912) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 9003074034455920082956) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312389) (lf 981896882039767116) (lf 10537312389) (lf 10537312389)) (node (lf 1126004372998078634) (lf 8265042160611307880494) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1925315) (lf 1004413778987139114) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 1062957271447273508) (lf 17249050849) (lf 17249050849))) (node (node (lf 188431) (lf 7527136352371890192400) (lf 188431) (lf 188431)) (node (lf 118210990497927) (lf 864791192066850870) (lf 118210990497927) (lf 118210990497927)) (node (lf 16846250155) (lf 14093639762) (lf 16846250155) (lf 16846250155)) (node (lf 3277107) (lf 882806686598266936) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1122313) (lf 3473761) (lf 115462009143366) (lf 1122313)) (node (lf 1958063) (lf 1008911876090232856) (lf 1958063) (lf 1958063)) (node (lf 1071978770998051014) (lf 981894677983346760) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 68727597867061) (lf 9127526408) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222795) (lf 105557411520536) (lf 11745222795) (lf 11745222795)) (node (lf 93696104730989123407855638) (lf 7896071240443822080028) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 53332555817037) (lf 1044940126038065160) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852675792889672658419804) (lf 1098959680723976212) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 48929945329673) (lf 864770297587499024) (lf 48929945329673) (lf 48929945329673)) (node (lf 532543) (lf 819754096281436212) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 1099000916571226162) (lf 16443613413) (lf 16443613413)) (node (lf 3260685) (lf 127550328864804) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 8855364976076177129488) (lf 1318945) (lf 1318945)) (node (lf 48933166948361) (lf 7600977394952135344186) (lf 48933166948361) (lf 48933166948361)) (node (lf 132507057873101) (lf 1062972121699680338) (lf 132507057873101) (lf 132507057873101)) (node (lf 3244349) (lf 111063023042616) (lf 3244349) (lf 3244349)))) (node (node (node (lf 109960827576454) (lf 3285391) (lf 127557442535506) (lf 109960827576454)) (node (lf 92487031319406406334308386) (lf 112158239719448) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 16443400389) (lf 9298140910026889052236) (lf 16443400389) (lf 16443400389)) (node (lf 8121147495) (lf 909804095509135372) (lf 8121147495) (lf 8121147495))) (node (node (lf 10805715081) (lf 918841536836894748) (lf 10805715081) (lf 10805715081)) (node (lf 35737953558553) (lf 8043699236229295472668) (lf 35737953558553) (lf 35737953558553)) (node (lf 794719) (lf 1004410478975811604) (lf 794719) (lf 794719)) (node (lf 1007735) (lf 828755793682972708) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 8043483056850111528976) (lf 10537361547) (lf 10537361547)) (node (lf 1153027620231119008) (lf 9298023803242437673012) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1908841) (lf 14965997628) (lf 1908841) (lf 1908841)) (node (lf 3424537) (lf 111062083518506) (lf 3424537) (lf 3424537))) (node (node (lf 15101075617) (lf 864776894657298456) (lf 15101075617) (lf 15101075617)) (node (lf 50033081294923) (lf 7527172407557188288576) (lf 50033081294923) (lf 50033081294923)) (node (lf 7584211047) (lf 666607514057605128) (lf 7584211047) (lf 7584211047)) (node (lf 3342661) (lf 909834881834975292) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p29791 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f48a847918f22070a8ecc1072341475e2ad859b23ab14e433c47a591461e9241dc86310751f3645187cca397472c33351d384760cf28e8c181034d473e01b91cd8cce0e648e5c7fd112d47263bb8896a38f015c0718218a38b062c04051c380a601741fb51c180ba15f41e646bd8d861af414d40e381c6037c011439987020e628dfc53b003a08628dec4ff0e761452853c189214d46ee0b9819ea373062c06c81dca36f15642cf478d8fe61e328dac6c3067d146627f85188c1315cc2cf46078c12181c2a151b390ba228645188a09c130c6c1828317148137ee05d81ae9beb390c6fe81951c1537c66fa8dfb0332066c6f84dfb9c1206546fd4e038ae6166a6face031bea065c72051b180a646be01e80769d5710ac21c8eaaa3430e0401b813122f20e628cfd1a1233d46b62858689077a12aa4e9ca7100d6274a8d5c38d0b82150a8d4c57304da166a8d3ca9b00d627ba8d2c53b003a086a1a0c3690681468e02980768f5f1f943d751a1862a0c0c5df519f94920bf4531519d802e007403b519b803601da8ccc1890685465e029821aa32b15ec2bb8724a32708ec19f4281840e0a028c8c6c306812f9e60b8b05068e2f9a889c73d22250dfe3a0837ea18f15cc10b47b1a18e1ec28c7c0d104ad0d0e1b48342a31b0da43618342a31706040d646138e52197c371460f8c26183c2a144c78926131a8c4c205010a08da28fc7430a3d40ce8c4904f07b640ca8c4c3e107aa41aa8c3c4c118a5461625c84b3096e31925afc3e10a920e625aec7a70eb50bd617a9185230e2d7418c8b5ea30f0bfc1838b7ca30b0bd451e8a2b060228b28c1c72b0dc54156218842d20a94606019839aa2ff0da4323864b067d45f61028089046d0e6e2a7839a8ffb215c3fe477790ae1dda8bdc6350c5e1c928bcc7ff0ef31f943bc46cf8a6e14e436750b38afa42ca8bbc3670e8a07fc1bf51758e821bca8b9c60306ca034412a5171916222cc441516f8e5e0dd28b6c4ff0e6e145a37bc0c7017602d437b8057004545ae2a6802b21f9441e2a69106a2d315442d68205010a440411a91678f4e1e6a8b2c63d020a04c414091638f761dba8b0c38b0a1a142c1e6515f8e8a45628aec15f0261456e04482348f7722ac3dd51598a0e07fc28f5157a2ae411c2a99092a2af15342a79048a2ab048423e42df86c60b7a88dc35f2235454e0168396a2a301748a7c25f0431453617190b2a297410421a9080883f024420f5149830605fc20f511d86be1cdc88e912d0fce076e45e87b08397072c0ed8100a28f13fc28b819d228b216c8a1c8b30f1144663419118a283189c863881ea27f1afc35e8542a26344fc8239131206d44fe89f842d08563aca89fd07508723aa289ece491cca10ac72c513b86ce0dfa89cc55b0b3544de0dd80f4a26b1b04379513382ea133a898c43308563a82897c6030c4d44b6301825688c714340738462a257024421151298d8a11e426c51279c92399421c8df6a24b449482384371d65449621a843b1d41448e757908b0872410a890c4ff03e6446c28b911f8fde21864318860a23b0d8c17e911b83e60de288cc3630c06095c0df82e0a22f1aec0bd8330a22b0da436591138c0e1c92888c045074d06c632a8121052d06be0d781c50361441629691050bb1443e04a853b0a6e090c0c28022a21b1cf4376510b90ee1e72884c6d7087617621c9c3810725441e36c85d8a20b21d44558866a2071b5c3345101840600c410550ff832204ca87ec20321f70b0410550f987020e6a87bc5ad0ba943d636c85d6a1e70e5c878c5d921df1fe443bc89b10ed43b616090eb8db219a23a8c751112a19a2874c68d02aa0bc2873c107026543962aa82c50415438e3468155095143861c3863b020e11c23bac87f0ee9437e02183a6a1bb065c21d80aea1b7052c340816d0d52229e3c18863114d020636084d880ff0204008807ea1b3141c28f50d1871a434286bc57305d2176e02c821a8baf176c29185d6a1ab43340a250d38b5610bc2ec50d18b82026421050cf8d960cfa866c11302220772231c61508c54286286861508cd1bde0d181a5016a077408890a08deb1bd438486f6a143032401181a3034a4282855c2cf2155432e28684629013215c40450c98e0e189c45d90c7917a2202408c8ab102120062428e768e971d2c4004f018b5a16ac78047a791561e9a439c803102520c63a888308e9b1d3443947bf8ea21efa401c74d1005431640a889b105d20663d687558eaa2062861c7bd0f53226c3d450c183da13fc0358517217f03e485ec85f0ed322243b450bb829e054c01150b982a2053401150b78d82060c26c50b581a203da859c05d04350dde1af8376a1630b2c17cc115052d0bd617a82f906260bec52042f985ea2efc17c8a6285eb0c3417a830b149142be7328e49215b10d473050ab822a192c14b4fe1838e073c0d64fd19fa23f542168fe09fa310c421b8fd0a15329fc64084b318f1428e0bf818308453e5e21c8ffe9e6306040bf8f969e0f07240e881ac9cab0f4c1f083dd1ca90a9678390a3054a3cc41508fa2a14f1c44384823d06853c1e78382b7053e0acc78942a5854a0aec78450a5899624fa851cf0721453e5e08a80230a820a62783cf9705560b047834f979e460a9c7cb50a39e2a3e441578fcea14301640ee439587020e5284fc1f306e9) (ReplayFast.packedGroup 6 0x4a0628c91dd02d9030e061813f035149fe1fe8454a4fb1cfc90a527b837649b293cc7a30ffd49de85e8518a4eb1aec1ff84cea4e7035c22b526583ca4992914c601245149c6068926ca4df0104064526d86ee48bc07a526b8c0649a691b92190c491e1e421878691731b943c6c78d1171499e0bd86bb0665499627791eea4c705ec2675261873a112a92fc3b90a8549760298218a3ef47dc28b5137a26e068292dc573043149660a5816ca4af1cbc1bb52558e86146a929c18309b549463008454a49f15f41e5524d83a20402925c1fd0a3949260ba84e9248f1ac4267524584463992921c1f90a3948f6300923d1665490620684daa47f15448f3910b0bb148f65ce923b881a118a91cc40d0c53063436684da8c4718a437e8622a46f079491ac73906ed48ce0358a3ca4630e74228522f8ed61fba916c50b08e642da915c73b06ed17c62f886730dd947be39d91eea453034c22a52278ed203da912c55b0b3d488e4438626a44317dc05f8450a43f06848a28516a43b1b0426d521b8c020eac22b52198fe2223290bd1430ef90dc618a8370a42b07f486c5213a41a14623c1c7830fdd48463008626a41f145c906c8611115482e137807ea413163c89752078c0a095a902c573232d480e07b9201a302189a8ffc8310ff547f635884cca3f710b479b51f98266002c05651f78dca47d644a885aa3e747a48f8d0bd01ed47b68f68374a3df0ddc8f6c7ef10c2145a8f5c18317550146027805103b9474e3a98794a37315c48cfc5590b3542fe85f91e8a327070c437518f81ea18948c0c76d111945be3058464a2cb006403b515d84ca2cca8adc5591c05454e3058636a28f0edc25551338d62226a892c0d301ed448e2778514a243221c31251198fb62192889c1210caa0a6237bc0410ded43ce1c090f2a213081c8b2510383ce451a87ec3052231436e25c90daa1db00a48ae50dd805e4372872c54d220542d62aa90eca13f1534884505586be44825afd1252245231e1b491d2918b14248dc48c388664152460c439230122fe0168b5e917b1afc88948bb86ca463a459c36d232522c6704919e915b0d7c8b7439b87020e6a455c38122a5228e2d7915a913714048994889806a4392431c55521f909f6103827c86f30d7c1bc425586ca0952119c205046508de10282368473081411c4235840a08d2205c3850815215e0f790b48a2f13fc28b43ad87060eb21d9c38307650b861b182e084af0d9412b425186ca0942203c385080d0b761b182dc865f0d84197425386ca094a105c20304150a0e103828284ff081c13f484b86be427a1bac35f06e90dce1af837286e30d7c1b8439787020e5a3f9c037072911be1c3846e875f0e0c1d743b187060ec21dac383076911ae1c3846a88db0e1c23644cf8a02133a22ac50508a91e3e3f9878e8fe31fcc3f847db8fe61f6a3e9c7f30fa51ee63f987b88f0b1fcc3c2476d8fe61db20e1c86303851e2e431878a903b218c40e482790c6209a3f2c86310951dae431876a8f07218c3c1400f8fca003a3d1c7e50f451d8e3f287628f871f943e1475390ae1d4a429c85710a51d8642b87609067215c419404d91120132443c889110d20964448824901b222440647b591121ed241cc8a31071202e451880a912b22cc4584845916621123ebc8b30fad1f1e45987c690d722f44354757917a1d5a421c8bd108520de45e8836903f22f440f47d5917a1f523e4c8bd0f9121fe43f889490a321fc428484190fe21023f0c87f0fc1213e44d884e902b226c40a47df91361f7a3aec89b0eb920fe456883e8f3322ac3cc474991561d22415c8ab10551c1e4618706911f231c3834871917e1c1a437c8c50e0d21b6460870690d722ec3834643911e190a296c86d0a5921a6435852c90cf21a4296479990ce14b23cbc8710a591e56437852c83871e5c0e147938f2a070a3c7c79903851d663c981c28eaf1e3c0e1404d8eb20132007c757001d1d4e3a9800e8e9f1d3c00747498e92003a3c4c1e709fe145c42d88b30f1205cc0cf88b10d661b8c42c88bd0faa0ac419850fb8406153487d433186c20cc2199c3610665133628084cc8937140c24d449d8a06127224fc503093d1166282845888af141422b4405870a1012204c3850811100e1c2840288e30e1c238451589fe1452288c4ff0a21144e27f8512a38b14248e251bd83e646f28dac3692369020628480808a3f141c28f437f86ce0dfa8c8c369232145362be914ca3d307c48b6511b8e76446a8bec5af22f945261c69148883f0e3420f51558caa4552895c38d2255479e2a89100a3cb07e486c511786c2445a888c3892221437e1c490dea253142489450cf86d2433a233c50d08cd0e9e1c483a689ab142426a4425871a109220ec38d08391186286846088bf143422f44658a1a119219fc369067d0cf61b4833c88fb0e3c23e43cb87160f2a256c50b095912ae28584aa8953142c25442f186d60bc21e6c38b07990f261c583c8878b0e2c1e243c787160f1a210c38d0841108e1c68422894b142c25244a78a16129a26ec50909b9136628484d889af142426b44db8a12136a851c38d21451476283851c8a37141c28d51c187164702871c50b21c543a61b590e8a3c700f48cd8144a3c3156c33c5163820a0a048b18132a3bf05a48eec85d0eff228c3bf51dba166086c2b983f6a2a3)) (q (ReplayFast.packedGroup 6 0x4a4e0c081aaa483006c0a25221881a48823c7c78f105148f60c381dca467017c07b52218e121c3426d81d1219522e60b986b311720682890c85f0e0244823c4c4ef0f111d5622b84550ad61d5420451eb88e6438a8aec4b3141d42be3b187fe976f1d4c3d6474d8e9a1fda5d9c1af1e0e06b4080803d00e64b5a5d7c6cb047e0d0a5d5c03d00a2008a5cbc03d16fb014403b4b6b8efe1fac1bc451f83fa147a599c6c1248128f6206851d0a36071438484da90031cec730923320a90dc61b8880103ea02ec1378b7d147a4b7c5d792c323d637ec5cb85f724422afe24286f4947b2edc55f8a3d175d2afe1b8826f16fa200405d81f5254a4b0a400cabf06e209bc5be8801172e2dac5d78b3324fa0dc25b5c4ed2585200655f8371166649f45d781e7017e17dc1378b7d247a4b0c0cd819908a2200437a4b33976e2afc1b88a3d175e13bc80c835525b128f69258370935b20e442e49138446221c3114857890602021b8c9ad06e245745be81ef10ae02740638b9716d62edc96f8baf0e76244c5d98269257a2ccc28b90bd2535244e5b58bb710ae092c4d6837122ba2df4060809d016a4b7c5d786f5018e2e5c489929309be4b345d5870f216e11ec23f802300a628f403590aea5271cec0f79055217e48ce10f8f5296d7215c04e89ad22ba2df40f7872f16d62ecc1348b3325361da43f6923306f12dae8ae8b7d0e5e0dc442b80c7172e092c12280b5013a26b40f785cf25c24074599834916d606041a186cd0d962eac211846325d641d242bc37110ae4b045cb915d16fa4b7c5d7873b035e4a4c96f8baf16fa47ac26f81cd175628f419490b7062a120474684371fa54b0e39d9292a58317dc0d786f5090a11425d2c84510b5215e5db8ba517660dc442b8baf253b07e428f4857974a2ecc1348b3322ba2df44d68a3d00d60c5442b922f22352e961b88619174a490c5d74ba5a2ba2df439789ad03de0dc49618ba506922dac0c0823b06861b345d584e125274154919c315147945761b889ad04e209945d98b3322ba0274063824b172e48cc5db92df0e822ebc96692c0a46726b439592e103d228f28aec265166609c45d9837103ee26b48ae8bb725be1d045d7929723d247ac35f8b96a2bb09c4132837103ee4b0c9698baea2b307a45cec06b01ed0dc64d68abf03c645645be9233176e4a7404e824b173a2ecc39e826916664a6c3b487ed03c61bcc3618b6b147a0d1c1b84b9da53a092c9198bb722b22df455f8b9d172e45745d7873f25261bcc80c86c3068e2daa977c37725cb0684934c78b0fdd2e768ac9233253a0914972824b176e2df455f80c5016e2e745d7873f0de61b0c5b58a3d06520d1c18a8fc2973b1ce404e89130dea2e741a38b6b231a46d48bf8185051e0a5a5cec9ad03c649b48f780d309c649a45ce52e981a603d294ed233176e45645be89ad157e4ba45cb80a51d360d1c5b586c322ba2ebc39f92ef253a2ecc2f686f2a5df1cfc11d918d25db071486c52eb87fe2e7294ed15916fa1ce49198bb725d22e5c8ae8baf0e7e2afc4d680a51d360d1c5b586c303c62ccc94f85c50de545764d68abf014a45645be81e30e764574276929d17654ba69198bb722b22df44d68abf03c617dc94a8baf247a0d1c5b592e904760932974d233176e45645be8abf135a078c2fb9295175e48f41a38b6b0d864b945d992e78e7a1bca972c61904e94a5639f851aa47b3a6c8f781970dea11442428ed8a46745645be89ad157e078c92b87ef0ed64a5404e923d176609a4599923310ad4a564d681e324ae1fbc3c5876b06aa4a6c07a91371666034c27884e9173a2e5c934d23b175548f64d6872f06aa3a6c0528b97203213a40cb8bab1db24a54934926b24794a5680c85c50dae1144242901ea2b32afc138826517662ccc9728bb70e824a548ac8baea52b26b48ae9297172e4a548f452e5935a0994599827117662afc0f192972532457c5d752e3a4f20e628c7c60101a6463a970c5cf253d4b7e39f91e4a5bb20dc42c8518851f08341478022a527139c94952db84764632948c17325214b661378b7ca5af05f40bf8022a3d7137c8f55291869e4a4296ac1830359203e3b6880e9043211441052d38e8a4362968c58f00de480a967c18123194b3627584df25262eda965c17d027206aa964c51923ba05ba963c70b0e261bca35fc0c70bee462c0d686f302fe1afc962c24304994b0e5d989ad166609d40fb92a525834a5c8f452bf8e7e1b0c37952bd89d6137c5db8bab0e7a17b489a52bb8d0a1c9295cc3ff256f181422a464f8c9e1c9295ac60504a94ace0fb918a974b47bc9158ba525631fbc957c8610a311d563aa8794a55b00cc05652ab8b7e090a954c6cb06852e967f092a509c207145d58a3d09662e94953c47309b21c4c25452a589c247ae8f581aca5471e6c10552a18e7e436294fc0d10c06463a92bc35524ad4a7628b885f04d24a728aec4ed014a078c39b91e9217e217c3b480f50376440c8ae8b7d20aa057451e515d83c6029427691e910be1da407a80d122b94a7659987692537034407a52958bee4a5294cc4ef0e5a145a94bc85903b6180c45d526586aa499294ac4e325271bcc3608baaa5231acc199528f86ee1b94946c8950fd1494e3609252901b203442f528b80da03da944c6c1250f060c920528583e647ba941d2130c49) (ReplayFast.packedGroup 6 0xcf29e9c10f054e0a0c9e8d3c904151efe01a832d020a08dc3d587a70f7e1e6c1418525041547fe8ff90f8a79f130459253cd8aae4f2e01c820aa7931eec3cd53c7a4ae1d5c3f353bf83ca4bba9d4c10f0c8211c29d3c42b0b5617629d1c00b05054e063f888a897e72fcc5fb84e315ad4c1614187c30f2d202640487e2a23b1cd435288a90fe20de2885c73506f143ae21a839a9b9b14e4299859e9b73005400f80c89b5b0f3c03f4d9ba3fe11ba6c1c50308dd351e32582cd0529349e31d90ea99a309cc2ce4cc388864e8a65fc5ad213d1c4626584088397072c6c18d2704464d949e18cbe843b442c2ea41cb843a330c0e584450e421c449d2863706da0d9c6cd41cb8396351a666d0d30b564c120e5c21d26ca072c1b683670bde09d2661ccc3277e360c1118d269987349c6c1822319a2349c6c1854b199a082c1538cc2999b349c6c1854b043a109c9d387a10ffa33341cb4cd1a6ca349c0158cd09b3702fc13a4d83a74a37326aec32d2701351e9d293650e421c441b68367039618dc13a4d3386da0d9c0e582749a3f035c88e421da74a0872689c8090f29337e3a587f50731331e1b58367116108769d4821d198e152c2a48d1e998f366c2ab8d32843b4ea410e8d13198e4d949d38dad1b36337c1ea804b00720dac1b68215042e4f0c00c85370ace35741b4836d0486351c1058d830f360cb43d3874b22fa0ec46dc845308414e6e0cc81329b1314dc2fc4cc7a7524e9c6c48d13043a331c01c939a998f4ea466353c5822a0a6a9b3c8a702d1345e9b087b11175344e1b5836711620c9c68b429f8a7a19e210ec29d043a4f14689829f26ce345a68dc75b014d0a7e14f8d1aa78b0a749e282a7278d330e9b28cc2a78f4d946c1822319854f1610e8d5d04464d9465f4cc7a6ca088c66353c386d20dac1b6821500360a6c29c8216843b0da41b5836d052a0a4c29c801b043936269e18d8907b64efa9e1d3a7199b0f4c1f08ccca783021405453bfa6ca331a666d36519994ef62e0809904854ea69d4836d06d614bc10b411fa77231d408f8a76a77729fc9d7d3af17854ee624890a9096212e453d53b78a6e1082957d2af0fa14ebe17f8307182d4ea69d483a726ca4eba9dad1c921d94ece1d9846f1062201a9d8ca9509be2a6a9d7d3a706d60db486383f893c312e425f89e093cb27944b784b313dd4eb628280d703854eae4ad830112bd4ea61b5836d002208529d3c36b06da15f402e821ca74b0dac1b690c6a74716d489553a18aa2082c88590d2a60b021c98280aca73f00640645369a1f24da43ff5269a4d2067a9cec54b00720f749cdd2e304154e662b583aca72f01541e55395811216bc2045393810e02b29c8c79f10fe198a9c7c1210caa0a6a9c6c5b50bf14e2e1f79389807e0e9a9c3c8770ba54e169bc80a8a70711141d353818006001411b90c305054dfe3dc888e96db0d1c5b6537d810a02b29bdc5ad23114de63ae879ca6ef0f7c1cc4aad955e2ab41a48ac0a6eb1a641b8537387b615ac02583b2a65300e499453718c82043c237536f90fe1e7a9b6c63d0ccd4dae333889926d31e8c105536786d60d9c18f536586d60db49b1c05304294d863018624a65f12e4997535f86c21acc435535da6ba2dbc1a48b62a6bb0d341a98bcaa6b71ce4936c1ef24d94d663f8888ea6af2ac45c5834f16c5193e329864ea6ab1acc37253539daa3fb41628f18a6a302940f181a0a69f158c86f534d8d0212d435052338afe48cc1fb52b781ae4ada9a5c06b01e14d2643087e50a2e06cc26752d983e2034c96c8518a68f02f49a2c1f503590fd62bf83f4a687063436684d8a3eb1cb48fa534181b2036c011533fa45e0de299ec17326771acc19853398e7e17dc37953378e5a138428b53358e764cc2999c1f125d14cc60f88518a65f052c340849c917313c445c532d8f461e5a995c2770cb20b5a994c557073122e61a788b8a64f217442f88a1110e1aa4381861e994312fc2598ca0850f42e4011828705e14c9625d84bf096212945345319860e052434182e0a30f326454d918594da12d45454c99a30a461c64c5315a62a4c62991c4bd0976283a908c58d24214c8699093230962317c2708c6ca6472bbc2778c58a64312ec2578c9509c2328298ac4bd26294c7e0aa84aca50307b4940531d89c2284298dc1ed02d94c6698b8c57097e29a298bc4b1096629c298ac4bb095e2a3a989c6810d49047e25f90a88237047c08d81dca62312c4503530f8b1e0f92590c4eb09da137c590530d88e61292985d30b09d613bc501530b950213b450853098282069a8eed1dd02c94c1e39981ed097e4a02982c4e908114c0e1b4818103b94c060c08342a4c718540738464a4bf1f5c3f4522b83e648aa2f8c6bb24c517860c091908b470e74360840d166617c426a844703a211e42f0925f08c116862d0852f0b4544de0f1876b0f1644da94cc0a503c64a6497fd0bd01e94bf60c092daa31f1cdc0f8918e82b707c427f80f70eca1da43ab885f02b6146297dc47309514be62af8678a5ef01b40b652f5825207840cf52f383ce4a62978c6b10dc94bae9758b2509e23202975c4ef09d62c12970c03d00f14b6622a92d3904a217a966c0c723154b0e08a8292a583055425551f58a2a47d437152bd81a603445a651f78e5a47da952c38f071a135a94dc4b31929))) (q (q (ReplayFast.packedGroup 6 0x33f604e824c88df02a49f68427006237442a5846f0ffe354c6be446f8a1202a428685b5084a007c041801327da109c0188dd10ec61e8c056846f053a06440a28d0d033633f26bec0a90a1a4fb421f8dd10a1633fc11193f7199535e608a81449ab7509487c4d53872e0f746e24d4f8ad647046914d0387ba4732646c1f30e760de488f91bc880342bc1cb40a9813a07340ea80a90802343468181a9191a123a6a4c50b0a1a15ac8e08d00991b10c46888dd10a0e342c34c8d49191a13f41ce8cb9960a138c6404c8d87c60f5c65c83c71a0113f657b84e318c9100627e84011b6632342188dd11b8a350e24085070a1635242658d4f1a860e748544d4f87c60f5c66b83c71b4d3526283850b0a12328c63e8c95073a12bc6a14c8d89fa02a42008db3086212046e88c8d0a0e142c2848de91bc2132c6a48c93282231ea6a4c50b0a1212c425d8c51073a31ca6a2cd450d361a646b64d459bd21a7c6b94d438a0e142c632931718ad34fe285850d0ad647046d0478f8f1e115269dc0d303e2333693b80f69037142c286856b2382362a200c4fd0152374440d8d8d1b3e365c34c8547070a142c284850d2382362c2b58ccd0996364c1c791551966353c2008639040e1e644488667055e3482666c5070a16142464a8ca309662a5240dc0a909fa3744666881b191b1a646e2481b991a206a671c50b0a1a47046d44ccd9ba2121c6598539199a0ea469b83f11a72088c6714d39807a33ae029807c999b142c28683c51b5d32362a485290ad6230c019850b0a1a500c3fd887f0cc21b6c8e08d769187142c28691c11b5d206e01985490702142c284881b1b7a500c3fa88111186121c1c791551abe081c3cc85ab0b5e37bc1238d488803141c285850d0802323c64684b3280d32ce285850919d5230e28585090a5618e43888ceb1bc1206e019854928061fec43f881b090d230608a8298903715242858509071e455408b847d0c72198433386db1a3a0abc6a644fd8152374428585091b6e37b42a3881b09fa36644608ddb071e45546ad8de30c7a0f7434c91cd055e34c2460cdb7015213f4234848689fb37446f684811bb6378c34c84fd07c60f5c66e83c71b5513f6285850d1182124c27e48c18a1614242868c9518ae32341ce83ff18f1206e40b8001000a00cc0138d9919ba12041e38ddb1bc636ac31d849307ae4eca40bc50b0a1a15ac27ed1c11b5502a60548d0688df152c880444f89964ea2054cdd1090a120c054844f010a081440b8de31bb636dc6cc83870b5e1524019842d21f21fd43ff87a7105613f43c88d5b021e1904237800f0f32124c024856722c236aa40bcdd1090a120c054844f1b6616bc4608d9309961c4440d88170f5e20c49d48d4f09fa1e42460c5af0862152401990f90fea1e9c408871109fa1e446ab8d7d065a45f23c8c64b022a0b3c14c44fd86564622227c71703aa34ec69f8d431a8a152401984cb28261fd441593a91a72192c08a82cf06860a62054c483090a0274283850b0a12091c22787910152365c6c98d8d1b32132c46184fc815337446598d31070202a44604cb3870223043fc88770ffe1d8c3fa8811087200cc6e88545199a02a46924791813a113c283850b0a1236ec6f58de71bbe367421684cb09fb31cc63d84b314f104260cd80ac815300c42a587f50ffe204441587630f464f2c110822309fa10b404380ad015203ac3c88d811afa132c08444fd9af20a9c27e41098cb24ea408484fd9aca354c086c2e3215504269d4842d010e10140568409015214ac07581e301a611c4084810d09fa1e460cd91b119b913f627e8cb305921f1c3c854258ffe1d8c056474f897e3232203c74f102a101aa11c1ed0e661454a10d1b30d51507e18d90daa83b01548b0541b8b5610bc2658402878f142c28683c68ea31d443fd541997262acc2718b90a82f501424343c780aa0fac1e354158ff60e52a09c42d21f150461ce84b518b5503e29e847ca7b34f643ff540d8a121434a05c0990b821092a04c64b0531501e283850d150a12c454354058a1614249f95403886e43e2a00c6750de14ffe09891c90cd12a4e0e681d50a122a5427193ff141d28265049401152613bc54b540189c613a454e53ff828206aa9fec0d725694fee67b85168fef131441f87f6a3a7041c31d91d2a7f31ce430081ef19cb33941bc52238e6e47a467bd20d0c4d1d763ae874e86e71ce41b94ce5a4461fb265ac39119ca33dc285850d19ce088c65a93f780a6470401e92ef87e201f2675c11708f933966728cf7006e4bbc2a483990ffe1e8c6758ce7057e4f2a9fac2e3063d2e8625c8ba0a7e70e3c8aa53f184de0ca29f7c2db050133be8e08ceea7db1424286841d8b6a1072977c50b0a1a0f3c1f083d3196a33bc02a83c6a4f713c405281e30e560d5493d92eea63b1b340c68342a51f0d541a78a4aa49f1cbc358928ea49b01749274a0994124c7450549e5838a49324f0c9e113c920ce3bb8833026212e423753eb84b20862388c08708621c423ebc7d706614fa629584708eeb1dd43af53e78e3218da9f2c6c109a910862da8420a7c7170421153e1810e10cc0544407810e16ac20353df85c6086a9eec6c30ddd101e2198406a7b70b8c14b53d98ef204c29ebc439072d4c7e346931e878b0f141e6805507f51f7e105835b0fbe1e729eac23d0312) (ReplayFast.packedGroup 6 0x181422c4d9b9b3636946bb83db208936966b88e489b37366c6b88e469b3735dc8184d9987a63d026c8ce251bee39948b48e189b1b363415682c51f69363677a82af1d9935de1f083d520c935c673183d31ca535be32782989adb07ac0b44d6b89c61452476c8ed0a8535960f281ef03d6255264ccc992309355e9dc8c75097e29da536c4b114d934c6427882e9a4b349421a842b20213496803842f1ffd347670d8e2b054e38fa68cc345068e2aea164c2790591341e30685429a07034497f91e899eb1cec82a4ce981a6180422b4ce780724da265ac70d0e2a1bb264ac509247931ce26f91e898af07dc89d4c538c02488a628c1f1266d29b6399931294d718f414048c38a0e142462d8af109de31821e3c73303da4b7499743b3858a0ac468a40a99b8a372440b83d7076602a4283850b039a075428483c70926230c24281a914d629b463a84e7192529b6285850909da138c6394a6b8a0e142c2848afd162a137c58b48c38926142c0e681d514d6230c24281a894d7124c283850b0a120e7462884e318a5230e1ce8aee878f02a423f8dc0876702a423f88171b8a0ecc1e38dc08ef3138454043c7890a37246cc85070a1607340ea8509092636cc2658c9318e613b40d58b14876736646e483b31b82132c6d943b387ae142c2848dc109260e7462840a9902e0e0c1e385090a1a15fc6c68d910a921de40548d07196a120c1d988c319ea34bc6f38dd91ab2080c01c864114d61e643fa8397084e10ac20f8db494d716942d58d9d1b69230e1d9857f0ef2341c24188171b220ea41f88d07102e36341c18d3914d6345469688c3092619040878d9a94d7152401c83990fea20ac1118cd7198229a62499370918722fc65e43b38afe1de468380a921560b8c1d98ce7044233a21d9c817075236346c8857f0ef232d468390ab05c6120c5348a6b0a920f1c4618a6d1a3235ac6b88d650072124c2d5842b07321fd43a588110766001c20484cb1add29b640b83a90afe1de4683848321560b8c53488c314d608846968d25192a132c6984a6b9a5e08846b64a699b1a37142858d690d3e29ac62b47799b22205c6c683a90afe1de468183f114da29a266ec2cd052d29b6a028549006e0e643fd8841102e0ea453684c71b8129b6a0285070e3629b2534c8170ef236446c6854914d234748d04a69820629a466e4d038ef236442a488171b1a340c6ac810523420ab46974d038ef2364440b8d8d0a9250146ec8d2f020e468415f8d7e94db4c945364cdd820e04146ab4cc5820a0ab48d04a698a161424324c64908f91de63bc88170752142c284857f14d2192423e801500a64bba534cdc5102e29a4535c4931b8129a640b8d8d0752141c285857f14d20fc46294a699b1a142c2bf84bf1a06315a3bccd91102e36342a4803707321ffc3bc812514d229ac2448cc519b6088c6974cc58a121924285847d02060e3c8aa815f198232f4156813303323312535ca691bc6057c66e4a69902e0ea42bf83f71b2236342a4803707321ffc3bc85070a1229ac5368d770a0e29b42858a69262e378a6bbc1250a1614242718489025a1924081847c9ac7192c33c4d4fa2f204ca6a4c8371139350e01d8d429a3b347468a82bf1a99347615682a91a39350e0298d3f81fa01da388c4cb27d21c42681c3a907e133be2748b16952700041cc48c39b320fc240dc2031112459c45148179b4a142c28691c08a530b8c85843c78afe159c2b583c7102e36dca0e8a931a0e353c40d8529055e230c69c8ce3890a0fc240dc5670ad6205c6db941d1a9e0f1c40d8d63056635da549c56b102e36dc1e385671a9e0ab415c85291036358a40bc2231a9d1f06171829700364f7a294c50b0a1a36f21e3c56b19c60f1c2b587c111861a646d7850715362a4c40b43c79bbe15ac2b3852902be0f1c6db881b80a64f7a294c56b1a92369c2bf870f0f82230c34c8daf0e2e14240548d0719de353c0a085291036366440b86f11a7e132c6a18b1f09e232a2294c6990a4214a46814d498ad61f0446186990a4214a42858509071e45541e38d071a9e12046ed43c78ad61f0446186990a4214a433388910f76159c0af8db71a92206c1e38d51232e04149f74d498d32148429483dd239d1f062b585210a52159c28585090f82369c1c79155090611fc3248d49103611f401b83dd0206006c1cc91a122c21fd40af8ccf1aa21eec6f647c19bbe15ac29085290ace37ac3e08d4f1b56041c01a815f1b6e0f1c8cb82db05c635449e882808f8337ac3e08d4f0ad6088c6db47c19bbe15ac2948567078e465c02993df05b635446a7810f05021f043bb8dab006a04c26f6d3ef232d37ae40d939d1a9d377e2b58d630442353a6edc81b1a0700e46814dbda38235426d3c50b0a1a47046d34dbb807601f26dbc50b0a1a47046674daf8ad64dd46714d638a1614348e08d6299df142c2868cee9a9f142c2868d4e974328d45d08a38946b12c425f8a34992b142c284869f092632526d5c4851a0d32d668380a9049632d26d0c2e30529367e2b0804327053676284850d012210926ccc5090a1a110420f4d938ad644126c6c3d707a6365a6bec1f1217d33b66f78d7d1bd932d665a848519d9360626f8ca8815302a469546618dae19823a6c74d072d35f636e8d869aa718ec3334d0d803e0512237c2e3042902a6054846f281a)) (q (ReplayFast.packedGroup 6 0x4c5c9895123828206ba4dbc729097e448a4bbc97712f20d3c4db52c9862612fc96447d78fae1f2a9aac5cf26a919be33782d6a9130d2c1a68ae8a8bb1cd4a2e548781a603445a5548580760322a41c35717ed509ea138c1892ef0d241aa8976a9030afc77a547f83d607844bc547d9fd21a647f6547b9fca51e6843869b210551de2d885f8a8eb138457054739da63e441568f14a8e317cc2a1546f912a1b7a8f6c73b23d93cd6399868109623cd2185d46f0616272c189895e86170c2c186896ea8df0dc44cf831912b1385670a82bb2857412483483d51ccd4eae142942b068140d681a90d8936b26d49d58319060e26c24dac9cb12de0bfc4da546da8da0d4c1aa8974a8db261c1a889aea8d71cd439889c8a8d312cc5a85467897e12e45a75465822e121aa31d1130f2212229cfc011273d51861a68acca87b397ca1e8fe493f727fc18089faa8bf245c18088daa8bb1ca461d545b926a0bfc48c545986962f52a2bc34b1795510e14293d49b0308f404d480d812a510a1f2c80d07c932266448d809dc700e401a8ee2a8ab2b8c5e8834f1875514e2718c10a5d70d245674beb868e2faa6c0d2eb195d32269758c8925d63602a28cf271f360abc80f52b98e2a1c34a004c9786922b32546d2b9192e2a3454c4c97897e12e464b4a8d89622a32a17c5cf23ed2f4ea178b7b17a60d2c572544f8e661cd461b544d89c630ca830ce5f20c20f6c841544b8b9e305aa24c1f303ce07b44ff4b8597162e1c2708b84a88f4fcc245544595722aec2708ac0a88716ec12154419cbe41041ea9060a87f397c82083e1210550f60ae8eeca877377c8c35439987e2b941a78bd29dd33ba4779842b1dc14c5657484e3186932066408a7aa30f4c548c346aba7d21aaa56bc34506a20d4c56b54358e6a50d2a1bca5f03c22b8aa1ac72f195d50ce5da8355157950c627884e918f54b960f2835125ca0dd2551caa306aa2cd2a17d42f157a0d1c5b4542f86a20d14569542d811a022c0ee542b839e0bc2a14c18d22512e4627584e117213a6674c86a6907720ec3f753678d02052c9b386a8a84f13a4608491791c60c1c48b43c5878a0fc21bac1e506a20dd2a12c5390a7a185aa10c30b06e150760b990bea8270bc40a88218a5931cb409484ef259129b632f8a6ca82311d4254540d839e0202a03c39d091d500e234932ea7ef0edc25253ef80820512964c1e10a2a217442d877f22864b240b44e9f8ada166a683c6111a0d12360928659091936be8098e9f201111e623c8daea7d7229c6b653e9871e0e2c25253d3871e19542a146fb8722112a355d0bb09551a9e35586fb0d4d4f4623a84a4a16f1cb485b51ed83e60d448f650b789d614421e9d08320820f4c8304c81988e130464050afa15e208485b478d8d6205d4371878d033d4f2e359832ea7731cb4940475d8eba02b290bd21702c94ece3998518a75b0a1487453a99b1a3d6476382b11e154e9e0948168a71702340c75387838a136293ad27518c61304655461f83da187a9c1c1491b7947b627691eca6ef1cec8f650338e6640ca9bac681093d227e44a889ea06707b481952af8e6e1462819d319097e4aba725d0331c954da670c8f3707c23d5299ec03921f14ce625e84bf18114cde34183070d51187e39b861f0a314c9633b8564a62f229c0b64ff98dba1b647fc52ef8da621aa96ec01b00f141b6732908f07b6419a828d3870f3940d60e384aa9fb7071c86c4e6f9fa638cc1ea8fda9caf07941aa88ac9ca321143f4416f82de39bc72b83d11ca105be0b7903507b241420b7c3d507be41b20b5c16f036a05aa964c1b9033d4b061628ce68f131cb43c4400180020e5a95cccab153e12cc64e4f4d86362982743cf3f1d0e10b47a64f3b8e663cea7b2cf511e6e0f7c70c40af815e3d3479f84291ec9395602e82189c9739b472a8e4aa4eb12f425f8c68a4e311cc243526b8e52197c35252578026006403e523d8e6607b425f85189e7343bc1cd4f3387a23d0270acf391e6638541e88e169e670f641ef8f32a3df10cc22a51df89724962425c1f310953ce670d8f3907aa3d0a406c80d0a31473e0148e149e97477c28c46b58756127a204c6b50811212e39d92b110953cee25d8f35a8421462057c0af1e7610bc79a40af885610d47a540ab815e000c0555079a366146274cc8a11109187e42f88870c3d39fe74c842b1d2d39f673f8f35086639f273fc439085639fa82ccf3708723a0274fc42d1d3d3afe82c9079085a3afa8e6c1f5034d46f631e8105050529ae0828a6aa34319049e947bf85521efa8c4c1ed259143ce2a790f29aef35dc8224109810a0422330c54d0cc1349e1618d269a2f180c68b51858e7249aa8b0c1ef24e11e261a68788a2130ac48844d719aee35c26b5c1e71ad5340e0f88d02878f12c41e351558066500a896c54f274d42fe1b293aca16f035c95c50af82f649d2854c1f123dd41561b2912c9bdb155c6f65011869e4cf2723c6c3267138ae0f29256917f07e496a4381870222fa451c20511452226101888890971cec4254def8a1242da6f6c039072d339e2ab8ce69bd702142d682349bc7154c9bb4bb383ea2eca6efc68d2581376e2b6856f0e4937662b993ea9b8315749c54dbd8d060b7a6dbc23b263936d62398daf830613626d5c7190e2a195c3034da7839e071c0d44da581ae) (q (ReplayFast.packedGroup 6 0x1c2428d418b83161372aa6c03b2a9955d62af85f8882f1b142a1841709b555ce18e9176aae310342235381831a1b341a04611a7021a8a1e0c61107821192aaec38d0abe5572a8dc70d0e16546a26ec1870045106e23993d1261a129c3898689039e42ec2a1841b09b955be20984d4aadb00f403e556b8772184423246c58d8a1b242a155698c16432a63dc47318f5559e2aa86db058252f28aac55322a9559606e8464aac7096472a556184ce3952aaac5050a025552aafc5b30b6a1352aaec5b50a85224e41f8892aab700c443145af8a0a140404485af081554e6aa2953909e5556602a83eb00f9555e01f83eb29755556402874b102a1fd42028003072d09fe31e82af04fd554e02a83f0aaa318ec280850308d534c628085030c7613cc698846a89e7140427f84f2aa9f20d43d18888aa9b024401144f38dae13ca41ec4c5009620f43a583aeaa97140c27f815f098a54f4415883caa93210440355478116024486555458a0a14042d58402a73314142819398aa87210426250c5a18a54f2aa0c1972a7a34c427a553f832e13d2a9ec5010a06041c236553b880a54e6408884caa6f1d0c8a949ad80960eba140c6410501127e95789ad093d54d636c854d0ba504d606b8134a6ef07cc9bb541f83d201aca0f53e381324f8a1e4c05d079154ce3868464a2cf28bc03589a0879315f41e44e5b9c3e396c6fe8e270aaa00c44519167041554c6038806f12b154be34484aaaa5b14dc298859ea6d715549b54b1380d62802328c3ab16251936328864d0e4954ae2b9821aaa5307840f18962aa4f299c03589ce8c8b191c32287248b831b2c2e08342aa4b04e409f80e2a40f035c90354a38e76528aa91c7030d51528e0f994a2aa430de40df87eb0efe4bda3c1c3150f0551c62f19470aa3f1804312533f83de4cfaa8ec68109721aa2a8dc3b7228e075c232551983de01ac99fd33f01ed1e0e035931b0f06446a9bac14b09724dd297bc1e925ed545e3c194aaaa2b1cdc9985055876e498a3d8c58d0e62034489787b120a9544e398933110ba217c45088870d42128e381862687970c6488d405b8946016c1e555118c060344968550f8b6a10922bcc5790e4954366ed8598922f4d7448b550b83de48d274cc58b1d32095a324c48f0c921222a84c1ef06ed245e605834517b9095e3988916826b181495b813504ad4dfe28283650c0a4dfc12b5507a67e03d2a47c1ef291d54163009234aa0716349fc54bb80aa01ea38fc317297506d60da81b30e3d52463f587e70f9a1f54a4882deaa0316542cb913ea95b1cc4a5654ff9caa377aa7ec6750de953ee19490e8a5631cd40f9911b09764ac209ac8270f6d02a60548dd0825f04d4002812e88ab06ec22a54f9839e075c04d4bcf95ba2f3c1a78c22a8ab0d245954bf797ee5152131c26329b153de5718c3b09d230baa7acc67180a0d5457954f38b1e188a693c54d1a4d466611e91989ed3155c7b4545d8e665172a3fc1e928fd50463429410a89f1cc4a275383860e4e0a9e8c68527a149ce30292729bc700b46f144798d8a11e272ac57d1ca91e3e282878ea60b081c9824833820e20caa58d4b1255d53c62c6859129df318c62e84e315e9539ea7794e7182d53be18b831b14ad53b67f58e8d08723f4aa75c7330a2917462e894e9a1de0e4a65cc7150e1a1bc263eccb918f9539e18a8a7ea9cb005400d807ca9c708b4a70c7a50fd52f9660a8be5068e2c0aa6ed4dd20620f5c82254dfa08210dc75654dd87a20f7483246179d5a41bc21690408adb15b430b54db876e377a647c4b9191d536602994c0a9af073c26c54d589e6213c3fc54d388523aa283fc03700723b1a82fd07f20be0f6c72e4a9b862e2a6aa68c34717c515de2bb8216a99b5334a5554a9a95230e2907c737241e1892a52d4a52955533e14291b4a99b4864a4e5235a94a48d2a65c5910b1e2a7aa52d219294907ee0fd837ea5c74f342ab803925c553261068326a987530c19354c790fe1fec6f65279a79a49e46f647ab90fe1eaaa62c2d929870b8c16b4f698a9e15247b450578a9615442ab9056a98315dc10c514f8aee453aa5fc63d0cd152f631d8668a9771634a4754b98ab21672a5bce5f04463d429fdc73727f55266a4c8c4aa96b16442c78c84a96718ec3314e05806a38129d0c0352741516e04487bea86f516ca1b54b18e6e33da564d2d3256d27ee4fd8ac8a95f07ac18c94aaa86f5124a1b548f8e6a523c1bc49fb863227eaa56d2af0b1633da48bc58b0c4d223e48b888ea9571ce41bc54a9984e12e452f54a78956461aa2fc3010632290a48bd45f0632245aa52c7390c4948369068622a9474ac488d52838e6e4a0aa50c4bf09823012a4fc1f30e76146488f922aa93b1ce4310549ba43248d2a4cc4bf14cd126e340849aa92f2bcc25f8a00a92b0e2c1c483f2a8b751240f581e514152fde5fb834906aa2b425fbcbf7068e2c9a948c6b102ea13a42664ac995920bfc5075119a5e64464948488fa8b623ca406c80d06920d5456a480d965a0d1c5fe47d78abe358a390c97713991c7e3eb8dbc8b771c8438f85bb0486203404981dc8fb70d8434182fb04f2223c3e987db292736f4a48c1b90661487e0f8921e93b313c44ec521f814a13b490f4e4b8982392aa47d3810d4d522e260948aa91b27341ab899ea91701b40b553178296) (ReplayFast.packedGroup 6 0xcf200ec61707120e2c1e98617079e123400e85350a76005c488491585664f32447d13b111d2446668807a91eb080c2a885ab265a082a30bc9110c2e02ec775461791ea0e241c68616922346941c4838f2b32122247fcb6d15ad23d67a891a50a8214d41c488f5200a37b43fc887711fe244433c838d201e0e2480286d1225a17dc813491187120e3c24348ff87120e3c24385410a6a19e41c79021071a403c81193e5214923d649f91a511fe244447a8927122a0d54484492787120e342fb844691ff24fc47f8389071a249c775d19d091923fe47f8351121124fe7a891a5091a00741c48017071a3bdc49f90391bda1ffc3d193cd054e0afc7d58f311dd53bde246801d0712005c1c7904b1bda1ffc3d193cd054e0afc7db8f311ded24fe7a891a507120e349528ef9099646fc49f4ef9891a00741c48017209a37b43ff87a3279a0a9c15f8fb91df23cc67989579233946968d2829d25c63d428d2c389208124e62d5842b0ba912361c4838b2882469472f949507160e3c98f89390712566c48488e5127a07ac0a587350d020de43f5877f114235b424686a4ab37087c7a855998042005c0a255978a9e175487788aaab2b07ac18a94aaab271c4c377559189be42baa56c0d125ff07c407a520383e24bfc28b51bf818e1122493c0bf089124261fa91be9207240c493890887eb099c1fa4c518e62314285ec76910be145a628c0d30c021634901494f85d6086a4a5c1f1241d250e25f8942926f052c2599280926b42f48f4492f838a44ea471c5410a6a0e241c7848911c6121a495c1f706fd0fd613283f4924f254c271894e924b1cc42c6941e92371804941478d9296246c1a7878c9207240c27484ef1295240e48384e11205208692888211135247e0528aca87eb09a41fa48f9850a0b52471c1410cf1234625d94ac87eb3144492892f0c02234406983890716467449a89370e56238c493892b11f203dc968876b123e222c1fa862691f3078c92188f8926b2344471892f18a2249430080d3126a4a54495493583e21cdc07b876b1116189c2c68934a7cb0e341c793e4ab1f02946be479787120e2c3cb83f098a31854ac7492781a607c407b876910be31449798927254a23e2ac7c38b071a039c233558d839e071c0d548e391a201ac47152a583064a92850c0e721411e0e2598782ab1705cc0f38733096235ac42e885910b622843ea9143222e067c15182b1262504de0be813703553a1e2e7920e9cfb39f47434f13884e339a5b6c35515592b5e5568ad716d93b4618d831714c93b2e7f68f590566407a760cec105823b42760cf131d960aac7604f1385520b0c7895589ab12130425d8a38ab132e1c25f8a2e909712ec186884a9b0306246c043e5897616441f2558789de079c8fb5585812e10922d8c5b10b661c9298dc4bf02920c1c98d52c986ae4b22a2ac2bb056640a2a1cc5f50bca150a82bc2d106511dce231877297f750e482b8ad306aa2fea82bc34728a90a7e298829e9e7f415c7b48f3f0a8a3cf2ac1cf5f0d363d8206fc36d01be025c0ee4bd786ae2f5aac0c68d06494f763a093dcaaff24147585543806e0e5aa87cf1f0d323c8a9d1c32d274608daa49c0d3095e486c9699514a61f3c9c10f8e3c90174abc42e880b261d4ece0f893b2a2e31b7c8b886209f470edcab247738ee64702403d543100d166629c85330b313b7e31d936a9da33b4415682bf1f453b4676f82a71da148be91780f2a923078c052929e8dcf0d5c32f86e6a46f0d1c91b4acb82e60d3c0d04aad955a2b5ca448acaa4ff1fbc413860101a649fc06987ef0fda1dac44380f52a3e027495dc5c5089911ee28592ba836f14cc2fc4187830e11ec26b40f984ba0862079c0f3036e03e2251c7310fd61fb4450888709461aa232ec65d0b961b7a9dfc72f02ea13a49df535b81a64d6a267c517174a133a9f5c6c322e94d563959354a41b48348f4400f869a003a9bcc183226a092c0d6526b862e446a8fdc60319ef1cdc67b9514925324a475a4fd1861e0c6c1b84f4d8b1a08b20b5c16b16d707ac5b54281821e0a02496d1fb1e8d24a68248439212524168228439211d16d62da8422915b3f44746489d8892543c228483f88723d5a3edc03104164de405347d98ab21ebc2fc47d3862e3d323e7ca9f062a30f23e2d08520de10cc75647af8a6e14c42cd47978a7614d42cd4773a1c642ca321c73502964faca8e41a7a5ae069a2ecc34f179915a61b4836b05960a4a197c1eb03de25aa16ec5ad0bb10b1e10280850e9104c63ba8130837b32cc24341b592b6257413c8958825b15849c6404d80860322007c2fb04f21a0c35987290cbe5244a4981b50f8a227445788ad05920b1c93586a30dc61b8409280350406151416e87d92022445c198832f037606e40de817102ee05e42d68dbd0fb61f3c3e9861b0ad21644111800f025a1dbc3b9877110ee20fc2ea84eb098a1e5c3cc87490c86124c026400f897e12e43cb800f100e200c41887af10cd1e5e3cb8905125223de0fb81aa8f2f457c47b400f801e20d43cb87af88da190a007c7af001e08d40268605075923de47b929d12590b7613c82fb0d061f3416e41b585f609e40da54938f921f54a49557d9caa039c1e451f589de079c8fa511faa2a447ca55557b830607e40d5557983ea02ec0d655778a3a071423f84d909bb))))) (q (q (q (ReplayFast.packedGroup 6 0xc7435a93ab05e21c2448145df8bbe179c2a14a8580264592541c03b16f91d3e542874f150e12c4541474f89661d3a542cc8b191e2a1296bc39d18cd4a9631e854d0db216b433488910f4e1eec9d14685a63a0a6a0a7c685029e129a94fc55b1ac52e465c88b9309ca2e9a946c4eb250949a639585cf26c13cc60ba8f30a4431cdc31352179f263c641568ed49caf13a472b52018392436248fc1e309e2247a3dcc60310521ee445d4cd189da33428ffc6030fce076c45d5137814a44da1b9c72b0cbe0c34370928d06e547ce275916c834f1d04a0040bd83ea02f40d34cc39986108c2de86f2879721943f883caa3e346542b980a88d1f0bac34751c783ee1d049bc51bf81ca008a2d1d2210b4546ee239940d25f5395e0ba91fd1ca2395a8d2ce5508c60f22267c17503ce133a8d0c1f123e51a162528ddf0d0a0a5a689c2692779115e68983b087131394300838881e3034c0a5806d08ae03c2743d0d9038e4bea2bcc4eb1d0d15d62ba857887cb1ccc0f6807107c9005e00b9438a33b005ca38517d802e553220bc017082d1b1600b86c48837005c20d418b802e062a0d3c017034d44fe00b9524a23f005c96b50dd802e5402683c0171a0d36ae00b8daa9767005c5d950bf802e4d02143c017050d183e00b860e8b47005c2d1428f802e0a3a5d5c017175542ee00b91c68c0f005c30346f7802e1bda85cc017227d427e00b90b8a0a7005c85d4023802e008a2a1c0170a8540f62c5934ca063139430085cf0e561ac41c488b70dbd21f65d083708ebf437436b875f0ec621fc43e8669205b14ac84f502b820a18f4982491183a6244249ec72f127923b618b88ec95af139456b4b6d8c062db247fc36f11fd404e36086eca01307cc88f432f83e60cba096c43f025915a608a856881c7005c07149fb86de27ea30fc6010c3d26de0f089b69f8b0d14a4446fd83de1d943b481db0fda22ec37e83789f5709c419346058e6e1812352c3070d4a21727cfc67506513e46271889a9e9715fca0f4f3189d24bd277cd29d04e93bde0c195789d7f05041944eab8c8235748d04ea5818e3a8e0fb92d499fb171467e4e5b8b1a189a2a0c1f100d61502729c7370c0248049994dbd873a0fda6a4c173243d3496069933e99cb3c2c1558f5898b70e741f849539e163c641518ec692a31804a52494d88fa122a4a4c1eb062a1f2a478c0d311e1251e0f794aa928b396c73a4943862e16343e5494183de541249ec3492a1124be0378e62923b17141264919862a5462487c3ff104124268168f2b055e3e7a483c4ed2509240e0e3913a920307a4035816491e7078490b827891e31cd499f48ed8b1a23b241bc31d18ad1ad6389870b125e0d0222bc3ab103e20dc22b87030d691a9634181490efe1f34450816927061a94477c125265523b60f986010f9523aea8e8d4926e92396048926e91b7319c57984e918b501ee01f807a91b3510446d88d907a2394a471c353160d237673083d920c5236e72488d987b20f7c81848d78b5a223e01690f290db0d3c5bf47d19d3640640cb8ed88f971ce467247c78ab217e23cbc1eb2a2e35b23c6c553073118160f8929e8a83034c666453f86be05d49e3453b8e261bc229ad0531d4610c481d451f9d7e3aac81e84331d4910a66929013201210a481544ad83d652aa22ac7190959113e0eb846687eb07b47a5438f8696138cac542b5a43e029415a9102871b07c48f8438b850a0b4a1c4c8270fca0ffc22a924681e31d9407842df8632395a13cc34f2375008606381ae803b51bc42d4017803a00841c4801707160e341c7844f263e4fa4253870b0e26071c86c84d51f56121c244812504f2051414e867505a2240c44782c99faa4b8c78e4279871e0e24244814111c6113c1c5838f263e15040108389052e121c2f0865904f20bcc49582f484f3147c1c5838f089e129c0e393e90e16436438c838d03ae119c475871309aa051c33d931f0a6a23cc48c894d06e224740f6817b04f20b7c3e887cb217e1f1c48782c9068a0fd229ac51f07160e3c22784a7038e4fa438590d90e320e340eb846711d6141438984d5028e19ec98f84bf0e66236c47788d911ba0d8c35d82791b7a1f2c3e687c710da0b24302834507ea235a28fc38b071e113c25381c727d21c2c86c871300420e2400b84870912147c4a98675028a1bcc1258fe08a3f0e3c1c4844f0716129c0e393e90e1643644788951090e4c7c24490ab024a19641c6871309aa073c368872911c6240c48381e106821e32227c9410a3e25144a189410a3e242429f853b0a6a150447680210712005c1c6838f1202121c2448145128e19d416882cf063225241aa8fbf1f823e447e48f15089e3f1228fcef90f2e12e425b851f12791e5e47984b511ca147e28f879692874b7c47149419dee12c479848eb9282250c475513386aa4efa30bc6410c2d42961aa9284a04f16348644ef99df225427dbc23104992db639c86268a3f0e241c5851f16d93eae7d584bd098225427d5c8f1097623ca77bc5410a6a14fc29d8ef7128d3cc625988f29df312c425c88f09def12fc4764eeb85824b8a76fd2692a1133460528d0296db46741f94ad787fe44ca447c2f3111d067e0f28175033d24fe0188ede924f497c808491183aa1c92227c0390aae10a48ff844e8c2f043c141c32d0506430c8be448d8302) (ReplayFast.packedGroup 6 0x37e05480de8b6302a42d84bab815235ba5cbc0a92a192e16054942c8c9b02a432646458152191258dc0a91bb52bfe054917a8c9f02a43274a8981524c0a08dc0a9023529a60548baa941302a45cb40518152014245ec0a91179230e05491948def02a437b4817815244523f9c0a921a91c9605490cc8e4702a439241dd8152077238dc03b1a7d1c5e05481a321a91c465908afe8e1f14e492e46678632528a2f5c05324b5177e25f8a888a1b479c01893848a17099410b45098ae20fca283c3f30ae2166a20fc25904990f36299859a87670f3c9714395820a0e521d5d25b054709a470142419e021b648794239853a0c920d4c96b12ce12c44b740bd80224902054cdc9035202a40d48dd11a56088411c81a91ba234ac2a580bd083e109c6b08d73267a1fec43f94171a960abc31e8d450ccd08e620f839d1a9d0766408882b0e21075615d8ce68353142c28691c103aa0f340d48d2300a6087c66741a983aa107c1d5839d1b16090415183cd079e06a4213850b0a1207646a893f3090e1e443258d23065637b42b987f5043e150c3d38219199e37642d2824f007a34f462f823883b307541e680bd03b21c6c13b83b284830a8c0ea83cd017a076438d801b022a09041d9c2f11a46087c9028cce854707541e6841f07560e741e784270a16142432484890206006ca0282411b1634046a882a30a0e36a2120c50b0a1a0eca0eac41f07560e7405e81d90a161c6c28481d5280a0bc41208649003654aa283c161006e4f643f94241848207546598539083e0eac1ce8d5f088d09060ea8cb30a7a367420f83ab073a11440ea8cb30a72357a0eac3cd083e0eac1ce83cf084e07546978d971bda1ffc3d18d971a5e24546bf41d58756107c1ce8489090e02f40ec871b0a0e0bc43c8811507520fcc2b9871703aa014c01e8023043209041a145078756107c1ce8489090e0f341e78427215648142838d2d1a42345465e8a69005a20c4a0a45078a0e087c66b45078a0e087c6654507883e109c6f687f5105629a410f8cc0879b02f46b443b38ae20f321d1c27300fd0c3e31885a0839b0c3c1848a548353156c1d140bd902e1c5c391870f035247c4054850b0a1a470405e841f073a156c70183f304d249720dec03d028906a620f850b0a1a470405e839d07e6107c05e839d280e06f429c91b104ce497205ec1a90a0e142c05e8d39039a0eac6e88d4d0766461c0e68cf287671c5c38785070a121bc45c243a38a660e8a1d5c1cd0c1237341d1c55d0379073622280a8817b02f46e885df083e0e8c30440bd817a34ac283850b230e088c66d40bd8352107c38b870f0a0e142402983ab1ba202a424581cd091e11a41d2807b076602f45c283710dda17aca7841cd883e0eac0e68dd087570eac2efc48f088b156c30443ab874a33aa0d4c41f07561b442ef8b1b14120e941d186091ba22fcc0d4805300f602f446181cd87ae37120d4c6d1083e141c28581cd03aa35348c388c31bd206a436b844497e70eac2ef841f0da228241d186091ba2050469c8d4d1185282658d829d0a1614348e085070a12123c0de81411a7214cc8c38a09118618247258d0896371c8c38b870f23e202a433b859e8bbf142c28691c1083e1c8c38b870f073a2c6c24791f1015219dc3388e030bbe0fcc6a184509637107c1ce850b0a1a470416881bd19da14e46af83f08ca315cc2ce43ab853a107c21387230e2e1c3c283850b039a07542848cfb07562fcc0928199035634dc58d8b270ca247c405486770ce22be47018b2d073a177c25886490206323a5f9ccfb053a34ac20f842717e6342c6738cfe97e70eac67d829d1a56107c21387170a0e075428482d102820b2c504834117e631640de85390a6635d41e78dd51b0e37a46cb8d59298e32426eac50b0a1a470418e9197042e46a41fb4d878a0e142c5fb84b316360d1c6164d759a56107c21388c31a72339c6cb83d91995316667d8c589a9b0f5c1ed8cda875733ec695841f084e35fc6ea82d10596361c6a685551922225c3fe933d075635d26eac29d1a56107c2138d37015219dc304839d19ce35d269bc50b0a12511c16b4d0b8756342a328c50b0a1a194458d4ced9a6e33b26d9c32d1d553616a0784249abf18c48cf4d4f8a0e142c8c38dc498bf020c01144fd89fa317a1cac037026645e41ca4d09837a18e420f84271bd2365c6a78d2e9187141c28488db1186138c2708af8991700c49b543b38a12142c1d993f319163422648c555055e52fa62ccdc50757107c1ce85070a160eac64d8c5915210eae20f839d0a0e0eac96b84b314e50eae283850d095e0eac64846698cd214ac883497f930e25fc27089809207240c57c4c59896612f462c4d4f8aa6472c99e4445888a379a69bc6d70db6361220fc41f1b8a141c285811e9a231a04398902699f71c5c387940099f3514c56d4cf39afe34bc1608de8992f050447b43f582960fd23bcc77914f12bfe63f8b0709c22bfa63fc4e309de31fa5c8cb911731323e6f38d971a5e3b8c6a7839a991737841628d2c87670ecc6888cf9055e33ea1d9c3b31abe0ab469b41bd837a123a5bec15f2211107e5be841f1b6610c46454b7d96fa107e9f6841e9917092c6794b7d9baa10bc6d9441f8a12143420f8dd5087633ca078c1e901e127f606992b49207325c56c46b5a51e27f41a489fe8bcf)) (q (ReplayFast.packedGroup 6 0xa1419f52a5858249e21fac4b307e9133e27184cea07b0aac952453f83ca14fa66bc4392741202e25e880a98ff13b463f46858c961a12363c7312079190e18c8642851b1b1c1464cad8e6232b2364c6c919ad33763258cdc997b1d0465e529f859a4a7a14dc65305354ebe2bd87229dbf078c76f51718e5645c229fc5010a7d0ad627682b4a64f1cc499353a18b5a565a908c73124211976398865c8dcf1ca437346438972190a333c4b90ccd4e162318e54a60b4c2c18a9304a7070c6c4e54d7f884e35fa9a9d31d27e53cce6b4935298773ccc7a84bb1976230ec1a9835515753c3e16082ab1e1d4dfe18a8a2ea6f351743968c40a6e3427c178536ba0e23abc2169042a69b4d348848311182d4d368848b70a6834424557831115cd4cf60ca8aaea6730c5c18a8a8695372a6c18a831b187130ee5bc835715c52ec65938c3b06a22ec2812ca5d1496297c50b959114b1174e87785d2a02b3fac7e984351fcd346680a8a7e97a304740ee428d851a0cfa5b3d02516ce2de41a58bd096cf34641a88b66a04b2b8c68c8ad09c7f409479482231c7d4cdea6f9080a65b1ca432f86a29f8b282c25b8b1696c351641b8486d90da2d825ebcfc517ad4cae82984a8a63f0d1c5ee4ee38c0e3b8a286c4330a193c0699c8f0114a9404e0f68a56831f404c0c7531b812a090a98ccab116de0d545c5530589d613b4574401d8e5a007428b415d9cc2057477747c389c61f0a23dc47b0e454c0e7858f4f1e8e3c0c30b8f26a5eb332c10c52d78b2e150a968c6d91ccd4ad60f28378a51f0b8c7dd510986120c5c1b84fcb8d821c8a71dce1324f238ea717ce2f1f963cb410f8e429f9708841128e129c5f3f2c78a82231c5d402e71e901707b2402a7f8c54f29d2175271acf1b1fe2088c71a5021a0a2082a807c2171187072c4614f9d8872339a76dceed1ea2421484093a120dd3a766d3813f248123d61c288f499e71c2438a863698c3442452a831714e1236e46d8cf315f2138c6304d2d8432006469641fd83fa04020eccedb20463e748108e9d201e3ca415681d8a483073c04d909e85370ce408e829a9feb0d0c0c28d2f067d38de06b937e8e9b38dc7fa82231e39164e2a4874d0b2548ce27384e3188d48161fc943aa3eb3f448fa83090622298a8fad1f506e147e601f9558a3eb0c6c18b8a2c925b24b474051f186d207728f3c73d0c6e472e38a86f2a3531c2c9f3519585d20c9a8bdcf411ea20f6470c5179873a047a8b2c31b062a2b9a8a4c3bf0045445625f9422a2130c6c18a8c088ba3153c36b85d09e673ccc79b50d5972632345b850cd8c7a3d6254dca9b14bd3e5e732821f1ead39fe73f84331f2d42ae1ff8134a1470f24a1d502f9ebe089470d4a118d6a2842814c6450c9e0b5a813cab109da2e1a80aca81149a003c5214fdf94be528461c42ffa7760bfca2f8a5685ff0bfc9d74f018976298a6b4cd69057b0af415d8ef493c327841784ee38b86150a6e8ca2328ce2d5a354c7310d5132b639987291959205e1b48723102e374275ec13b00453ade76a8fe31d1a3f7c0ec8fe69d5713bca3a4e8f8c8a4be20abc01902ad392e20890ca878f0f1c1b84ded999608526f4c9e10e45379e17587229bc308046edc32705d207720a7c1b1029d048e09180229bab16cc6e8c6c70a8511ee23d86890a8537360f6895e9b933adc34f8ebc9b8b3a3c34c8e9285ff0bfc1838bba93c31a2c3438542835327840d445bd8b7a1c8a0abc01f02ad36a61578e88878f28ec5d183c71759367632790b09b0f361c6ce902f0d3a40926cec69b0d3e40a26cbcd971d35362e71e8d8b2035365e80c900d1db2076480a4d8b87b6402a6c3cfcf1f961a647e34d7fa1a244c2377c73d21ba1bba4a7c57b129d35d60e5864f05de16c42a14d738436447c84f81dc9adf07440e481aa9ad30af47634d61a9860ca2145c28b004534de69b901e9abf402c71e83d52001356637586449aa33a04781802f27811bb685c86ec9a5b1b146964d4fab120dc26a6c09703b9352e36284d49a8b00bc3bb876123f10af615c82bd1eb134fe36e86db212513e63d0885309f1130eaa484c29a7b3d4484382af1f5934de1628ed89a5f193c14b4d2b87de34ac2d044d389a634b2695c2731a5534b62de84249a570fbc03f4d238dba175a690d07b1f5a3e0c80b861720dd34567ab8f530dba3c9a685d4e306f11dd60438197005e02b43ba812e86770cec1214d098d82063a0ecc107032e00bc0ec876f02651436043850c826300bc09893e0816742fc011847d016634060c5841501350a8668082b905423b32680ced5055a3e4a67fcf53032e3a0267dceed1ea20ab47d64cf389de13845784ced83122f0e0c2802285ff0bfc18c8bc287a753741e94ac995924bca41ac14d02450f2e1e5923c901707b4038880a8bcf0a142f347c38d76079c25f94eb10b2210c0ba84cd10b6450c3ea885d0f9a0cc497a9371106a1f0c98c828099b746ac2db844a8bbf12c42ef4cd788e655ba667c5572679332e02c805703b918360e89149214618342324cc5824219549ed4cc18aae3312535c2b114d532f636186f09967414c09f8da6914f12fc3999337114e4c6a648c09503b9323e359834f23e9317e069860125a1316616292e297e7077488f87f29507034c0f88769110e48cc91040a981522a0a2bac0a90ae9) (ReplayFast.packedGroup 6 0x39541fc47738ee60fe27f9ce5507e53f7e03581e918a129161828a448cd732bc25c8c9a8bb7176c255448ba71e122a332c66b0a4a19927d4d38523813af62088e9582863af26e2cdc51d293e9e7f48e3304463c627ccc2c11f853df610f8e6c9997332c92d49e989d227a23a4c0630e9128be7e88a71062228ba7bcd0e321661294253857b0bb5054ea7f82151caa085c0a9952e9eeb180c9414f61a8aa3ca415b8f609e7b3c6c7e382c11fe53cae08c829883634d0c0d893809e033c047ef42f79fa20c4417b4ec385d6536492e87230a6e2f4436186e925892ff61a5835717f935165fd8f2b0b1a336e6a28bd5069e31025e7d44317860cf2131cbcf18160d5c56c40b381660dac19340b38166098c01f8cea84c702cc03f924b0652336c33a80b300fe09cc13380ff01f603f492b87471d86098c1264f2588a24f82784cc090b1a301a131c053232a497413181dd0a6e0cea761c32919b619d4059807f04e60a7419385a104ce0bac72a94952876109c1e993e699b702cc69c8d6098e30b8c1934be997d230641a38b06979f0d4c1a88af897170f747aa49178d7a1bc21cad35d122e2e2a059cbcf04e602cc1ca832706523b0c6ef8ddb048e091414e83cf07e216542cb86350c5e19142a191ab19b631c48989255023d3b0e1ca8bcf1d86350c1264ec384e618c47614bcf9e123c940398075179d3cae5fd858d10192f3e07f80fb232a2f3c0ee4f259e1203f412683951e120c9c05982670abe01cc8a785eb24ba0fc429b94a1073a17e2156cf9b055a3b62784c0b3072a09d412c8d43049a157c7018ec28f074efc3c14ed78582520269bcd371e4d2f8e6098be30692320a761cddb07e139ee9b59471206d31c689893e6816731c41f780b32362123a638c0b318e2376e01f91a298e30e541f84b91972239ea637cd81004530be6108b3b186642bc5ea4beb981e295c25c8c16816702cc1944bcf84b2443c92e4b09a19a3c2a059c0ff01f602cc03a80731d86008c04a8dda95c7076c4409210816702cc07e824c883b14dc8cb40b381fa2ecc1238395064e377c03a807301f603fc1948ec30046020c14e80fd04e603ac1e7841d07de0f340598b0915c64002584d4b525c6466c7a84ae3a092410c79b8ea10aaa066c3ed40b38166121a20ed24b083925366388c6f097229d2337cbcf101a19bc50884b9161119be1aa8bea883b03ec1ca827306520fc41ce8561282e119403a807301fe3b0c011832701fa3b5ca67841d05ae19bc17288c5129910761ce829d0b8a0bcc09282cb0902471420e8ae3202e403474d9019086245e2571cae317e341ec7c1906f0c2e3eb2571c27322f22a345718ee50e6e513c5f88b2495c750dc1338ee517e22aa4a52902515be0fd45714aa98c0618045544bf189da139c617834717e13b9683e8f8520e2185c7d74ed784e61d1c2fc894f0b61238e4718b7115660d545cc4ec98d62133a761c72502320b5a672cce51d2f0b041538fb49d0b07b48ee916c991718f464548e391c630641ab8ada91c70d444714e7b94622e3c5c984b321a91e0e4d18b7114622e3c3c18b9293b73e9c82590390c2e3de21cad02924960e54a3a805500ee00ec126825904e90a067cc828120050e56814924b048e092c814947507da47e402a8275235e4a541ca8329064e276ca624d45901a2b9a1cac24f06520c9c6c4829d079e0b8ca6295750ce2557492185a5219e0e549b5892d25c640da1cacd45072a3b7479e8ec91e224eec74243959cf63c247618f25072a3caa6a2d2791a8a3b747d4903b1efa516c7724d459ffe3b5c8038f751d2e228c0cb8d450f5940a6a3a90288cdf0a2433754b5a5c63a0421b8f52a9431bac3748de8a0530ca419380551a86253c72a82e32ac615f48a88267235e0934a6294a10e8e52548148016a94319bc8ce5495aaea52263a385b0a8eb09a472a5471886e534aa37ca5b0962298a9e6c5f729f9475615f93cc8ee71dcc72a4bd18a5e4752515ca2b06e1046608c8bd0a8bf111c232958494570c6c5154395832e0e528f8c11d023247c414a545d86e216442c68b88a7c352d49f04a498b72108a17bc2f7149131de53e8c7709723212a2cc7391a491c3e387847ca84b083c00b4fcb8e823f2a2ded4250c8916e62dc85bca8a70a7caba50379d4210c481b51d183ea4742216d045085a41ca9bfc1cd26fe2dbaa10c3192841511e08b81bc8b77118422f92630392075c2dd49018efe2402515c305145536262978d88a8833ab48378431210150e62768af8a80b50143e3542d8b22163c61e4de986d637a2a11d0191d5e06547774fd9aa1e4b8c7eb86991fb110b62168eb08a6b4b8c29a5417a57251daa0ace5507e1503e398949084c7253c1318722a81b2a1435547cf8fa61f3aa02c5370a621672a00d55300ed4c6e0c0931aa7db4fb49de53f3a7c64e049de4eed9dda3ab40ca9016a7db4e04a0543cd8a720f325e5c35517954fa680292791e51413682692791eb94f9e82092791ea14f966838464a7c3312c2c68c48a7b32c0c2c68b04a78f1b3c46153c183c631428cdd24b023d276e33884490afa55720dbc53d036d275e4b189db0972275a7d0c01523353b765f3858d17c928d651a83709d9f3b7415f82a71d9d3b767d082ad1db94efe5c7814b14614eee0ca8394a72b3d7c971904e9033228c40c9394a743))) (q (q (ReplayFast.packedGroup 6 0xd1c558445f88c2117c07294c0979701ac5114b83a33a42e432b4475a35a11d400b470fa2fe4be2284c4b718f1016e3878509155a016a57ccebf035d2ab6a1f8aad07ba0f8c7244aada08a0f7c7314903898212d450348ff85ca0b9c19cc33912220772478c729283d12be9ab84af28c22be2257c35706962f7202dc4af00b623c4387824722be0fec921826310da23fc16692ec91ff016c921870f07f612bc478915f10da098c123848f05964bb2436c903263e2f2c195834f12051a3e6038c6b06aa2bd2326c3a919d112be02d84af278d185e5c189a116de25045c445bd9ef21a3a154c2a91d8d11262248aad11fe2f5a257c29d277d116e7e284bd095e281a224c8ff10da2ab214dc215218e470a02dd1b90b421c3c02d84492166366a02dc24b0e1e34cc224805b2372116c1bd837d04ca109c8598217053608542bd8059294e481222dc3270893016c125844922460a748dc85a1084e23c43878247063a116c16682d10ce2011c00b857d2876366c9f4939504262f3c6a2445b80b6112418e91b90b421c3c22d8d9b2ac209d4a62820d07923af48d2445b8892092c89191b90b4223c4387824708b6099c4f2831d053a0b8c72a833d287638fc6a2939488b7112402d824b22460c74100827511e21d1c1b5829d084e46e412382e305d2083ca62825f041a005c09d81430c9a008c06f84632146185a224d1b90b420c941b5805b0bea46e4478870f0496402497c8d6328aa0df474785bd084e112422d943b1b3648167d690171ea20a9c9f3500986520994387928280b723c46c4946d00b6099418e821680b70c9c478836b00b60baca4a405ba8da23c46c4919f23721c3c125805b04ce4a0a02dcd89233e09d41799123090e40241009205230e428c02d91eb08c6037c2da546d91e236248cf81b70e1e4be41948265042e4a0e941943f210e405c7a88eeb20814a0e72a920495532aa49414c2f99ea30bc25f9024995b32b43968737196146fe07091bea8ab19c4194545180ae1192a0bcb7115b60d2c5e648f191e2504637586e90bc6230c8ee4acd868a2b328dcc70f23714026a1f900891e34a5447853c99a6e230467248f1849623c41bd837d04ca4f2418e91231a114f26478870f049634cc132837d0a7632e4243848f1f96045c326847d1d0753fc19248f18e1e46e42d085f7049623c474193f1064e0a74851943f266e4f849ca4e8384ce4fc495c8e552ac923c638791b90b42092c2fb827506524f241e48d9b053a0bcc193920511e23a0c82053c9a4c642cc10782e9249a50448ce53c7a2be0ca29e2c6990cc94d4e9a9911297e706bc7f08f07027e084c5f949db97fe0d44575453b8e1614ea30bd3e90c2e49e44ed5009a66e2ffc6248c472012273a2dec36704ca16f2672cce528a146e61fd91b907e54f0e04d9052a72315549c8820a901320241ad53c18be642e437846538ca64c0219cc1dd06723caa9dfcf2725c640029ddd3c7043114268cf85090b414bb619f833d0e124bb2140c20b27920a0241dc83b26e94e861118e3ca63f4c7c60553399dae09d2761cec3295548662c68622a25f16348974fbd85964fd27adc58d264d24269e1829a8e3b1c74484429b842e37b414d88c29c47388c1558e0e9e930dec1be90d89e1b02940794f0593462e545c693c115653b0e90c86229413457c05946179eb63c147a486171e191c3e8f8870f1f7a42841b5824b01662a141be82651d851c3e059826506f63e847de90a106d6123c0de8a090306121ca7f870e97172e2c79b5319a41602ca8f8c26f01653ef6059826526c53d9e224848909a21922568cb27069a2b42787c0331d011c767878f67054e3ef223dc7130e321c7423d5195a3e20a5a877d0b324c5428618e80b29daf42cc8504e83a5c63a0c21b8f5c9a6f34dc76b8f5905863b1a83cc9ef014a2c927fec317141d3fe660994d116013fde36593a09ec74ce4610831b2329175687785d49a13085c46186c30396085c10a8ded1186006400d8d089e73087c1128f6295932de45bf8aaf16e62b2459746a18e6641e439986a099233ce42eb409381263242621c115175523c64e795271896310c4788bfe95873fe47fe86db1fed08762d6821c93f751b4a46897884c7098c98c430793f62b0c4ff830715cd4e16275801ca1df43bc1cb524183ae490267cd4a319f14e0e0639230a6d7078c4b54a2b83e2079c4aa42f785ee28aa9aec4e91945384601680391c212a465488a9d09622a82939ca7524e6286a8cccc17182612fc52b428ba3320a2c19f4e319fae38c41118f16a58b36e49f751dd8cda19cc2a151c5970a032210ec551043a082a8d5d1ab062a4e0a8d5c95f062e25ba8cdc16102c6381a8cad33914b144c611f8542a1ab0b549e282d88ba7153c2e983988bb7377c2ed50cd9f8a2bca857d40b049941c623f93a8a0df461c7f2504b8ab6123a7b0d0851d5a10ec8404cdb9fd63f9c21d8e8c94a70da440b87131dc6193c19f4a1197ee1ad425f880c8d6b1ad45088a65068e294a406c80d19b53cf6719815f1da939e67b08f3c9be737cc74982231cf140ee78f92791fad20662658818974b2e94924503988ca039492d50379ee245a4746502f9e324b8c7e94b1b9636150a7bec55d1c0538d671a902f04423df27a1ce1b07b63d0a814d499188d401ea0990c6a00729bc2c68a709fff) (ReplayFast.packedGroup 6 0xbd617a85e5036e1f6417c82a506e237146c3844913f62ec44718db716420294164ccf5155d0a2e0c485e505aa0a2c14482c90ac2183c13a42c984ea0f3c0c4828b0926179416a8285053a0b247f28a111e2a4b8c7df42c983120a2c2f282d505120b22249c49304e9183e30782c91b121d1c6ba4493a356062454d87cf29ce50dc2f282d505160a1414485c505921f64982894b241a1c046a291f71b0e42a462042c9841e4672145c275116206242f2828b090215841258e03236242cc7bc8e3522f22a340d48df3014a0b242c68b1922ba41e2164ce391fde3f740358493140d0a2e45881890bca0a741e7828b036e1f6486a8db71fca3f6464482c88517050c2f282d5022a1af412385b5051a0a2c108919c8b6b0b549c7848686d713b426f8b1e851f10845468d17035106268af8c83186a47d494a87d90c86185c0c48a851f42521412382751572093c0db82991b6e16d41b588e3115a00fc1474189986a4a543ec8ab9252a190c61a8275049e091c64191f50c2e31e42b0812d0bf20dac22492a903120e84147436b9e2a3b4c7b78fcf10363f0219cc36b22a20bb4177825d0671320e94a8d89232e30d494a87d91572091c3ec81b7052e0a5408e92a90bf215846414c358c86185c16c4af98e163f6a321d2950fb2190c55c81151af206f402283fa9573185c152824706e24bb457c46438c2e4a5414e8247049609d416a824f186a0a148d887d9024a0fec0968ab90c8638ba61ad1b1048e4a540db861721aa4c7461a85b50fb2320c2408772990742cc1fb4c798fb20fea61ad0a70a352fc66e48dc492ef0a949ea897695f311246c349bb854a25de2248d8706e125164a280a51d7a28c24a2caaf157a540c55a45bd9daa3fb478c8c591fa5126608c8292891716f424585b70b8a0bcc4a294ff1a6e0f1e1b8887d02ae1ccc63c93b310ba3d6c41c83c7174628ec9ba849900d64a024a2c2650c2d16f6192848b8b6e185c65e831d09160b5a2dbc61700b61584240915f0b7a05044a2812d0bf206dc2d985b7260223049e48d2110fa438c192494583ee0d9c3a093c104962fcc1924657a862320a2dec61706fa016c240856106ce195c2fc8d89036e16f42d846578c2e016c240804506ce178c29d8cb91f96195c0a2801f1f42108c7be87728caf185c1be826506f60c7468443bd877a129230bc61704962be230bc5c500b6092c12385e5128a2fc421f85f70cae185a390c72112ee26ec1a389868c2f168428e851b038a0724384870d0686432ca6184490c2d195e194805b17e21794240851b0e161c241658657002e09d4107832697e30ca402d8561128a4444a6149458652016c1ce894495730e84240851b0e164caca7c84a8928b530c02d8ab9025a120419390a10fb21dca321c6b51a8a2034321806b12892f4ea138ada972330d48bf8ae892031ce41bc89190fd606fc48045e584962be42f24b638ac217dc3bad111035d17965f885e500b62e44123824b05e634dc5b1812d0eea11245d8931d17a63c14a224bd39dde3abc67a933c96c72e442f28d3717e2091c2e285f705e616841b891ad16c64fd48da4b6396c62d9c25d944f16ce2f4c2c59327266231e2645c3db20c52fc6a6185e580b615845c891110bca092c1238045090210fc2fb8c8b1af233945f84c8b80b615845c891110bca17dc21f8481008a091c125829d05962fc62d0874726062fc47cd8e9b203e46b46454bf197e2461c652847b27aa4caa5c8c05b073a2e427fad0a1064d05fe0bf809a97c7428c14a4b9184962e440d78be31572091c3a3805b0ac251dc2fc83691b12467c67c4be395721d1c02d85610bf243345c8cab91b12467c0db805b0ac217e4a3b8747025a091c12582f30902557c5f18369064a438c9e4887d28822e4267cc1b719f10da62d98369219e428c7fa4cf988924f248dc4be385e60b2c0a090cf17c628448d68c8920312f8ea209081202e33e45f151b9a35a0dc2866c2d7064e428e1b582e70b612ae655c8274a01b1f44a0c4ab98652530c02d856109020ca41658327041e428a3e8c4df09da2ae23bacd371d361f4480c9017201a3b6455d8ab1097a1dd222dc45b219a2bbc2598a0080f7014c03d51ada02e406c34c901e88bf118c72a845e8c2f34dc80d87d106e2185c2c58abc986b139c2788c34a2ff1394570517da91217e23bac4310ee93c1678287d084c3098410a50a38a762e0a652cca510d9409e9ed853927bd402600a92dca00b0dc45c784b914613f168df84649e5b0da41494c81990212ec25e8a7e9c97008c8df8e4a9e533c9c0cd8e809ba336e48be4ca58d6a130440649e7866e310a321c72112ee190c4f34c839906139c65244219ba23ca42108a269e533744a3394689e230dc44d484bf12b13c160cc819b1ced2e5e37486eb172d3b36a32848e96c711845b142ad855a0afc1538ecc9d7b01ac7824d6380d63142591ca0b13022c8c7ef8b0c962307c4588891b165134ce380920e98f326ac7ad897518f226a25fec15508ea438a56acbfd165a0d3456a4ad195a20d2ca414cafa6ba32ba63cc1e70a312e4e7888f2d05563daa210c4b1097e287a0abc37116622aec5d68b93281e26a206fc42102ae037a5eecf2925c640125ebc02d006e37fa5c3c0b50182008a089c04127de35e4089833c96c72e045b78b87204e4dda230cb6316de)) (q (ReplayFast.packedGroup 6 0x1b7a091d11f02450f163948a048783195c3888b01164e139458e436d867a4f545e1436794164c4450742b7842e15dc36793ae84230b240c4837082af04e415b40df82ae037c2f7881a83bf1ad4035872081bf055c108826504e2037c0ef831d0cea362410b41df842209c40ef80df842209c406f428f80d628e2108c15704220a3c0ab8f9f051e055c02d80b308fe157c3ec938d0ee50a3e0ab8617042318c413480b31ffd055e0ab829d079e0db421385ef0bea0e742858671002e0844169828f04ca1124458848a851f055c123824b06da17bc2fa850b0ce2005c10882d3073a124c5428fa1051e1a142448649113a11d40eb83c0851f0db42fa85ef073a124c7d0827522ee0d9c12581570a1619c400b8211084e0a742e28bfd1ece456c1e783f10aea1c9c14793e684230e741e291b1041e08448ed43c5892617ac321436d82ae0db413282710a1619d46c487d924ba3ffa1b6c36d04d218c41e283a123463ffa1e2c36d04d218c4a0a436d82ae092c123850b04ea157c33a938d0bf21f642d9836d22460f141d0847f08c6147428d81c5038e1c2c1a184a9234638bc71a880d17f61ad4390866f28fe358a1e2c24b02ae448c123850b0cea1f642af85f9271a124c321841d0cea0a741e78ff7078a539c81d93d91a8a14ea1e2c8ad125a088429a436d8a16157c0ab86750bf24e3413a829d0496091c2e2836d090a11fc0d784631b2e11f475b854116423fdc508436d84ea0db40ab850b0cea157c8be87d9271a362423183f10c860f142508488964b088482246339f4e18cc73182211c3118ce112821f1ea910b6456892d044210b2316cf391ce2088470e4449851250920abc157089209942f785f70a161f5c5e892f90bcb0ce410b444982ae17bc2fb824b048e0f3c28591f50fae0e742f281af08923c547df947325c51796285839d23ae190a0abc1570bca18cc2f6862d03963a3a2f2c15703bf5044a29415782ae09a431885e503bd2c8e1dc93e4964306bc23e83068e1f4c2c50544498e1e112238bcf3311820a920e9c1d30e2d141e2839478963f4e7c6e8465798fe195a588c183268903c625b80f0961f1cdc904426180ae09821dec68907792ae62878cac952f0d9c7e54a8381764742269c09709a528ae3008a82941b075c74e4a078a06344222bc38308ad1c5e0e28716940b12e498b49bb8122330a1b9c35306e52616158902a92970a9c6d94945a2f2461a2e8c4350ba1142e06f839d280e17d4285493f9236392a2dbc5b7164a2cb42708b1e92370eec7e24541927e2c8c0db87330a321504506891b14091506399831b1eb6260c2a08b0e927f2c94588898491c7073c0eb93c290370e7402d47d1810a4df45ae82348f8f37dc1118eb08f07031c89141ada23e06b237bc0131a191a1e0bf860f827e04e401145b7995e13bc2718ca888fb3c14a11417d835605f40c1847c8a773b4c7e481971d150be608a82f889173c6493c8fd285f30be4329829288f703140234295a4820bc20dbc1ed1455047614b8295023a463206fc24b036e16dc0d780de867314e43439412836f06dc0ab814101bd06de16c815781be055c0db42b783961bda0dbc2b70fb2206c06f82b7036e0ce415288c1030236241239301255237543e385610c850f1e65594a318790da626f8a9686730adc3ec81de856f037c15b81578b6e055a15bc0df25be0adc06f892b23ea17cc1e7824b031240bc240853b1fc212a443e91b11c0638d215dc70b08f50ade0ab80de83130adc15d4157849606ba06fc339048e037c0c4860f0ac2055c0db85f928ee122c2db837d06d22f8c9d482650b8a0bcc19294ff078d122e0ab87d91b120ce406f82650f06077e799881a82af183c19c80df04ca06242e2848b06fe077c0e38157008a054c6bc853b054a0bc417b83c682af054c69b837102ae21f41e3831b0fa1183e247860f1b120ce406f82650f05206e16483708f0702f410c460f80b60ce412380df04ca0d9c0c485c50e82178c2f9837f038a071c8c6860f0f051f4651d8f7514251e0e70181530cca3e843c189e129b22eaa3c1c2f705264ea41e3460f8be6142e70186428673062419c848b01be0c746c4850a8673183c3ec82d9053a092c0c483391b12158409684811a960b246448f53211a3abc49f907c8ccb39541fb43398c1e1f6419c464387e20fec02a91ae8c1f037c2f982d904ca380c2f2d1b11ffd16f659284e719450ce616c814328020fea17ad1c90cc90b26a3d850728f9037e0c485e501be3ccc17a81890bca037c16c83710fb217946c38247049611244fd8bb111c64c743e88bf1014a4d0416442f584ea06242f280df05b2092c17a8f3323ea0f3c7f2837123ea3c442de8d2b2aae3714931894485eb17cc0c485e501be0b648fa8e031f4d0a2e276958e81bf09d419c85610516062412380df05ea06dc3ec85f919f2183c86742f581be0ce4022828b0312179429d8d79028a007c9b842bb9d963e6478c40df8312179414583390ac2092c1b68481008a0bd429d82011af21fcc1528b8301ce0dc41de80df174251043c142b79d960adc15d8f268a0f1a7434f9090867309d4321828b0312179428381b70e8e1f6440d8db7090e3b34a23847d04020fdc19c90e8903723044dd45078516141a35ec23b1181190e13a828b0312092c17a85078be6478c249c50707f5) (q (ReplayFast.packedGroup 6 0x199e528831714950ce614483388c3f099c72a8c7f18b51766389870b11862fc2173c70b05ce03a209bc74103ee050433a8837026e245a0b5cb650bb20d1c0b58a568bb329340b5c61f064e2acc5ec85d917d205ac06f94fc82d717645f48be7166e2f640b5927d1ff105ae5b283471b9a187c1798ab30bb22fa425f816b137209cc95c8be511da199c5ef8fa317c105ae035816b033232325eccab30bb22fa45ec85ed29f92f665b28b37068e187c5f38bd90b2201c426080b30b4239b259bc61f0166374476e8b3717fe16840388e62966f17645f48ab3166e4ae430f8dd11dba2f945f382f316ca07846f98ff923323cd46ea8c0e9be7176493e8be8966f37445f28be7137e24947ef8c0f181a1a340aa91470c3e2f9c6e889bf00d63b740598bff0b4223ae2608e6c8c3f17645f48be711d617b45f28b370c3e037c4df8bff00da162ca7385a100fe38e259bc5d917d223ac2f68be517ce2acc33a8319166d23ae4758ab29b9b1cc439a8dd117c92cde5b283471bce2cdc2ec86f517d12cde5f38bcd06322f645b281e10bb22fa42e285ed17ca373459b86031dba53326e6c26701bd0c0639c835f06021a0c9ac894696cb2b6c5b28dcd1601379e03881eb0e72163ca718cee96cb2f9c567c3cb14052acea0b8b65159e0d145594b65868e0d445b24dd59f46328c6064dd18bb22fa42f68adb179a0d2ca7e8b7091d71764a7e8be88c3f17645f494e724fa17645f485ed1dba295c56d8bcd06962dc495c8be717ca1cc42e28ff92332187c60695650752202c4758bff1f46303a6e6c5d9252a2fa2666c0d10e6612ec0378ccc8bb317649758ada8bb30d542ec4dc9833204ba6e2d0a1232d16762b883e90b3936ce63f83ed297536be0298dba9b2f037ca5c4d878c5e3f1247bc8f70165013e05e804f0022074c0d280509aeb110486f4d638b5a16ac7c04d598d660d3cac34d2f8fc20d6a09ccbed1fca34bc09c80b501822d8c96386ab265611dc55d4d2f8272031c5f68b63149e4b7c80a811e927f48bc4a3413997ea2fb45b18a4f25be4b1c61a94ed1fc206bc09f8139090637bc254811f230e498449f90ae97eb2d8c37a4bed976624ac8fa4bb3a9fa2d8e5b18bb300fe34e46fd4b638bda293c5a6805b0c65293e5278b631767037c05d8bb2949f2d3469780c70dea158c86f8bed07d62afc23f8def2b1a4b1c254867525be09149678bf504ca293a5face5517db1bd46978563018e437c5a68d4307f1293e52783291c69293e4a2887d065238bc31685df29520d145f68bf50972293a2efc4df0bbe4a6c9d84d4b848a4b3a697cabf035d32be07a92ff0cdd32a6355853b22910cbe197837898fb156c7014b4d969a15662ac855b0de92d8e6cf8b62969b380c39e85ed0de61bd42ad90dd0c112c6e39e863691ff157432847c18c0232a234fc6010c062d321b5d50f0d3e1a747b5413d86d631f2023c13d008d18ae47f91948a6714cc29787c08bbb1cf42ad86e90bba18ac6ac8b1a9937326c6574d118946251a1ffc3ff245134361fe92609a13052c25f806b06364ee267cc85f037e489a677c31506f1330e0f584b90d020c6488e4cb98e56173ca8f4caf876e546c9008464995b07a403684c10e6a0c64a90933e9953034c0f48319295e52943f7876b104e47bc07a4ca38e6e484c9084c9b876e1c3438c903499271c2cac94c898b5a08da641cfd524f23c72200c03308024ab263fc2670bd5249e4938e2a96db526c5b64c7998f2304c0f58a7a98f307cc8094c658e5e1b9261ac70d23952ff62398e8721b21c4c9c342b1856246f25e9c5ed00b5245e48b82d6963312dc58c494195ea25ec576894115b12e465c88bd2826b2bb409a8aa497e30bac10b4be383c602940ce4a018ee6280470f4af7a92e2bda5e1c5cf15412ec62c78cb09757180c74c4ba787b20f8c82e4ba18e063cea5c1cd9f00b52d762b0805a965b399c84883db20d12c9e6038af518ba44cc6354aef87b63a9a566c3a1083528061ec8f448b7b2bdc57784b914010dae1b585bc88c3098c8c8846112a7254c1a88acc922346cc354433b8442087c7274095812a24442df833a93b7276c5c04b218b161a9a55dc05d00451d367328f570446423a316c62d0e99063e9ee818e940b097c6f3411d8c9604724eec3c31bbd261e80d93a11e4d260615f92e29237246c7094953a8ae2b62146d0cf0519252e1ea8ee6925b349c72e491b9c460a9c1608e2c915b399c70c82af1c510a8615089528a3f22b428f82c11cf922b673f8dae8ea3154c3a8489d8a96151c2a28f6c88eb403423a941890373e348118fb9212e3d7484a87d98b5a252a1e3c3c729461c82251c58b09450a3614685428e4350b478443c78fb21c841e347d98b221634631475f8a9a1d7a3b9cf4307c60f5c70b44fb832e13ea154c2ad1e160aa4793477191b616dc99084b5193633bc64947218b1e3192388d44d15cd11d623a84e7174d0dae287836b18f9186e30d92ee8a6b0cbc29a466f865e19bc0f489c68dbf07849b546cf84d253fa343c5eb1fe51a1631a85b88cdf0cbc29a8a5e8caf3aac98a457590061dc22a0c14124dd14ee00f84772655053e6ef814e8a6b07c46e640e99e5a34ba045c08b01d1142e008801b123513966b289fe894313bc27689dc891726044be84eb130d11d68068aba88933c1c343441d8e52) (ReplayFast.packedGroup 6 0x1fbc3f4878b0fca22540cf81a1248e13346328613020e04c2487c04500821142273c4e7121d0dae1b595831e352b8e12280c506d9282e0fb831e8bbf2dac6b6440795ee4c8c9e78a0a870b0e14043840689cb177ca3f84e4958704140954ab3818e114254ad3a519952a3e2b99006930b1ce495a45298caa14a20a7c14f26a51ef64fc806b12e9159e6ef83248563549c037807112c500362a6832d0b5a0ac43de87a9191200342cd856713092a1e1ef908691c712c4a7548c5996a2c6a014c15f00522312389c4270bad12ae47184ab2a5e1c4c7714a3597ee12f472f466983ca442a03bc6d90a9a19a2024c04900ed1e3603980768ea31d443c6497b962625ea50bc6db1df9252e4a58e0685bb1b642a685ad05ba21d44f4c7a70f7618f49d149db85d237b22e1c5c31d8e00a470c49cf83b61f2487e49b98e62396a2d8c543217216c4379497790fe42d249cc2e319b91f662a887d8922f00141054907a0e610bc84448c5820a18f49ff42838586041431e828290af041c16193b51a4d20de9b79566906b553c87047798f3e21fc3d08035058a18ec4198d528ad315a46ce404f8396013a3b9c54f12711b7e0f58cee83a707440e943758bee0dd2173c71905cd03e602b80f88d770bcc5f6466f8cde14d628785348d1b079c36f468b8bd22d72342d12317e5199e0e8945e8bab153c2ea40c38392030c8df464f87fa4922315c1bb243d18961b187290d061c1a30fccf9260d177e0f081e303ca257a200c7731ea90dd61ba80df02aa0dd406f807304ce3ffa1bac3750c5618942ef8bff0bda092c123861f1896168418b8f7320763c7c7498fd7010a0d4410484008c3f17b49f043758bda4f842ef8bff05e617b4624873900b6293c575861f17020dd43f688870b8a188a315c5df17fe17b4624873902722bac0f283770fda221c2e293e10c4518962ef8a4f13b6187e2ef8bff0bda312439c85f30b8a4444527867515d60b640f2861714ce33bc3f6888704ce2cf430193e12939177e138826f139e1714624861f0c4a092c8bb8c470bbe18ac575892b1d4631342708c448c5745dc62384ef24663134622874106fe1b040e288570de118968bb8c470e6e07c48b6885f110e4d841328b3c8c3f016c5ae8d9f2222177e0d7847d15d5177607b91812441170e01580351c0d16ee71283e31f0d15ee2bd8f550a923cda2bdc54b0aae411229dc53b0e721cbc643453b982a1cac60c4417a252105a22bc6850f5d0da614e8328868f4a840ff8616867337dc5778eb085f30be427884eb15e50be6a1c8c66859313bc4f442bb8a761c4c38c85c305750b1e3bc84eb06d10a5608f85df185d0a1e8d8803d00e633aa11ec07301bd070e5618fcf1f921b5c7e6418b8066356a0c2c55f0bba2e5a0bfc18105f20cf20aac27322b503fe31d845680e747c403940fb8c9e18aa04bc2a724f100be042802f020a06541638d1a80eb5024799407384ce395463f83f100ea01cc07d80ff01fa4d94133936324ba14e404b818502aa15ec63f817e830b04640c58c6f1e5505fe1268273052a04b4a088210812f03fc133936326ca03ec0398075030a025c0c5813d85a6121416a409781fe01d407e826724ba15ec0399363050e4d940aa9241118a03ec0bf809718fe09cc126861f1b1250449508fe7059204f20c2c2671caa31fc1f8415581fe099c72a925d26c64d9407d807300ea31fc88781dd05da05541698ce305a905561338e5518fe0fc419c80ff01fa099c9b1807501f64d94039925d221e077484f8099047a0554176824704de025c63f90d9068e04e43f981c303090d1e9dd8bd1162225da19cc0ff04ce4d8c03a80fb26ca01cc92e910f03ba427c176826f18fe0ce439f8bd1248625da19cc0ff01fa099c9b1807501f64d94039925d221e077484f8099047a05541768247229e3954232826f012e09cc3a381390fe6070c0c28d7f15663f0a0c2c1851f861f145b392171469070e07f80fd04ce4d8c03a80fb26ca01cc92e910f03ba427c04c824724c1062e08c82ed1a9a008a0c2c94502d63f1a08dcced2319026e32b94f6812f09bc07e80ff01f601cc03a88b123ea046c04b818b0636026c7b182671676395490387b71bbe30ac0a581c3030a2b9a0e1c1e12839062e13987cf012e298c07d91f511620bcc1338339142e49742978b231ec62b8c903409780ea01cc07f80fd23ea0c5c18a8097141e061688f9308813703ec039914f2ac2119204bc317062a01d403980fb01fe0bcc66388b104e61f3c8fa811b030a2a3c281873906c248dc3f787e70fca025c011909f050e325433d870b0d162a5492e86bb10d61804543846307fa43647c88a9a812f09cc3e7807500e603ec07f80fd023648dc3f688870fde1f943f3834703ca05cc18b831505e6331c45891f5030a2a3c281873906560d8404b8a95118a051c0e1809b04b2558c04c85bb144e035c7b1409b83160c5413987cf0e720c5c680809b29ce10644838f6315361804312927d1785025e3ea850306c222c435d911724ce09dc118809724820ff47c8924915364a5455040979162331c17981dd05e2025c33d845f10d618047b141858d1a43a40aa828704ee07744628171223e2a5450786bb068e48dc92f8330823747d44588cc70cce0a1441b80230e4a046c0c28834906f47d4a2188b08ccf199c18a831b17a9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x241d48d9b09861d2c3fa83990a92379468784f319c101266a18108800f00246c740018002001c2138009021214142818d8f1b86374c2a783d107aa00ec63f83930fea1d2c02483ae800f109c00481090a0a140428184431b1e370c6d883d1000e148c290840310e60eb2003c5050a02140caaa8813075e001c202400180120ea401280011ba618c40c2823d07e506160c29404800300146df83d518fe00240848d8f1b860f440008db1163e490c1ec8c4687ab0f540048d8f19a6153c617874b0fea22ac1ecc4351b8d0f5600483d51b2a0f6466443d587aa0f4466c40018a0a140c2a7842b17e6555440883af0fea0002124c661004900260128661000b370c0028d8f004a158c00484a5105a200c4178815021234142798cd3049211046ba8dc1079e4e646e742498212371c2828db10b5e506c6a082491ba5129600284fa80130014a9e84fb1a09001628285010a06370c1e884a508da11ac0028008894b1414281882d1062200c3fd83ad075e148454940098012149466f83ae88632ff43858850885f129457c84a6821335ec6e3843107220424678850109fe066c21784f4886333c40128d8f090a10c42138d05004a140427f847f1b8e55046df4431909e363c2188dc3004a158c1e7938919a60f8c6e74431909e0f3c6c78cf1086200944298025090a34146e38dd3032e10ec28084ff09ea009441a884c90a718c40c2812c8863363c6788025090a34146d884311b8d21463848a84909f13ec67880250a0213fc6c78d05035e371c0cb884f15e655dc578484f99e2371c0cb80250a0a140442788512aee2c2a428ccf11b8e065c01285010a06326cabb8b14909f065c01285630a0a140428184ff161a2c7458b83b71599201e4038cd2906b20aca9e8660900f552c330c47f1b7d13ee01284851b1d130e9cc84c319c113de2418024821f19040878d8289e7140c27f815f07b2201c261c5050a0626b2161c02d006e32da012cdd7004a374c6e382c31b1e10d4279842f90a21fec6678d288587371c0128dd31bae0b0c67884f71a0a13ec28086610a5e14c42ae839f1b9e34a4162884f085e20d46d88dbf225611cc6e184c30446368c9cb8cd2909f1b5c2798853112e4f146e144fb884e110427d4661a1be19846e7884f07d6370c2618da2909f334c6e7883d844634a2330c3cf0a0a140c27f8dc107d2370c6698da302be20f227bc2c319e2371c0128dd31bae1b5c2a6850109fe370c2408dbf0c7634c4aa88427085e20bc4158db1109e224404884f7297a19840c8829d0d3a49bc9f88d6689f754e46d842c39bae00946e98c4d1b7e371c36b8c451b1e215427d82c31af513ee36b843b09fe13ec428887910a6225c81690e4989b371c21d8d30988f140428184ff18f631d2218c0870a0a1404218953b188d130e28184ff07ae1a6426193989027141428188131022200c3fa8a93075d311e28084ff086254fa622c50109fe455421b94d490ab1204682410999e2371c21b8d8e804b375c623824b021200923bcc5550ef1009612380df0496375c0128cf11a8234a46bd8dc71b1e02142aa8c44804b092c6eb850109fe15841d39111004a35ec23e8dc70db613dc69488630f462152084c427048e33c46a08d291af600c4aad87a10ec204246e34c479bae092c12380eb19e235046948d7b010a155416087db0336371a622c4370336062a621c0330a9e4f5a617c5050a06012c1ea83ae97e710acaa24bf1a2be3be25f6c26f0176448c8fa4be994e60c546054907920e423a5f3c1ef2a0d2f9603681e910ba217c3bf876902da06fc35e4be18e061aa245cc72b11712f7e7f48ff51cc519a639a86110cd1240e48185bc963337a4074433182e60cc24edcb19141d072e0e589da8b63072c2d844578396115a0c2c1cb030903ee0e580fa940b072c5024499839612625ecc1cb25e90ade0e582b69787072c8e2468583961a125d0c1cb1e5529260e58a488233072c08c45b9839616e25cbc1cb1bc12e160e58dec9703072c6b940a9839602a23f9c1cb0fe52dae0e58b848c8b072c3224aff83962bfa028c1cb00a122f60e588bc8e4b072c392472383961c8a0eec1cb03b92d9e06f824c96bb0bac12c8094837b06f48f1807329c92a1697d847329ad29a60e5910d117a47724f3c0551b751dd627781e725e6451456540938396024c12146bd83d24a2a2f4ce55298255922b6d19b2879117612581af08ba09cc13880df0c62091c2f6814104e601fc5568987072a12347de863288bb092c13980df0bd217bc3ba433580d6295a190c27301bd0b9e542948485cb1b6451f425b83960b2c08a82e716ca0c8417280930d7a096c4f385a1079a1ebc4608337066a1c8c53481dd08ba15b24f3c1cb0c5e279c57f46bd85964fc431a837d079a1af413a432185962d741be832096cb0dec194425b839608ec12d8c4288bb11748df804507e52d7685885690c5e0f3259bc8d10b162e82591c68b0bf1230e0f28a568faf346451847ab8f564db2375cc8120511ba62af864b0fae150c37486eb1185268e5b88b95171a51644d14b13a23e06aa588c00f16511f7e15f80350fbd2bde15391008c17182c931903895df01746ec459d8aba1672551c0451af1184e30983150c2607ac139943304ce52ac55187ed0c06221c4dc83708c2728fc1aa89f8826313a4358817503ca) (ReplayFast.packedGroup 6 0x86c176824d00822e1c16a87f28833275c8028c7717d64fe474a84191299161e76082d706e1154e52b8a7d12c64d6c53a454180722f5a01bc037006a473a292ca571502395c53c4523864e3f921edc1ed096a1ccc28c885d10724dd43bf868124b20f6c79d4521933e2dec59791fb16f1142639a872f1961141648189db0b790bd66e486db05e902a607e80a88a0739846459088852f399c7ac822321210a4e1498653052d14061be8746850740747d98f891de6424c141907489ff2ae428c44f5a496037a1f7c5730aba0fbc139859a87df13d47be86310dde16541f7839d0aba0914317863504e213fc16c85410282120492a8091011a135c52983c11422406227fcf7d04e213d41ce855d0756358400c854087df13d41f7829d202e397c8438f7d0c3218c484286d90a9a09147a88f830056082c2d6905089f73b6436c8a1689ef407436b901889eb157430442b7970a060c15b44f39476173c51f44c383e21772256c25f29b112969e989e0894707dc94942e191761c0c17044a18afa01745c0448b8ce219dc3034471a1161b64846446b8c6a0bcc62b857304d251d42f5846b18c2167c236c55d11b111ae31a846b04d215cca3a860b0bd618bc2cb814128ea0fcc1798c5723ca2a6c13488b10d760e74a73838b05a60bbc39186c50ada4094163880088d709c48fa44099aae536c375435d96c644d2180c1e106264e9a043cb05010e2bf4180835d04e625f450184b900d607a492c877f0fd6442c250435d810e2bf4582835d0972280a1aecb051606021c57e835d12fa2494501435d96060c04582808715fa1a049ec86a911521fc42528301095a280a180ca0306362c12043cb0506022b6c0438aeb14060d741398cad12f90d76582808715d62c0c1808adb14060c646f3430188e22c14236808715d62c148af8b0103e22cdc2358b02810f2c140438b0106022b3c56d430184e2280c581808716020d744be8b0527b2056a043d15f24aa2b6c1ae8d65160a1cd4501831906f21fb444387ef104e25f464d8afb01a6124447d88fd1606128c300951f24a24fe46748be70b5616042c383a926e6021c6ef880510062b1440a886708120c021aecb0504e62c0c3988a030986122c580923d10ba219445087f106ba26e2245ca0304e62c0c90a927d0e8a2c1c2458ada8987280c1398b03160a222c44688610fe248f458092150e8a52bc56d44a584de2b6a251c97d16061ce46928afa894309c456d448b83d62c1418c94ab09162bac26084a2891707ac582831929561fac450872b0c324f64a8e8afd19362bec7ef924b12f90d76381861927b22c1418d86df0d522b6c25f835c88e309bc4be446d8636280a235c1f104da333455344498afe0fe21aed15f160104ce2c6861901d6171406f85a100fe04cc1ae84490496390c23582f318c247d418b831b1da222c4a798885114211b473a86db1ce111b632c86c714b64eb489186b488d703ac06f807f0c32168471c8bdf065111261ae80eb01be1714035806f18c229540f794ab0fda221c90c435d81d60d74035806f01be171439882651a2e28621aec0eb01be01fc30c85a10b1a398a099c0eb01be01fc30c85a10b8a163439886d10bee2d8c2f9846b089209d4125836f1c3e37f4721863300622f4c8888df51c160afc1ae87e30fc21ddc3cf81331112041c73a847f1cd111ae5b180eb01be17142c6846b00d601bc4bd8623111a1fc41328c61130a2952235cb630bee03ac06f807f0c3216842c6824b04ca37f42358e39062e0c6ca7380a513fd11ae7cf8616889303ac035806f056225eca488a1888870b042aa863b2ace132c448889910561e8c48b84708117015c045442988521304284442994fe12d453b440b886a3d4a202c02b1c090b264bf82c913d6138c4f84403891612844ec89f08373154c87c415b83e21ccc03584bf063652c498391890e0a06fc0dc815a87b3100c1ec81af059e0faa201c64b03ee1d0489d93eb059a4b2c14c43d99a961e446b7864b07b22e840fb83eb865204e21ecc2cd02710f5622481ae875f52a4a3784b3097e30aa000c0010c490c060008300875b000430d43998002464a1c0c00121910b0e000935e849300043ac423d80021e4a0e9c0010ead06160008706821f00044384109800221ba03cc00110d5013e3268a2a809302bc77482bf085100963209162801328141934007872a123413140058ab619142a140019b860004002803700120f7c28184ff02be131442087fb0732153c0038109049634d2004c007009232ea003c04919a6001400083df02be001a000c0011b46363c002802500120f3c1f58806801300940848dc70ac614146cf8d750492374c6d890c52835001668284fb004a00142418d04800b341402783df1a524ca43fa882b10220094002855b0012058c08480410002141428085031b7e368c6b3846d08d6043c2b882d1001614ac31c8d5503a6102c2a187910b8236c2002c0051b9d013e0028dcf19a6001403c80011b460fb4027407999a631fc6e7404f99a6000497080551b45002600281090082000400483cf07be373c6d18cd300aa31fc03c40099a52001e28184ff0fee4ca2002cd29000a0a749ce4005800a042402780fd235d001641e8cd280030ea400280090002001c0248d9b09861d2c3fa818519aa0e046ee418589ee012400382c30002)) (q (ReplayFast.packedGroup 6 0x33a424a8a77056233a41d4804f07420e7c20d40d9825e0ee463c8a5714f60c8453e8cf527f608948d040b9816202e40e880d901b6183c8e640b983ea0c84097805114ea07ec53e80b10772295c53d82671436347c5f68a43223633d43f782c7104e060c95b81dd07fa2832028c1fb016204bc53d80b903ea037407382c70306473409f810100a216ba073c0b901770ee452b812f14f62fb467a40b983f62a041dc8a57025e29ec05c835306921b745188a4d19ea060419e828505fd02e6097832112c607ec5408a7d0b8e02c40c883b918f2295c53d872b11ce23a491590a90fd61fbc3f391ff058e1b543d2876b0faa286c6db8a4d224628c49a680b9017603dc03480630fa24f2c199810b02f21d7205dc1bb01da0ccc11380310fa102e693680f30376033c066806906664cec11a827b176d02c61dc8a57025e29ec1908a7d03f62a0439588e711d2027405885c70176258c05c922b22c242a493687ef0fce286c16386d50376033c066876b0faa36dc0798157149a01a476c83332676075c11a40b9813a02c40fd8a81064202ec05c80b50772295c1a98349146229340c0931d175e0cf42118285267102e64b183b9025e29ec0fd8a81064229f453a855326661b7449a40b1813a04bc1dc8c7914ae29ec1908a7d016229d4300918f246a10244b140b1813a04bc53d832114fa02c450d86050176258a058c0e70c2a0dcc0fa80b901621284ab2437382ae092c1b98a31082e04bc1dc8c7914ae29ec0fd8a8114f20b1c3588cf5003a0bcc32c82d8882f350c19089630772295c0fd8a8114fa36dc5268349127a391479789130fd90dce19089630772295c53e81fb15020d4ca85870106e629fa1dcc26f14fe04bc53d896303e20c840fd8a7d04ca286c28b858d0c0647ec53393fb08aa047a097d15f29ce29fc9218087025e299c0fd8a81064229f48af8a571c561fac3f788390fca492c2558a75193629dc28d851d0e121c340e281c90a16432c23283fd07520ee49248a7909b2105c234839f093616340fd8a8114ae38ac3f787e507fa492453c8a7f14ee1a043f588a1064219a499686590832123a255c8c314ae0c8453e8601128510a60c08285118d04be2cb94e70956258c1908a7d0b2e295c4a387ed110e1fbc3c587eb114207ec540872b11ce23a453f858b1a22095c31184290e0617fc2fe85c50b9610c4351932d14f2196c36c86d714621e643ca876f025e1494899819f014220ca097c087025e050427d45978e8a165c8f280868b2f12ac4b195290a2f0c8453e81fb15021cac1329511143512ae1908a7d14fe162c1378a570812490c04388c316da099c50d440983f62a041a9834906aa28c4526808702822a0a1bad243010d07ee0fd8a57064229f453f94e70b1a0dd432c867506524a5409c8a7b18f2021c476871f0cd229d4341840914850dd637a84ab03f60c8453e94e70272021c4618a7f02660dd44b18b3724fa29ea255c3d517a507ee1908a7d03f6163453f41fb94fe12ac0fd8a770d02145a0fdc2651d0607ea28bc32114fa099450d826f0e62145c4528887225d145e1908a7d12c604cc39881fb05e61a8c32c86f4895709bc1908a7d12c604cca7e41fb864229f453f81fb12c609943d88a1a864309c4a73925514f6295c190911b0fde2184139933512c50c8692a8a7b14ae446c3f788610dd61cec139896303de047c190851708ab0b1c8f58473077a4d0c22a87d7073e19dc24343218b2e495453d86eb023e1cf452b911b0fce076c3f788270ed61cec13989630642454c53a93331a4a027402f82691436194c93992b704620ea41fe83f727a20e841cf84aa8dd71bac2cbd25514ae29ec39d827312c629fca73926b0fd61fbc45088612562299c2ca8597266233d408f863108aa1cf43764455858e115498546ed8b2e16542bf90dd0dda29a432c867b0d451bae533827300fe0ac453f85911cc5194e4b18a1b13fa29d229dc53b18f229f4540896314ae286c1a991ff06ed15866e0856c87ab0f5413980df0ac117e60d786528ac3158486f911107aa11740438eed24aa1baa2d9c03f0b5d0f56123856104961e4c06f938922220e9c00887e3280a36242fc812d0b661fcc13a8633130e185c9ef847f07aa22cc1548ca51a411fce3f18d890f26037c2b083a70022099410c47e38ac21e4c06f91110496293c32947938496091c2b0826f04ce1e4c9c4911113ca47343f1918d0b420dd40b58e551b151f8e2b083a70022362410c4793879e0dd42b080731b12166c7ff45558aaa1544849478d8b9e22e23acc24f24b90b9e07e82e685730ae41598ed88eaf08c448e4747849a2d9c8db470783ca07bc4ba470596be4e3473d46df8b2a4b5a11fc23f067d1b1e31780048cc3198401c80311d4119867878f368c6f496ca6086368ca711f404345bf8b7e2bfa326c19b010d11563628db48787414c01191bf078611542334641a16e173c99346399caa15dc232461b8c3647c46ed462585ae0ca230dcd2b0bb918360e495328c0f110430645dda0363c9c1108fc28b8300e487545bd8a66380a2d7c78d00f915b6a1e856d1e7912be257934311b50bb6132824316cd086e31191811e19075e0828bb680b3075c10d805924b609a47be848e8437156c02c83aa83af15cc02c925b04d244e402c8dd90ae6496c13382691b2e071c0eb90d70222) (ReplayFast.packedGroup 6 0x6ac0facfad1f0641ec84290170fb23d420d5c27303521d3c1d780d317ce07d4a1a417d8b2a182c29e929d04e6027430282d1059a0a741798d6f035610140be818309120fa4303916f048a09a41388d21021719bc0d48421075e042ca4386fd01e9181616880208997180426545ef81a618048a09250806f00dc76245bba15a399229dd2c7117907660f481d889971cc431344bd863a431a236c3cf0ae609a472a925d08da182221fd1f520dd0d1e2769202867b03445ce420782920b82101d3eb005e0dfa0ecc0d12695066e37c87010c4d0556017841b083104ce19092910996493a096cf851f5e3bbc80c87bf1ea501ee10182071e15016e75a8da91d0100be017807b0336016c1a3805b00f6457c7cf405b867a066c02d847f025a05542428b830b4200bc03f807b22be0ca419381af059a438c28d851d0e121c340e281c90682432c926813320163294830413380fe1714099886d12823b640ec815f1be10cf60cd807b005e457c30b419ba4aa01ee20d807a81bf37dc0cd8e6080f7037c19e802f05e61a2c5c1805b048e01ec25e82750c2e093c24281af08fa170c29d8987087e0e9c23f9411002a04b459189392abe0aa41e08ee4887f171421385f7087e469422f85bb29ea2bd456c8aed289225422ddc3390bda4e4c3ad87a7114616ea2f6cba71cb114ee06f805b005e01ec19e82f8897b00bc06f805b00f60cf41bd82651caa0be42ec845d834e529a1e3cf47044641ca17cd4b72105037e345802f067a037c03f845d0496091c13885ef0bda0f1c1ea911108fa12f41e082f90e1e4c744c381df146912f603f84bc878f261c1e3931d078212f67a99089044639821e3c2710c090cf6318802f0a75055606f802f8b8a09cc1238155249609bc01780b31706016c21f85f713ca099c9a383c7090a1684059847d130e117c307833d059a4fd21e3c02f02aa09bc059827300b62e0c4f293470bee10fc92582470b8a0f1c4c3861108fa12047de833d19ca2fdc43686b5097a3482308c26f0166099c4f2845f130e09cc3078c710679183ea1b8bf710da2fec35a84bd15510f1e0aa827311fe016a017c15504e6016c925868b22222e0c123956104de0c9c13985a1016603ac179943b078e38fc75c8f8f1cda41ac77d804b070600bc947460b8c6a1b1a302c86d28ea0f4a2e9c591125d015e10a80570c7104ce5388961026629ba2cbcf651155154e07e803b2819141612794fe860f0c1c2828fe48a8f3ff44ff45179a86145c63f853b81be168228bc5171b822d7a28bc5170a4b014c2d740fb86f603ea261c60301a2130a291c0d30c02130a28bc03b007a17e2255c74103ee12aa186c735061a4b92284c39d2ae113ee04e8d0c89ef19645fa44ab84ca1afa250c0b30271126e39481e1136e12fc352449983d620ec8854495892a2754137849918cd1256633849509330f2c605449598ce09c40ad8c6a88ab180439b92d88847395430542918a7a0a44121441b82aa037a20cc6510c65105e14e871682ab55840aa807307f110462789136881342f47864405a316022c94943e78b5a174a1dccf591eae3a047818deb0f4e21d465f8f52875b3d4c97190428743078c052878c873f0c5c2c6894306f21c0c3084373a2ee0cce0fb81831d46022c0d54323824a55ea190ce2b1ca2492216ec72d0c564a62163cbb118d906964588522834713dc80f408b834a4b2c02081a3227e46fc85f808a834706940d181410082077419280b5213d0aeea7d832285570b8c2b4429589624c4c8d988e284f72a2424c423f8706151c6c9422783e607c44e5422585560b720fdc411089507d639d937883af01b435e880f07cd037618a80dc839f0d5c798415b8b1a056a0e5c731225d069e0e781ca831f1b2c11f41798e7214220bbcb6307b104be01c84048217143c14a4101802a0aea076c741031d039e30e83ac81bb07ac48040db850a2f3a06ccec704423bc205dc6c1034d02e6275942e816302749184079a996400a028d53122cd013e0978a7b03f6013c98583b914ae2a048528086809f07ec54083b914ae01e40278349149a08ec50d8051025e31e453d832114fa33d48b6929717da258a03cc0510772295c097928514f501460fd8a81025e29ec163804f046206441dc8c7914ae0c8447388e900a21b7436a922b0fde1f9c3b587d500f202748918a310162258c29d8db7149a0ccc0dd817902ee03dc01380ad0e921d6a058c1fb025e29ec77b82c680f307ec54080510daa1b740978a7b058e060cabc83b914ae04bc53d922b0fce1f543f7876b009e08c41908a7d12c632bc8ff81bb0162286a028c04f0772295c0978a7b03f62a041908a7d00f2258c05c834900a2293404e823b0c0a286a05cc12f064201e44b181fb150229ec1dc8a5714fa1cac05c40b1866636dc52640798772295c0978a7b03f62a04204922b0fda221c3f4889518f20c8453e872b246a527c311870100f21b82027c12f14f607ec058804f03ea02ec96a82c6817702ec027c12f0642258c02780b10772295c53d8a7d03f62a043958051017348aca85949f0fd21fb43808895110e1b8431180798d3229fa028c1fb15020ee452b8353224628c2027c3b914ae0d7c0978c7914f60c8453e81fb15021cac0288a750c0202e44b180d301b20b1c36e86d52456527c3f787e70fda1dac4138079224a))) (q (q (ReplayFast.packedGroup 6 0x24b2217c2830db2153416c8d370b8610bc222814f00523d42222cec71e9e215c7a8442f8a9a082c10f879f1daa3dc443f85ad0846349c7c9814f1fc50a0e7ac8e67043e3fb213fc23700060a0c13f44138b5a108a014cec700523c2a141c003015234dc2ae85c3005e15cc92d90c71caa1764008801b05b60b8ca628e030c120dc457f8d870dde1ab46968283081e104c2178ef488271b642098eda885f3d647da8f8b1ac6516c83b44138d2a1a4436c8b351c6e2e7a207d01f1c7a3e6c76c8b7d202d09fe13f83bd85c60ab4193435b87f2437a156c2e306f60df4484427f9caa261c01782f907f209fc679833f04e209cc01791e7064e50ec5f88ca484ff39541fc82f9005e09fc13a824d017e4d3c6b0427f9caa0fe42ec837b22be117211bc0770005064e171936280ef00fc29240039e6e000c7bb8077208a064c11182211c923f4c12c93632ac60a1c85082e307e20ab4a2e41939e6e01dc8228193044639220c9c077208a3cdc138822101663f4a03bc191208e3cdc054904900063ddc12290011d42556c3ce887700ee18645af90f480ef000c7bb90011e6e02a482482451d42556c3ce88770f3e21fc0c890470582064c28b842700ed064e7248191208e02a482480031eee3cdc800916b0f361eec10f8fd304b2376486385d900320b6c1718fa504fe0cac12192ab15fe1eba0c8c003048e3dda001c003208e00bc20d81911e6e3f4c2d08b2483233cdc0019047005e3f4c3188b2480073cdc1de8193081e3924800875701fa104c7e982b30006111482440038b5a154436c842f0f4e08dc001808304161e7c3ce87e110ee0d6c8838191084e49ba217c6d90fba21d41ad91070322109c17344238c7a35744f492a28827103c724875701fa40040c9808b23c60b2c1688fa5207a4122207cf3708263cdc01581930b5a1544800840f053a0b2c168820b1f4a41244f4879a881f3cdc20790490152088c822440f8326103c75090010116010479b802b0b5a218c160879b13d235e47d2440f9e6e00ac1de937b0f4e1e6c111904501524124431900083273cdc2078e490326104e10f8fd283273b840c99045081e104c724419385e60ef42d68f370aa215fc0549049058a22243cd879f0f3a1e9c3f088770466400436c95350fbe0d6430181930f95103e79b8ee1006a0ef42d6855120020afc105879b0f4e08cc12785eb077a3cdc01a855120020afc105879b0f4e4dec75085ad0466093c1f4d4151b5d0ef61958423085e0ef41f4840f207e0b64889440f9e6e4124770840f11110fa61f48ea100820ef47e98f37043e149472443bd88460fa475083bd022a0b2c14f43bd885e4124211832b1e6e3b8444484570f361eec1de44579e6e22243cf887f271e40fc6939000885f108c195864b085e3f4c1668da0888b02a4592442f815241141108f3688473e9419690008827088c79b43818d261a5c34d8380881f1de482043e9846233f21dec2db05c629ac7d242fda4524b4c8f442ef8a36183428e429f81164fba146c4f3009d09b675390670866416a0fdc5cf09d64832054c0a918f906ae00c80130b5d042e05b81fa8153111405486350c5e1914002855b021606ac33c848505a506ae31a84450c5e191436f86310a75042e222800504e209a413986350c5e1654318855b0756431c211815305de004400c8aff102e4aac362824d073a0274064851b08d6042c7f2418f953a01ac4f8417d800a3f0a096ce8d032a3f0a08fcbc505fa3082002c00524aa31f2002c55b000a09cc70140058afe156c179802f02fa1114002829f059a31f42ca860b023e109c14e83cf0cb214ec1ce84470826103ca05828d209a2f7416485b704e2523c32b8bf6823f31f431a817d005e047c9cf82690c6d047e017817d000a0a7c16682d118fa11142ca860b1dda021c0c78269049a4ef43e24005800a09c463e41018aa24082002c32706520014338855b0ae6380c17585bf0a8500162228c7d000a02a61348686800b111463e85950ab618d4317832705d61c8c362860b0b7203e4ab485a5065219d4166905704e60014213817d05e60fa42ed9255035606a41e0809f0259001614f826d0f5e001418e811e800b111413691390ae2001414f87af064e0e742ad8e9f02020b34017849306f60ef40548450877b4e04017866684db0a7c1668101088a16540c7860a82030a7c002844502fa00bc2ad85731b8a380c139816b064e0bac1ce867124aa0fcc36f8aef01f22bfc22b8b970d8a3ea49308101271505ae18e826d218d047e14f8005088a156c059839d0ce21b7c2494005888a0ef41f4857107da013c1e7817d085e4a7c244811f22be44e419482730e86122c14e89d7000a01ac71d818f02d512262ad83bd0ae2166c7d5855b077a15c4367859a885f0ef42b8855b2172166c01792e6877b0ef433a8567252a047a1dec445077a11fc30283bd08fe1114217851707e510be08f8ddf1f550ef622282f30afe183c1688489085e25141de8ddf1f5644e2217d25522be10bc925851d0a3631dc5f589d703921c349fc84651299183e8f093d1278e047a303c2710165181650483f282fb05f414fc55b0ae6166c017860b0a760a7a0bec44505a206bc2ad8e030cea05f413886cf064d10160218b1282fb4a7404e82d1059a00bc179817d038a07240fb88f728ea0fcc8b7847f048a) (ReplayFast.packedGroup 6 0xb62032ca91194219aa02ec273009e2cf45ff8c490c06252202ccd3f08e1015e029805d07f101161e0839d11b500a62a28f568017002c00180250ae600a4002855d005e011416583ef1efa05ac19382eb090236ac31a8aff102e0eac134824d00324aaa022c0250052435c2b980450902019402c802f03ea096402b832880b300a40128005008a15cc86b806519ca12047bc805910f9019608a82e31af242ec505827a80b349547be4025850e261c014802f004a04541658529229a0b8c08693db204e4b0c14b82f907f214e429e8019042e1bd4a14825904be498c0bf80e9084a0df4131840120be237422185ec804b00a4242829719ca00bc02c8e191cc63994714854b004a104c7124025852e38a431e802f004a39947318e1919ca09641228df72ab600c43ce939110ee023c2c6871327e5016614b8ce5005e01647aa8dcb211e3ec4015916b0db218f43cd879d27221d2c43b806500360964ab19065048a012c3e38077247e43d429385a70b5216ac5039073076a114c9f64077884e4fcc48340658b5a27a202cc29719ca00bc111889d1eae3c2c58486d900b2019478185ad13d221d444895350b1a198a032c427005e3d5c12c93f3078e10cc1228e8080b300bc7ab86d91e1601ec1128f0304b2558c2008f41009615ac11f85ab048a3d1c9de93ed06563d4c2298f2910120ec2014c029050e18ca014cd2b08ae34ac0aa842f013202a436c81890052016470c8e331c4a397c122869d1bee00c424093910c76397202cc02901520624695809902aa10bc36c854d00b2087c7a88f0302c61a745778f4122f612047a794b31126131a02cc0a903121b642a685730aba3c647b8805922d6091412c8cdb0f3e3a34863887f247e52f42d284a51fc500a605481891a5602640aa842f046209341f78157090240f401480651e323f9c7f1883722d5019610f8f510d3a0dc2014caa31c51009673292d11c79002e00180770015004606c8ed4801b0b641b8400b8022093c00185c3004a18cc04c825902aa02a42178f33001a00a40058f71043e3892005c0a907de153412785ad04161e6c3d087a70eee228c11a800b00ca087c72c826908821bd42b0828c80cb3b5471990ed1fc900a62178d91043e40da006c63302aa02a412c824f001a0fbc1dc400d84b23c0c763863301520554217855d01323c9c03282690b3a00340a78f0a804b004400181351c3200940538f4f020600bc7ab80a91eb23c9c36c8d370a9a09a42ce8f510052444c11d814e820700940548f591c3200bc7ab8ec7049e0a741f78e811e4e06547a983b90dea06bc3af843b04760994043806f073a21b2053c025015200bc7ab846900cb3d6470c84451e4d009670c85c3049e09647818025014e01947a7829d05524534299835b084e11047a988191e8d029e7818205005e3d5c7638e811bd602143d6876100ca3d3c1c381070ea6018c67f80a680cb0a746629070804b096478182051c3200bc7ab8ec70b86093c0128e811bd602143d687770256019408181051e1624e41dc40658eee01943a9412b9c320e0c7a0914d05f23c2c67f815f158501960328cff02550096781802f1eae3d542a2802508823d4c7a388a30f4e21d468a90d2804b3d5476385c305f23c9c0fe856306b63d4c23f914d216606647a78f0b05b600920fecf271c323b1c0af8f590d320bd47a941358b860044001813503fa09b2138c2e31f6107f612c824f04ce07f2136ce0704463bc20fec01b005e08dc2d6855103fa09b4733827104161e6c3d3898704660cb41958e2905c6351a138c2bf1c7909b60178237044609b415f901a84db088c2d6855104161e6c3d087a70eee08d44c3908900164e6a11bd245211d07f6444879d10ee1e843bb879b0f4e0b142d69169046a1f1c00580830086261c883842721fe032209ac0110006157415140998c6602a4141401b9f0e088c7124011800608dc13f80112ac6006c05483f8811f398c7328e191cb2161447a401b8522558c008801b07f2015e1be837b0bb2157454a8e030c5e025200dcd6105210046148802f0132261cab180570a5e14c42b180f90432085c1228d37298a004400c801b05c609b4121808f04ea33cc46283410302161c4fd85d304c5023e0758a8313ca07f43a684610682464420083390e2a184c2868fc51591015e1488099011e091402b8011043211bc29b8243270204d2136c26f04e251740288e62826b558c09a802f08be0e940d7847d0bf23d84483826d07ae2a9457690ab15e104d61d293e280af0a4404c85d9011e0914ab1802f074e06bc02b847f05f21aac23e844d277a4d0ca0582ef08b5015e148802f074e1bd469b84270132558c4c385c3035e0a641fe847d05ca531402b940b09920be409a8a01165a41b4281855504161b6427c42e595622b0459686db0a050a661d38291005e1132047c291005e023a04cc291005e157414c808f8026023c04c844d074d0a66148855d0152167ca9685a1048609c4312856f066e2bfa148c5c30c66376405481550032006c69b82d9050610bc86382db0aba15cc2b68291151e103c64982e485230a44898829884ff08dc001827f084611760548632884718cc72a8155085e108c22bd30f1f8510be7cb8fea82ab1574318815488470a0c16c8d370b8615342178e071c4a38642d6886308461e7c714887f029e)) (q (ReplayFast.packedGroup 6 0x2fc0b1826d02c604d4213857f015600a408686190016006c0128039014d058e09a80c50a4904d62bf813500160e441f44135817e02ac014810d0afe03f41398619026a002c111826d003618cc1c880390b5a022c2ea88e5227904d62bf9475020502fe2bf800b07220fa40058391005215fc4c38e55026902ae1228029012f01f4005402981fa025c055800b01fa025c0198e19021a00a430c83e111561fe443b8d150bad025e2bf8163017e025c20040bf82fe000c8fc80bf1c3105fe1e7857f072236644f3936882c704341228f030b5a18640058ff10816043607e8f57001601f41c8857f021a09a41f4410d81fa491203ec03d006609a407e8391021a01f411b826d1caa10e41e99279057e261a03ec17f02c601f20bfc07d021a0e44019826901fa00f40b78439258239544a5416f9caa05ba03ec0a9072200cc13480fd007a24a403e8e55285504361c8803301fa00f40bf810d0152399c4948a8700fb01f493c809905050436019863302fe0e44019803d155a155c07e8297046e043462187ff0f46261c57b8fb1044638a20bfc39102fe00cc01e8aad01fa08dc21c92a5130d05fe1c88163006609a472a88d882c7058c134817f24f24a9415790c705c63e6a0bfc39102d703f45af4163806603f401e816302d610e4217416ba54a115a0b1c269072200cc72a865901fa00f4737816f1c2a3e720aac18919cd053e9718002813334dc12d8ce4806700cc13485ea8067181c01940979ea202641eb80968053152c014403384e636b407e803d0066002c1c8883f120a0884a76403384d200f40a780fd235233cc30c800b00663da41cb87ff0ff21e8c43b815502c63d5c78c85d50ee6175c2938f470da2164c689869b26c649747ac93ab17a1058e07e9279053a0624256925d16362f420aacf551fd224542ee414f81fa186401e814f0066002a0a7c00b1ed20e5c3fc8877029e43dc8478f5704423faa0a7cf031f0e08847b840a78b5a39541e985d480fb03f430c90931cce335c7c54073886e002a02ed1650a8d00f674d803d1d6a3a0400581d500ba3ab46fb8eb107ba0a1c0e6405d814e00f601e80fd1d66186400583910cc23a0474d82c100b743ec02e879f0a5625da01ece8100e637dc10f807d00b63ad401e800b1d020e443308e8d005e3acc74d90fb0db21e7c3ce87e110ee44b47548011005e09d41b7835906564ef4126407d9d02016c0aa8eb480e7016c75a8e8102aa016c75a807300fe3a041d9800a80e73a0463f816b00e63ac202dce9b1d02002c03e8ce700b60acc7468005029e4c6203ec07d00b6109c28b814f8022016c00583911d5a0fc402a816280fb016c03e93191d1901f602d84270a2e3ac41108e8080e70884746403d80fa00f402dc1d51bed00f600580731d0200f473b8ead00b63a9c1e88cc11d1201f43258391029e3a3400282cd07e24f6c8f89008829f01f47408221029d01f60058e811d5a016c75383d1007a39dc62c8eb4807b016c005839102fe07546fb803d00a601f405483f083ab3a0402f821f0f8e0014746417f9d5a002c02d8ea707a23a0475a93290ffe1e8c1438df702fe077202dc05b03aa07767468e81043e37da0eac05b1d1a3a040ea82211d61075602d8e8d1d02002c2b8851707da109c91281d51d69016e02d80b300b60154756826b02c73a0400591af1d3639dc15f92e3079e0f742d08eb080b73ab40058df707be3a042be914d0f8e44e402d92e282c3130499440739d5a058c75a81611d1a001403987c71d0101ce00580051d620f741c88e8126323a6c0398643039b260473b4163839a3a340b0c16102c639dc1438df6839b002c0b58df71bc61ffc3d18e8102ff002c016802f1d6643ec74d416b80164c6474d83cf1dd63a020aac2c11d35053e0548eb0825b02949744095834e02540ee410983c607bc56c41039ae2002a07ec0fd005e18c431940fd88360e8a06fc6830211017636c8100802309cc08185a101d2004407e80df00ba040c13982231eae416479240fd81be03a42bd80030022017c02e826f1d623d54abf86332ac2366c45592790ffe0a743d1901b063e2bdc13840df8022017c0178632817f0f8c7a8405d820609cc2d08273020602fc125805d1eaa4f847ab840b0015017605f80110206002c111839104ce09bc125956101be35dc847805d01d710d484440df84e6040c2d040118022002a055ce811eae10ec7a94097a3f23d02008c09700220e4408192572632099c07e842718fe10b402982190bd24eda008c09718fe0e4408180eb01fa495c98c826704de49742bd82872ac24d8c29b801107a6550c3ff876301564dfc0e6838b24f2090c6a840abaa861ffc3b180eb1d1a04b4055409997163d4204bc0df012e02fc04c810304e602a49f08e62826b0f4c4c040998b76092c04bc0df0cb2025c0178098812f386406f80a90722449c71e826f0cb20264ab083d3012e49e4714829d27e9037e70c8e6701be0b0471e40df826a0e4406f912719ce386206fc1351bee38642ab80eb005e091c0c48e251c7a021406f87da826b092c70c8e651cce38f401c90fb0f421ff42e08e608257000c7ab8f271eb202bc12041079e4e3d5c7818f590db20f9a081c0e904ce395403983f281d30e4400540d98722455c2a785490152423a053c0a91d69023e699801c80f7512c6204077805e) (q (ReplayFast.packedGroup 6 0x31ac1a78072809301245c4807504de27440108af5279a53f4624824b00fb029401e406180922e240108af500ea018463185e7178201f46358c69093629ba03ec675197901260108af500ea012403e81c500e60d5c63593eb048e463203ec0750092008457a820318d60d5c039ca6f00e6018401094ef00ea01f413789d0809301cc030802115ea318c62e8bdb069631a41c787c314dd008603a806114de00845ed92b30302128c0458c97171231a493a83131fc900860108c4900ea01cc03f81af01061d0409b892b13762e240178049269e1bd2041c07f035e0274537807318ba018463180211892137c635872d1bf643044e8407f94de01fc0a08b890042312403a834d18d624ac5b18a4f01162d7a03fc07318ba018463180211892137c93a9022804301d40fb806118c601cc62e8021259a09bc537814117b627445c484ab18d613841a6807da41601ac720407580fe01d4250807f00be00444e8806118c6301c39d81f300e62bd4a77807d0812312203ecc0715ea01d403f93cd0bee01f45c4809d06a2186c2284075980e0184631807318ba31ac270809915ea2c9c03a809d0106312204ccc6b01320184631807318ba138403f8c0703e64a34927861b18921714559409980fe301c1a98b891b5e448a03fcc0700c2318c0398c5d00fe312426f8cf5250a0264635868f06a62e240a0815d14dd02666038061002201fc631807318ba312426f8cf513a21cec35d8af502ea029415a8eaf1712092ca7e40978bc205dc37a407f80e601fc04b809d018e2c9a04bc06118c601cc62e807f18d613846038083250a0d4c8918b8881070184631807318ba31ac2708c0703e62bd43478321249e0ff495d407f80c2318c603807300fe020c57a94ef279a2e241a892848107448c1f5407f813a031c03ecc6900c2301c0398c5d15ea53bc0ba830d279a2e22030c09922be301c921807318ba0184537407583ca44cc19083550866493a030c07500c2313a039c07f013201fc2188c5500e601f41b98c0680fb29bc63484b90e52052c18c83230bbd01ce5378097189201f457a8083014a01cc603409780fe025c04cd29518d5025e03e8083180e1cbc03f8a3d189e034c48c8a6e8107457c03fc07f18c60264635809700fa312416e808315e901fe631807f180e025c04c8c6b01423a9457a40a189de406204cc07f180e02ec5c491c715ea1d0436091750de200bc634837f038a29bc04081290626120c76a409780fe301c04b8c6b0d82471c05d917515ea2e24017834b06fe2f6c0e282470685025e03f8c0700fa318c0418af525e60d3c42c8bdb03b6099498e8b41046203449fe9299189e48e4624408380fe301c03e8c630666315c537870918d236d46848c5480ff318c63483cb14dd01f600889d080eb2bd40f084e902ea1cbc1aa8e2b00221fbc4e8876b01a63b7c89281590a7d018600889d103d61cbc368836f0d1e0ddc3f7876b15ea1f9443092f318c61044624807501ee018403980a10f1624ec2298a3d18ba492409984e9033e049c1c2407581a603446278b41147a118c3278c5c80e72bd40f5872f0da20dbc34783770fde00444e88411189249b403980d3189d01ce0f5872f0da20dbc34783770fde1e2c57a8b27147a318c2778acb24722f6a02dc31d170901662678a5c8073111c2288091091e3b34243890f00460eec6c2403380ea0a82018c11f060a0c5c5de4029802201fa013d1d51f85006e00d80330106009c00586070312016478982e68037002c1c880fd0106186400d866100fa05ac018401b80523d4c04b807300b6091400d846d005240640058039004e09cc30c86d905824a940808427085616b44728f7e80e709a4041800b072203f480e909302de3baa02dc24504d2020c005839101fa01cc02d8ef3212605bc62c405b8016020c69b824500e641fc1c8809700b63b6462c94751abd025e0418029211901ce041800b20fe006c07e861908da041a013c01b015200a4846802900e6009c80c407381fa00a484540278016009c69b805920fe016e30c805a80b300a47a94027804e006c235802901163f9a018cf571e4e3d6436c8c90804f00f4019802700b2006c054802901fa186480c8f532116016c84640298016025c018802900e6006c31a862f0106339c1558ce4812f020c014807302a9020e054801a806300c4014803900e603f430c8ed91de61b746484031805201cc00d812519ce0afc69b82b902f900a603980fd0c323d5c68a802920fe3242014c031048a00c402080730c3203f47ab8f271a4621ec3fe839100363c0c05485ad1eb200a42e88db3187501ce07e800b086a3d5c07e800b086a40741c8801b04e609a4054909305824b8c1e7807f02dd00c601e8073007a00cc013801b0152020c04b8f58804f00c40138e18810703f400d80a9004a026404187630ffe06e40054099812e3ca2041c05901fa0934134803d272602b404180a70656025c7938d2f0131029e07e86191a26090c7a390750b4a040204cc03d01fa18643cf88792ab643d47ab405981fa093400d80a901320622014c0fd1eae153c1c885971c31006e07e801b00523d54126901b00b20a7415982bf054e3fa47788fb10082022c6bc4059805203f400d908f1f0e3d5430c800b007203ac10e402980363d541228096804b01640d1401b84d200a404b80290afe) (ReplayFast.packedGroup 6 0x4ec0438b9101c605d447992912492074c5e6846907fa034c6c083c31819073e3be914302ee10c460881cf06e9065e1d4844882ef041c609804f003630540ad8c1681e3093c13a406d84220f6403680f1073a111c0368b7907c60dc400d8b7b04fe0ff422a84bf1459059e1fe844681e3006c0bb406d80da4a545bf406d84fe0f5c55781e300362dec1f180d3075a13a45bb843116ea0f745b7921b10461dfc516806d029603c425b819702cd0f761eb8aaf075a13a45bb843116ea0f6421383cf073a000c1b88a2d24f212e47a843ad87b20f741e7839d07590f761f1801b16f609fc1eb8aaf03c61cac62f8b6e87b30f8c229801b07b20f741eb8aaf04fe2dc405283e300362dec0698b790e6e0d1a1efc3fd07f10f5e1b8924304fe006c5bd83e3145a2de491e885d107212fc1eb8b6f08aa0ff4229821107f20f640c183df09ad0fe6063926087af0f8c1eb827e87df12cc0b383eda3a612721f1d1f507c50fa62c683e687c70dc400d8b7b04fe28b41f1815b16f10f8e5b9837107c628b400d8b7b04fe326c4928b7487cf33dc957870312210f8e1b8801b16f609fc5b78a2d04af162c39884c107c22234454952304ad0f863b687850d7a06fc97b43df88d211cc9978b7487af01b41eb43d996e209fc5bd8b7716e60ffc40f888107b232e45bf43d984fe2ddc5bd8b7116e60ffc40f885918e62de4414876d25be04b4557438781a6139a0bbcb6f04fe2de41b884bb2766217c4438b7b02ee2dcc2c5838707b2498a1eec37104fe10c45ba8a2d124a2dea1eccb7916f60ea44058a2c87af2de41eb8d3b04fd0f5e399837087ab19641cf42958e660a521e8cbcb048104b60f1812c808f03040234319863212621e3c41b270501260f7804884eb006c13a43c1800a38ca195c08b0655069e0e381a6877707fc8ba409796c6025a07ec0fd2a6d0ee614e821083ff07fc03b413186aa04c21dac4270e090e6625c9366866b0cd408340c383a2030a1cac5cf14c1051e28d8147193629542188a5d0c321cfc5328a630b16490c4ff84e90b4242220a3d2430862297428d873f14ca1ac4531870b0e4e2964300812701a60dfc4ff8175072a11a487184a91482051c1b1868307310e562188a5d0e4e1cfc5328a630d624a44300812710921f944128ce90752377c52080df86c6037a053c143014d01de20d8077005203f401785f508310cfe16a8210861f1cc4310421188360c3c108833f03fe01dc2fb802f067e157c1dc867917a209942f2433fa82203f420d855f0cf2166432383b90052091c19f80e9005e2ab41ca41ff83fe0ed21dcc41b061e084432592f90dd214dc8ce43b5805e1d1489d401781fa0e3400b4211805e08421c6c20f04e90e2e02a956c83230e34a8a407781fa0ed4125841b048e36240c8802f0716084403b8d390c650ed620d85f301fa00bc0148418832350440c843ab807a4cdc80b864d2101064607e855f0496514c1d58191053a448c382808719ce0ece7948f52875703f4a29855f271a092c20d911107aa448c23e840728810e561ca85dc874f440c0dd9202874b191c3658542874702a4695848e872f30b46138adf184a2e9428a42bb94e601ac10142af873a111a0bbc60104ad04be18e8265042900de2a0812f006d02b633a82bb015a05dc32582af27b502b636180ac85773a0c1cb82af28120aea1cbc02f07b23a0c15dc265057501fe5638b2b157a2c445694011802201fa0c7c011031d0136008804c80a3004402842278022089a1c7c0110e0d0e2e008874685db00441764387802214821c2c0112a610b2600882c8870700445b3437f802213921bbc01113450dce00887bc85630044158435b802225ea197c011065d0d66008866e86a3004429a434d80221a320efc01103bd0d2e008840286830044321433980222f0a19bc01129090cae00892c4836f00440db4323802227ea189c01113a50c3600891aa861700447d042f58022275a0d4c01103510bae008926e836b00440da42e5802251aa16ec01106150b1600889b4856b00449cf42af802236e2155c011234d032600880c884eb004413a420180220802151c01112d90a6600888ca852f004446442918022233a146c01111990a0e00889ae84ff00444cf427b80222682139c011134909c600889a884df00444ac426d80222572135c011132909a6008897284cf00444c5426380222622130c0111339090e008898e848300444cb423f8022264211bc01113bd08960088964843b00444e04219802225c210bc01113dd081600889bc840700444ea41fd802225820fac011131907ce00889e283cb00444f641e1802227220eec011135507560088992839b00444ab41b98022266a0d1c01112e90626008896a82ff00444b3417d8022256a0b7c01112dd05ae00889b082c700444bc415d8022260a0acc01112a9055600889f2826f00444d94135802227d2099c0111331049e008895e823f00444e1410d8022271a084c0111395041e00889be820300444e640eb8022269a05fc01112d102ee00889c4815b091419f40ab82ea49243c3819c814f0e9423d40a1a9fe461a04ccf2304463fea04ac725053d020e00d85a080b70dec02d407f84b2176413a831d06f60df41308577012901d603580738c3e48f2030cc6d092a29ca024c1f10212490c602402180422bd40308bdb0092))))) (q (q (q (ReplayFast.packedGroup 6 0x48461c810906c605dc178830315ce334459d8307031a4b6a183c3630e6e04245ea8b611a910c0e1f582f1824201dca7e4121a4862b9c0908bd506c6042412a8c1707424a5462042cf8836422a15ed24315cd09560908bd504aa05cc57380c7117d09560848a6303d204845ea8363147a308430080d306c20af43c7814b04a90af626e83fd09b6071428e4255886230aa090c1211c8e063436684db07fa310415e834282430d8c0908c41182e063436681091b6e2cec30180d124d222040ed825504620d0a090c18d0d9a020439f921d257e46448c685e30be6195409090d10de2341c33a8b18857b04241b1823104762cec8b987b703b6209c440922924d2308451e80e2801b00346b48026801b0af41b5800c858f457c13a42bd804e141c01382bd0019009e0058f19079e4ca43ff87a3050e009c76a4289a5c6002a125c2f702fa130c50a424786360c1417b817d252e28520e3c31b1489021608183030785005e03b84f500ee4a540748211005e01dc8bb851d2486146c0e28709010a0b541258247068616d41448029002e0e341d591b7194a261a042c0770a361c2c28e81c7248603a41dc8211005e45dc054855f048e092c2bd8003076a0214167848305e212a418383b324f22ab41c583d2810b00f423e8ce70316021478142bb87e200a20f2c06b03c9080e1018591058d080e101806117d1080e101802100c2302c4a387eb0f4a0aec7a68c6c80c301848af8c6681fb107c13a40618a1e018200dc01b01f901fe00d807e871b006c1c6401180360042010c01b004110ce00d8516858f006c16343b580360ed20bcc01b02f110be00d84fe885b006c280442b803644e21bbc01b06ed109600d87208847006c249441980362ae203cc01b00f1104e00d8d448823006c3e743cd80360f32207c01b0fa5102600d87ae880f006ca7842e580360b92201c01b1519100600d944e87ff006c93a42a380360a8a1f1c01b15790f8600d8b6887bb006c5fc43d9803628921ebc01b183d08de00d82368787006c54f43ad80362a621cdc01b17dd0e5600d8bc683e7006c0f941e5803607920f0c01b03c1077600d81dc82bb006c0ae438580362b921bac01b14750dce00d8ba286c7006c61e42ff80362eb217cc01b186d0bde00d8a468427006c618420180362d620aac01b02a904de00d8136826b006c09a4133803604ca0ccc01b1771051600d8bb4823b006c64e411b80362d5208cc01b194d044600d8caa8207006c5e440ed80362982064c01b185102b600d8b288123006c5a3408d80363212021c01b172900ee00d8c3e803f006c64f401980362ea200ac01b0b79004e00c80c1018a010401d801500264a5400f801b00ee168401b82f9230e02b46b08d3701da099402d8d4e806f006c2d08632803f0064021929500ee007c33985590ac9007e00d8019008600ec24940199a864a5403b86d10dea30d496394fd0ce619b400c83290e822a5c2d8801b064a0ca41bd82650152091403b82ad1caa069c1098ddf16d6008c96580c9084e007c24284831e7e366c1fb8021230e206c27e858d21323e3c82788d71cd9007e0648dbd0036461c67d805128ba39b200ccd4302724a5403b86f5015253f412280370032007c0468091016e1bdc08d921d28120a8423a862c806f350c09c929500ee1bd405494fd258e09140648111028a047401b81191bbe41bc0818a2e82333954abe8abb04ca080408c40379a864a5403b92c729fa1bd40548139019209142138111028a1b441e7839d006e47d49f59462806f00dc7198ed51c5e066415f8eff1e2e3c842d682fe8333320c0cc8372828b109c9b882a105ee38cc76a805106e60e141ce83631905044624284831af2051405e81111ef20bc410a91db04ca10fa1b1c1991c5d0cd600d839514c90bfe2a790f107350b860378e6c84ff01c4093424997ca4eca117c29d17a1076606780f683af08146058c09180623c452a41cf80e201bc0b7419d9c7a088c80d413b947e01ac1414107805238ca022c045079e1dc207ec5a100160e4403b9187210642148a593e081df09940a940e3809e041c0718c0f003630544928c1681c7013c0718c15182e539c07740e381c6041c5ff8177182e04ec606846d01f904ee2c8804f0982539c03780d30d7a0f840eb876711521dfc3d286a729164b0411740e381c605dc87184691bbe0ea464d8c0d0276021c0838431252a304460c9291109220946749255182903be0bb80ef020d04ee921817681df3f7c12b8bff19363032071cbbb02ee041c2188c11009e0cd417f81e9029204ec07180ef039e2ce40ec8765035e3064608819d010d076602782ff020e2eec0a4817708620cd40f48c11039e2ce408390ef224a30320e7c36301a2490c0438175047a09243da87cd05c103be5dd804f02920bfc083809d01de2ce40ec817b8ece1d943e681db05c103be0bb8431066a041c02781e9013a03bc3b28bbb05fe04ec071814918220d8c8778c0d01a6074c0ba817b010e2f340fc929281df041c07780d321de30320cec17517760d8c083884303a6492406983fd1dae3032071cc190292041c0f4817708620d8c09281650ef61df43c081db0f92450c3b482e11672038c0e7809d00da03bc0a081bb010e2e440ce413ba52a05da071c10703d204940b2877b108605dc2188c111832073c03681410286) (ReplayFast.packedGroup 6 0x74151804f147a0894300915f02de049c1bf8942804f00740ac926504ca049a00ec0270546490c0c48737003a005c0b780430432197c028804f0b9e13ac03380bf0d6240c49c2841d044a06cc45b88610fca4d2428891fd07fa06a4036c469076e4fdc2538719089d019e921818900860864028804f09d60a8c2e7801d002e05bc32f807708f242748f0858d213501461e380268087490c0c4816f05461cdc35d8043024e0d6488587eb114201440bf81a909ee4c4a028c6bb248605bc0218359024e442c3f387d5003a005c04b826d068a48b405f911704ee53ec0da4043854616345fa80a9248601dc2558a4f009e004cabf4027a486062415181fd004e010c10c86bb02de12ec5fa86591756012a021c043248607f40c4801d002e0a8c44288a102de197c25d83111641010e01381fd248606241518265161e0732013d243024e0d6402180270431010e0fe924303120a8c35d8b3702dd009e92181fd0312007400b8353109605ba00ec783003a2ecc10c401d803a05bc0278027031213ac15185cf028201440218265039a16341b28603070245c2028c6b3094609b2025c2650399010e00e816f009e0a8c01381890b1a190407781a8804f013c15192950432173c00e82a32ae609940b7817d039a163430189cf11020c3a00ec2a3009e173c39581412486009c89082a30b9e049c0c48359004e13ac05c8865003a0d243f8865904da0b5c14282c52235009e151818906b247ca00cc12d2302484200bc017030e01b200bc01706e2020400c80510096010c39c81ef07aa501a00bc08700ce50841b8808100320144013804b0086005c3f5877f0e7203640f781250dee05940b4851b073a017c385927f121e0fec1f980c31952062a043c0672842020400c80510096010c00b8739037e02c45f3404b8032565403340438032019c06c808106e2012c04387c10085012e3f7876b0096019ca1083710fda221c4138081003201441b7927b01ce2e341bb8ce90996017c0cb40e7804e0144033801901021fbc3b5804b24f650841b887eb11421f9c108873906be326c5c7900519861a04a8e80e72109012e013929501b202045608b9902763c32021c06728420dc400c87390102036402883cf004e012c083401980ce03640408027252a05141f1835503361fac3f7815f10721e2c02184f126a2247c0b8817507c20064366843109b20dcc234932f06e1066e0139295028a03641f183550e5e5424040415f80a2009c06c83e3252a0514033808103de1fac41c815f00320dc428d851d08621c240e28373280613620afc7e9112a1fbc3f2878b06aa1cbc274817525e249240d085c509f5019e0338370820f2adc64d8ab480cf009c94a8a3f06ea0144108873501b202040f789f91c5649ec027839d24fe111c51983fd081a0c8451b404b83de0de43f588a110721dfc25c814b23be547418c932f0f2e012c0338581076215d487340eb88d2438a028d10906de0ca402881068103009c8af806d010201b4884837103ba16340758027252a0a0c0af86d71d8503ae0758187a2be009a0afc06d03ba009c94a82830e560e7a075c0d900da009c94a832303460dc413782dd065203ac13d84c11fc903ae013929505060b7c3f7878b02523f940af84b9033e09cc21880ea81b3490c013c371030e009c137819b04ca0dc40c380d9004e098c137923d10be221c0e5419b879601b20c5c0a90071061e0c3802701b2062c1b8815b1425062e06c87b106e1061e132802703e201b41b8818701b2009c39b807707aa1bd20c3c32901b201b40138371079607c439b807723ea28fc1ea81c280c7018c0ec41858d060c142c686a881b3009c1b881dd01b20dd20c1c0a5068d037636083ba81b307c47e88074804f28e47e882ff04e2009c03b800b0306036403680dd04e2009c03b828f1cc9037651c873900d6037448c893f1c7a03340ca84390315060e17f8271147209940c1402785fe09c451c802703072cc406891590ed6222c0e58370804f099405980271c660a3c1384027804e353c7f24177890a0fea094c0271c65030e51e8a33097210c45cd4081a4860e3a03ec05106ae0d6a03dc081188204241b18121187201ec57392f300fa4a5c59d407d818602046208363024230e403d8ae725e6216c44a88590faa13bc39b824f00fa04a45ea880d0f1244646ac86b30eea0cc46f585cb0f561b8a094c0811882048461c807b15ce13bc0848363247218a461083fd05f901f6084812100f62b9c03e817681870204620810906c6048461c807b15ce13bc04e87751a062f546db8b3a80f70204620812118720d8c03b80c302ee01ec275908a818704a4610840d250e061c38a80c3219504a60c18121187201dc08483630252135c2398c2b29260fe4604412986c6060c084812118720ff420a8455018e0ebc65992a68103048461c810906c60bc40408ae71bde4a249298c2107fa115423983ae81030bc49e6808100da0d8c0908c390e6e298c0948185185647d41fa4185831a2f541b0817105e21b040908c39044e04241b1847309aa0ff42068c2101a618043c7814921c62efa040c2f1084e1b441b1812118721cdc1138109126624c490e808116660ff461080d30c021154914881f104a1ee44408b3b25b611cc5ea8c2b06c205cc11e8497030a066c35b86b92a3e15142c1910485e3)) (q (ReplayFast.packedGroup 6 0x29403181bf019a01a41f683a6807b000401d8401006216341ac802500ee142405c8275078e118c82a809b07fa0ebc06b9085072e1a0479a86a1063601743698058807700041ac8031004a01dc61c810914c601ac01d80e30092308401e82748093042403d80d3224a46843b28711103e0f7c914403d80020094018810914c601ac01d80e300f630cc61c873700ee02e423183c718820ff47648ae6807701ec6198c39021231cc26f828b10b24a5c8d08ae710862cec0dd80d31842118c1fe92470be2310497e8bd48073004c0058439007900d611d8274806300041b182f903c207c4207807501d900960008f01004a078417c802106c6103c12480ec804b00040148f01084a020c012810905c23022012c001004a043454d8c0504ae297a012c00108020d640148f01084a020c28c94b110ba1c0c45086a918c2009473640199b5e03f2000c01900020094102806b14a90096037827e8033006401282bc804f00a47314025800200640908c33252a3104212808309d2422200cc001005200040418425003239b4013800101061094736803100324a5418d84c11c6600940eb83270652277475f81431bbe38f4652956301b500c600084250106382c018831b1c6600bc1948e731c3e0a742a8803504161e843fe8e6d02c2002a018c001084a020c00c8e6d004f295425a814714b50096102804918123144600401981da07840008029004201bc1b18083084a23aa000c001004a084c94a803b03c200640719243073a0dfc1c2841b01da10442748451088e01ac04e83fd025202ac059812507f60f04a034025a52a000401d81e10032038c1b180ed08221ca4035812901660e7421883fb1e960322000c01901c6000451e8c9b0a360e7428e870d0836072422882ef0072142cab5871b08560fea000c00b0722000420d802723820fc405480248003106c00c80e32486009c0008255186604246108ae70d62034c274800b10420e440b34001804e1cac00c80e3000210c405d804d18350006248841b0032038c92180270d62000456e84e9017e03745de86830062248c490821d0b1a009c395801901c60f3c287884710861f9445088af01be0614351865d0bfa17fc32c865b0a5a1e5442087fd073a501c2628393050e01ac72640bf8032038c20d8ddf21c60efc1ce845108ee031405b80228003180401386b10992163420d801901c6490c39583cf009a0a440b1828d09d2000418785cb0b8e039c42487e5108a209406f816b1bbe0ea405f867d0cfe1e5443487fd0f520e7422383fd281611646d280d5046a0e4c7bd40bf8c02043c0e080bf08b1039e00c80e32486058c013841b01bb492405fc3fd055d0006358888b110e1f94000929101d605aa026c58d0836490c069800b099617bc1c8888b07fa112c3b5809d06fe03d2013d29518824a5453280d7193603ba00cd24301ba109c1e792951722013407d8027003231046198109017e308200cc58d01ce173c90c888b11061e2c3b587e5103a22543738101014a00640f1821b01ea10f460d806b03761ac49488be30cba4762080c21d15ae02ea07dc1e1070a00ec1eb821315ae21243b4812c809b037494a841b193601342138b9106fe03ec083830d02c60424080811f05ca02ec00e858d0b9e12e41cc86b12a3a3aec0ca889f0dc9041e01e80a515be2b9c49289fe81f707840768385019210441b1806b014a12e47f280b31bf10136213804d2a8e185413a404d85d6013419b83fb2096108a013c38515d22b740138ae081bb10c406e40ef807604047ef8c2281cf040400c8c2281bb490c1bf9295083601ec07380dd03c21044076803b019201ac1e240e780f6106c06e81e1082203b41c2803b019201ac278865f097204a473580172142069206ec0d704ea36dc06e801d14960e844ff40dd8b9e163406e811f15be01ac10d40dd8b9e249425c816309e2425a06ccd6105b1035e5328101124a30b2061c47f07f502fe35883868173004c918409780ee1142013c027197102261a883e914c5021e1be80fa81030b54152801680cf0b4c150801680a3020c1e482a9294e366c9f3404b9e660b6400b40438bce005a013c3891115007600e8159004e0d3402182a3031245b442f888700a2049c0b781cb00950146013818906de0142013d2950432457c0134051824e010c1868cf4804f05bc093801d004e02fc0ac81311c55010e01380bf003a056427184e903124a5410c40278546010c10c872b004e073430184c9003a056414b829900a206248af812706fe0d54715918516da1fbc3f385cb0b9e171c41381db0faa013c51e822501ae4ff495b823101124c743aa826d0d5e0b0c31f833080a3009c0218219054600740ac81b700a209b4366818d068608c4979885903b60a8c0e6860304a50146979885b112a450c42c87d509de1acc1a78789202209e48c188ef002d010e0218051009d010e00e8159252a0d340c486c10546009c0e68603077605bc09388d103fa0e749e682dd294606a48dd86c924e21a248ee4027804e010c0274027804e0864028d295031201dc00e815901ba049ca7e801705ba47b2021c02704321b041dd812705464a540b78189247623b41124027804e36dc1364027808607f400e8159004e13c415185cf069e4d5445a888729e60a8a021c2a3004e173c00e815909e20b3a013c0270312) (ReplayFast.packedGroup 6 0x7418d84bf206648f41e58fe510be00043b4833d026e0c7400b8063046e017c0f98ddf29b60ea41f2802080bf48f442e88a110721dfc25f873307b6052c49b8f3514da4dd4010830100be15fc09a83a902ba293c1fb4063a47a21640ed9206803b0164287801d02a6100a00ec01d0072034428780772766216442f81db0ed24bfc04e8fb704a1016602e80390c06163428781cb2962222c44084bf0ed6076c00e9173295a08c404e807704990136192929500ee2fd4009866d0ce64b1c34285b0807f099401c400f89de079c32f800f0736066417d8294801f197c0078c8f09620e5201dd29500ee2afa01cc03904ea00ec8af8b56807700e4513803f04ea143c01d8b5b009a016400c84ab010a2aac03184e307761b045a940638a1e01dc0358039040202c46be404d84ea00e401d8b5b0e8200fc1008a2700d60a2c555835d0d762d4c26f8d7d234202740df8e85024a06ba01dc03f0072080451381e900d624344858275007607ec2bc91f309d60a2c2e7801900f2160c2c487030bf617f434f885d10b235f48d08aab011e1dfc41c8843013a028c04f80cb037606fc06783ef16a20edc23383fd248e3a8c5a9403b8a1e01dc01f80390402289c035805900c647a46be91a110b202740dd92bd108600ec1fe840d0099018e02c803904ea13bc2708aab1d4a2d4a026d24716a500fe0dc8039807e00e416383d0807300e402c803f04ea01b4034806300d6013427784e113ee3a94510404d807e018c03588d311aa01bc0368069009a143c02e80390e621634911920d23d21c0c2fe85ff0b962174450800b11561fd43cc865b0d461a8412394ff0841018e01f806d00d20134287808500ba09d401c81ff00b201bc2c6805f003a0c6c25f8ca3047e0e741e385090216018c1648075222a005c33d8681014e32a40ea406d807e0134287808500ba00e402c806f0e62163413a84ab00c601c400e831b097e328c11f85a304d6138c6b58175222a216437f86811086226c0ea84cd07fa01b2038c03f04ea00e402c84ab00c61b44035807109c601ca038c03f00de013402e80390b1a4fec90685fd111e002a01cc03f00de163413a807100d60b1c1e881fb00d2022401c920c8113137c039c3bb0d822882038c275007e01bc2c6801d063601c402e923d097e2174a5888a117c100fe163803f0032021201fc08d00e60b1c01f8089144609044928b4f29b6431a044c08d007e03a4039858d058e02440ad809b08420edca6d80890252001419280ab014a1c642fd930d2446123c510814109c627da055c0e101ca3a5424740a5876e119204dc0730122056c469805d079e0234229858d058e5454a898cf703220f9c42e885f0e0617f42ff81bf019e022441c88870c461534a6d8a1f093e03fc24e409180ba023403987310b1a007418d88a721b6099ca6d81d4811b01cc2c682c7011a017404884bf02b6328c11f4091803a148c50e408d944609047ef8b4a8113071c18d8305049500fe039858d01120edc73183f103560edc01f85b30d561c64285408980e616341638421210501ce163813307b2046c0f8831b00e5021650c8b4303ea00840ad8b3e80f739e400b407996861634010407584ea01ac0dc92c900e3457c1e8406f826601ac1ec406984c201ac514406384d201ac4fb405d83e207b400e4059858e2d140488243009e056c5a44049828200d620d80a9006a055c126403581020f344608035030207dc11d8a948063298c5078aa1124e2942016c08506360c1417b4003800649e470c802d0255009e1228b87041a0a4a00cc04d079e00a40248059004e00c41e780190b1e01e4132917704020554ab982f301a2040c0a4817b0d7901660138031079e00a400c929504ea000402c83151c660c9c02e858f040638f41aa8349015a10a41ee405d8002006402c831503d64a540bc8d0a80b30f3c014808300f2398a013c3cf010616441e7802680630f3c00c8029009a00c49e38e3280630064179917723e9006600c8591079e00c4026c06f00e20072024c0831cc500c60418026803300641e780830052073c018858f1cc500c61ff83c28033006413a80310b1e0f3c0418029039e39b2018c077022208040aa80d100de07c407b876910be10bc28987410de61b0408c84df09c6023425580ac80330064088826500021044a514019809a093c12c804904ca000418a830900ee2a6c2c783cf01064abc42e885f0f4a1da4443801929e600740378031045645a4713404d84ca000411381ef042d01262c7804904ca0002024c73906f2528c3f582170f4a01bc116403d867638c201dc6fb001500c603780f2804b05340a88b871b4d00060188025000201dc01d858d080200f40248059003a29647298c530bde027402683fd24c2038a02cc001006200ec01e804906b212fc0ad8ca3043901260868a5f1fbe307201ec03b00620094000803d021a2a6c52f806b124a04a461394db064d00f601d800106b200c4012803d0b1a0c6c0ad90331e6a05aca6d811e807b00f4071803b0062163400e804d00924832026c4ed09d627fc532813917660ca2024c01d004a00f4071803b066a004c02494db1c120c9c09c89ff09da02947484049866a00c42e485cd11c2237c00e8001007610042c68359075e296ca8a94b10112544c340885d10be17fc35d805d10721da427681830516))) (q (q (ReplayFast.packedGroup 6 0xa744604025800e3c5a011c0071e2900860038f20803f001c77f401b800e08a200cc0071e45005611d8038802709d4007825900b900460f283ac801f03a41fd400b86120002001c00926320064005837d06f6000c0078011053a0132007c00b0026003c0048003053a45d43608007064a0994a7f91871ebe386c7ae84070625004e003800b00120184001829d002a01f470c4011800e002c0048d1500c1003e7a4800a80130024001829d001e00441858013053e03a4031401386160ccc14e81af0e36015407486492b02154a008c00900060a740de800900221c6c173805518b50046004800f00060044126837d06f60a742569363032649745ae81a7275214dc034809280230994007c0b300130024008800f01160dec1fd80570809003e004800f02ee06ba007c00900220dec001829d001e4ea409f80570359004600480fd0116000c14e8275063e030405a82e305d2083409180c32751003e156825d04be021a004c00900170da40014009a2be000c0058035001e0024003848509023c9c01d839d123634f438e90e300ca0d2c035835706cd003e85983f709023de424280071e4e0a745c98d3d0dea1c7402281b115aa2b442c684b100fe003c00f400b80060a7419282e3055100261fb82651ca9000e00b800300a604bc0594003802e00440048017049a010404582d1001609941bd837d063a016c72a900f034e0ce400c857703a2109c23280e909a6000a005c009002e0934020808b0596006c1b680150026008a004c0170022005c01082cd01d20024132831d0016457c213829b042a15dc72a85d9034e5144028400b802e002418e837d06f6099401082cd0cea002c24682b68017005c1268009056a04ba004c01700420054004824d018e0b3400593cd0047001c0ef84131c3d002e00d8ae28013001c00b8021059a03a413a824f002a0c9c16d80091c42383c6ff8e0d020a0cb42d68233218609f2004c2cd049a19d419382750046011c05a80250056001c000817905e60cbc3f587a5085a09d49b4801b129e00240058123015e1344524402b83f20c9c13a825d00360e345c0402383be22cc107932507490086010801705ae0994156402181b2005a00acf27000f001c017801500460084054833e80470ee40034021802e001c01780e900bd001e0108007002a008c05482a4804700840038015011e01e403b901a80430084003801501520202010c0170042008c003848500bd008e003801500cd008600380150101002e1fd800a8037532413a4007800e0064144400b98960ac47a68020800f001c14e80230656093400584090119002e003829d004601bc024836904ca121419294ff22be002c332801a804700546c68073000a0222003c427002a001c1e78023010202a404b829d24f20e7401e402385e6016406280c7016e001c1e78427002a01c4042829d24f201d42bf800505ae455c5a6809104ca00040bc832706fe0b6c1068d0b15c6008c01581df022e0a02048c4bd04e9021602c8015002e021400293a916ca15cc07c809480b3001c1e78427002a024404080a900e2016414e92790079024604880110499024600b8015049a02140028409275202365b28573083e37645ec931b017902160388017000e0d040464075800e01c400583fa80e30e74003c0150016001c22e808080b300540058017012201e2003c007084e0a7400c8058800f01c400b8209018e091400a8083003201bc042808d000e09948af83250906028400984af1035001e00b8007236a254a038c01500ea0264040813d00e1026603a8097802a002c00b808100f202a4048ce2f011e01de10f8076811f002c11082231c6501d6126801101d2006403a80170106002c00a8275064a00b403794ff054e023c68e915f230d023e041801504460c4c7dd915f1931023600a8ecf044601ca044c2231d9d0216024806e80f7093c9f94079801638f41598e3280ef0a9c7ca4073802a002c71e82bf054e3802024c0151d2d00d61be82e3055a097c2b4401581d20052018c17906f1009e18a8317006100560398017004e02a401a8083079a096400a804b0092105c089838280eb09941944073853a00640a7406f80160672013c06f004e00d4132832680df0b8c013c03504ca017c0378115042201cc3c8823b049a009c9f74073802e000400583091c6638bc1608098806b0ef40398075001609d403b9177006a01e471a4035806a020a03cc00b02a619948c34077809602a40374073801601cc13a917700ea01e405480771c6901e6039807504ea01e405e925a80f301ec8bb8077801602f43328e552876085203ac05f0d0e020a039c04b0152017c03740718152017a037c00b002e0ae476a82bf1c5d017e01e829d00bd00f6005803c80db1a04351405f80324b8a005c05f001501a68c88bd080c700a420d80630681017e143805e80c748c4219405f8722017c03195630575018e054848e80bf00a402ecd430705016693c800a805b143c04b401d803a0f0c00e8155007209d402c801d00ba143c08e84030296017c1798fd1005a179c1ee8063015a04e420c92770679018e068836500ba05cc0e987650679017e02c850f0806007408e814b007201ac02e816d0f021da419e40598072007402c805d02aa0cf43b387cd0eca076ca7f8155005a081c08140598786007602c803900ba) (ReplayFast.packedGroup 3 0xb4118825b115a34f42828011055606a48b987310dea01ac3d9818f1516228432f806c802f00340098009001e00fc00280e908360104126825b00f622b469e851f0472013c282806b05e9004e0078009002e00fa007c00f1d7e0032007c00900020bcc2bf8b4d06fe00c4a70801a801b002400280e9091d00260048287001d0026009841b001200fc007800d061600743ac822f27d600ca00ec03f006a010c0d587591a8614dc1764011803a0042004c41b0011005e1278091002d0076127801c800f001c2054033853a00ca01cc41f0071011614e829e80830a74195403d91f2005a01dc24f0d0d00d612793628057)) (q (ReplayFast.packedGroup 2 0x2405480050095001e002800901520204074841b079e000400583cd01e20084011802500560d4c7088007002a43cc2d6801e801b008c01080190db2001c879852b0ea10016002828700190016004800501d20034009800f1d9a0112007c0130472003c006801722be00fc004800505e603a42bf841b049a) (q (ReplayFast.packedGroup 1 0x4004828707450006000800700150006005800901520014074841b169a00040788081007209dc0ab800d116200f4013400d879e0094708800c8017) (ReplayFast.packedGroup 0 0x1005200dc000802f0106000a000c001007e0024074803a8003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29791 : (runProg 6 (evenMask 217) (s29791,get4 s29791 0) p29791).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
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
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4085 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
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
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h40 h76 h82 h83 h84 h86 h88 h94 h104 h106 h108 h110 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u19 := (R u83 Z917 83)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u83 (R u65 Z853 65) 83) 113)
  have good : Claims4 f s29791 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u1 Z3 1)⟩,⟨(R Z810 u76 76),(R Z4911 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1885,Z5709,Z1885,Z1885⟩,⟨(R u63 Z2814 63),Z6735,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3826,(R (R (R (R Z7823 u40 40) u104 104) u108 108) u110 110),(R (R Z193 u76 76) u84 84)⟩,⟨Z1259,(R Z5028 u76 76),Z1259,Z1259⟩,⟨(R u106 Z2171 106),(R Z5812 u124 124),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u63 Z3024 63),(R (R (R Z6910 u40 40) u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z401 u104 104),Z4168,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1401,Z5161,Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6136,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3238 63),(R Z7194 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4764,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5542,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2652,(R (R Z6520 u94 94) u110 110),Z2652,Z2652⟩,⟨Z3436,Z7467,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3682,(R (R Z7718 u94 94) u108 108),(R u65 Z32 65)⟩,⟨(R u20 Z985 20),(R Z4961 u76 76),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z1920,(R Z5730 u124 124),Z1920,Z1920⟩,⟨(R Z2881 u24 24),(R Z6762 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z258,Z3860,Z258,Z258⟩,⟨Z1290,(R (R Z5056 u76 76) u124 124),Z1290,Z1290⟩,⟨Z2229,(R Z5862 u124 124),Z2229,Z2229⟩,⟨Z3092,(R (R Z6994 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z452 65),Z4521,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1442 u84 84) u124 124),Z5186,(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u49 Z2509 49),(R Z6196 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3261 127),(R Z7236 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z695,Z4816,Z695,Z695⟩,⟨(R u106 Z1753 106),Z5573,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2698 u84 84) u124 124),Z6572,(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3495,(R Z7585 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3729,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u65 Z66 65)⟩,⟨Z1063,(R Z4980 u76 76),Z1063,Z1063⟩,⟨Z1957,(R Z5752 u124 124),Z1957,Z1957⟩,⟨(R u49 Z2932 49),(R (R Z6835 u94 94) u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 Z290 86),Z3883,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1306,Z5114,Z1306,Z1306⟩,⟨Z2262,Z5980,Z2262,Z2262⟩,⟨(R u127 Z3153 127),(R Z7040 u82 82),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u106 Z504 106),Z4636,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R Z1496 u94 94),Z5470,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z6323 u40 40) u104 104),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3294 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z738 15),Z4851,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1808,Z5614,Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3560,(R Z7635 u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨Z146,Z3762,(R (R (R Z7777 u40 40) u104 104) u108 108),Z146⟩,⟨(R u83 Z1167 83),(R Z5009 u76 76),(R u83 Z1167 83),(R u83 Z1167 83)⟩,⟨(R Z2025 u104 104),Z5782,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2986 u42 42),(R (R (R Z6865 u40 40) u104 104) u110 110),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4079 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1366 u19 19),Z5143,(R Z1366 u19 19),(R Z1366 u19 19)⟩,⟨Z2351,Z6019,Z2351,Z2351⟩,⟨Z3199,(R (R Z7130 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨Z581,(R Z4741 u76 76),Z581,Z581⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5521,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2573 113),Z6456,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R (R Z7286 u82 82) u108 108),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),Z4890,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1834,Z5674,Z1834,Z1834⟩,⟨Z2787,Z6672,Z2787,Z2787⟩,⟨Z3602,(R Z7663 u110 110),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3649,(R Z7695 u94 94),(R u1 Z9 1)⟩,⟨(R u20 Z879 20),(R Z4916 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1896,(R Z5715 u124 124),Z1896,Z1896⟩,⟨(R u127 Z2837 127),(R Z6744 u110 110),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u1 Z213 1),Z3830,(R (R (R Z7827 u40 40) u104 104) u110 110),(R u1 Z213 1)⟩,⟨Z1265,(R Z5042 u76 76),Z1265,Z1265⟩,⟨(R (R (R u106 Z2184 106) u108 108) u110 110),(R Z5816 u124 124),(R (R (R u106 Z2184 106) u108 108) u110 110),(R (R (R u106 Z2184 106) u108 108) u110 110)⟩,⟨(R u127 Z3061 127),(R (R Z6964 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u1 Z421 1),Z4188,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u20 Z1405 20),Z5166,(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6148,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4799,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5548,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u20 Z2660 20),Z6534,(R u20 Z2660 20),(R u20 Z2660 20)⟩,⟨Z3452,(R (R Z7472 u40 40) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,(R (R Z7726 u94 94) u108 108),(R u1 Z37 1)⟩,⟨(R (R u20 (R Z992 u19 19) 20) u24 24),(R Z4965 u76 76),(R (R u20 (R Z992 u19 19) 20) u24 24),(R (R u20 (R Z992 u19 19) 20) u24 24)⟩,⟨Z1929,Z5740,Z1929,Z1929⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6811 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R Z270 u22 22),Z3864,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1294,Z5094,Z1294,Z1294⟩,⟨(R Z2238 u108 108),(R Z5868 u124 124),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3096,(R (R Z7009 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨Z471,Z4539,Z471,Z471⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5190 u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2515 49),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R (R (R Z7243 u82 82) u94 94) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z719 u110 110),Z4822,(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1765,Z5578,Z1765,Z1765⟩,⟨(R u49 Z2705 49),(R Z6584 u108 108),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3521,Z7594,Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3738,(R (R Z7753 u40 40) u104 104),Z88⟩,⟨(R u86 Z1112 86),(R (R Z4989 u76 76) u124 124),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5758,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u113 Z2946 113),(R (R Z6841 u40 40) u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z295,(R Z3973 u76 76),Z295,Z295⟩,⟨Z1311,(R Z5125 u124 124),Z1311,Z1311⟩,⟨Z2295,Z5991,Z2295,Z2295⟩,⟨(R u127 Z3164 127),(R Z7050 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4692,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1504,(R Z5479 u124 124),Z1504,Z1504⟩,⟨(R u49 Z2544 49),Z6348,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3317,(R (R Z7267 u82 82) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z744 79),Z4856,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1814,(R Z5650 u124 124),Z1814,Z1814⟩,⟨Z2756,(R (R (R Z6640 u40 40) u104 104) u110 110),Z2756,Z2756⟩,⟨Z3572,(R (R Z7639 u94 94) u110 110),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3767,(R (R Z7781 u40 40) u104 104),(R u20 Z153 20)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z5015 u76 76),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2083,(R Z5786 u124 124),Z2083,Z2083⟩,⟨(R Z2990 u42 42),Z6871,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z349,(R Z4087 u76 76),Z349,Z349⟩,⟨(R u83 Z1375 83),Z5147,(R u83 Z1375 83),(R u83 Z1375 83)⟩,⟨Z2358,Z6056,Z2358,Z2358⟩,⟨Z3208,(R (R Z7145 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z588,(R Z4746 u76 76),Z588,Z588⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5529,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2595 49),(R (R Z6468 u40 40) u104 104),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3395,(R Z7290 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z763 15),Z4894,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1847,Z5679,Z1847,Z1847⟩,⟨(R u86 Z2792 86),(R Z6688 u108 108),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3615,(R (R Z7670 u40 40) u104 104),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R (R Z7708 u94 94) u110 110),(R u65 Z19 65)⟩,⟨(R u83 Z962 83),(R Z4920 u76 76),(R u83 Z962 83),(R u83 Z962 83)⟩,⟨Z1901,Z5720,Z1901,Z1901⟩,⟨(R u127 Z2849 127),(R Z6752 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z227 65),Z3842,(R (R Z7831 u40 40) u104 104),(R u65 Z227 65)⟩,⟨Z1274,(R Z5046 u76 76),Z1274,Z1274⟩,⟨Z2189,Z5834,Z2189,Z2189⟩,⟨Z3074,(R Z6978 u110 110),Z3074,Z3074⟩⟩,⟨⟨(R u65 Z434 65),Z4388,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u20 Z1409 20),(R Z5170 u124 124),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2475 u40 40),Z6168,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u127 Z3252 127),(R Z7224 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z671,Z4805,Z671,Z671⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨(R u20 Z2667 20),(R (R Z6544 u40 40) u104 104),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3462,(R Z7567 u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3703,(R (R Z7734 u40 40) u104 104),(R u1 Z41 1)⟩,⟨Z1023,(R Z4970 u76 76),Z1023,Z1023⟩,⟨Z1933,Z5744,Z1933,Z1933⟩,⟨(R u88 Z2898 88),Z6819,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨Z275,Z3874,Z275,Z275⟩,⟨Z1298,Z5105,Z1298,Z1298⟩,⟨Z2248,(R Z5872 u124 124),Z2248,Z2248⟩,⟨(R u63 Z3127 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z483 u42 42),(R Z4545 u124 124),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1470,Z5427,Z1470,Z1470⟩,⟨(R u113 Z2526 113),(R (R Z6220 u82 82) u110 110),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3269 63),(R (R Z7247 u82 82) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z4827,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,⟨Z1788,Z5583,Z1788,Z1788⟩,⟨(R u113 Z2727 113),(R (R Z6603 u40 40) u104 104),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3536,(R (R Z7615 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3746,(R Z7761 u108 108),(R u65 Z116 65)⟩,⟨(R (R Z1150 u19 19) u24 24),(R (R Z5000 u76 76) u124 124),(R (R Z1150 u19 19) u24 24),(R (R Z1150 u19 19) u24 24)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5774,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u113 Z2955 113),Z6846,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4008,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1330,Z5134,Z1330,Z1330⟩,⟨Z2338,(R (R Z6002 u40 40) u104 104),Z2338,Z2338⟩,⟨Z3177,Z7106,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z555 79),(R Z4716 u124 124),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1512,(R Z5497 u124 124),Z1512,Z1512⟩,⟨(R u49 Z2548 49),Z6416,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z748 79),Z4865,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1820,Z5659,Z1820,Z1820⟩,⟨Z2774,(R (R Z6644 u40 40) u104 104),Z2774,Z2774⟩,⟨Z3578,Z7644,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3774,(R (R (R Z7799 u40 40) u104 104) u110 110),(R u20 Z161 20)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R (R Z5019 u76 76) u124 124),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2108 u42 42),(R Z5794 u124 124),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u106 Z3001 106),(R Z6878 u110 110),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4108 u76 76),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1390,Z5152,Z1390,Z1390⟩,⟨Z2368,(R (R Z6075 u40 40) u104 104),Z2368,Z2368⟩,⟨(R (R Z3226 u94 94) u110 110),(R (R Z7155 u40 40) u104 104),(R (R Z3226 u94 94) u110 110),(R (R Z3226 u94 94) u110 110)⟩⟩,⟨⟨Z618,(R Z4750 u76 76),Z618,Z618⟩,⟨(R Z1627 u24 24),Z5533,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2623 113),Z6488,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3413,(R (R Z7427 u40 40) u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z767 15),Z4900,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5698,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨Z2796,Z6713,Z2796,Z2796⟩,⟨Z3619,(R Z7679 u108 108),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,(R (R (R (R Z7714 u40 40) u94 94) u104 104) u110 110),(R u65 Z24 65)⟩,⟨(R (R u83 (R Z966 u81 81) 83) u84 84),(R Z4956 u76 76),(R (R u83 (R Z966 u81 81) 83) u84 84),(R (R u83 (R Z966 u81 81) 83) u84 84)⟩,⟨Z1912,Z5724,Z1912,Z1912⟩,⟨Z2859,(R (R (R Z6757 u40 40) u82 82) u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R Z7846 u108 108),(R u65 Z239 65)⟩,⟨(R Z1286 u81 81),(R Z5051 u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2204,(R Z5858 u124 124),Z2204,Z2204⟩,⟨Z3085,(R Z6984 u94 94),Z3085,Z3085⟩⟩,⟨⟨(R u65 Z446 65),(R Z4464 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1413,(R Z5181 u124 124),Z1413,Z1413⟩,⟨(R Z2479 u40 40),(R Z6188 u82 82),(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u127 Z3257 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z690,Z4810,Z690,Z690⟩,⟨(R Z1736 u42 42),Z5558,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2694 u124 124),(R Z6556 u110 110),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3467,(R Z7578 u94 94),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3719,(R Z7743 u108 108),(R u1 Z45 1)⟩,⟨Z1049,(R Z4975 u76 76),Z1049,Z1049⟩,⟨Z1943,(R Z5748 u124 124),Z1943,Z1943⟩,⟨Z2912,Z6826,Z2912,Z2912⟩⟩,⟨⟨Z284,Z3879,Z284,Z284⟩,⟨Z1302,Z5110,Z1302,Z1302⟩,⟨Z2252,Z5960,Z2252,Z2252⟩,⟨(R u63 Z3139 63),(R Z7028 u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u106 Z492 106),Z4568,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1492,Z5455,Z1492,Z1492⟩,⟨(R u113 Z2531 113),Z6300,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3273 63),(R (R Z7252 u82 82) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4840,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1797,Z5595,Z1797,Z1797⟩,⟨(R u113 Z2738 113),Z6618,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3543,(R (R Z7623 u108 108) u110 110),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z128 65) 83),Z3758,Z7768,(R u83 (R u65 Z128 65) 83)⟩,⟨(R u88 (R u83 Z1156 83) 88),(R Z5004 u76 76),(R u88 (R u83 Z1156 83) 88),(R u88 (R u83 Z1156 83) 88)⟩,⟨Z2003,Z5778,Z2003,Z2003⟩,⟨Z2965,(R (R Z6856 u40 40) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R Z4068 u76 76),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5138,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2344 u110 110),(R Z6011 u108 108),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3195,(R (R (R Z7121 u40 40) u94 94) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z567,(R Z4737 u76 76),Z567,Z567⟩,⟨(R Z1522 u22 22),(R Z5506 u124 124),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u113 Z2568 113),(R Z6432 u108 108),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3345,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z753 79),Z4872,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1827,Z5663,Z1827,Z1827⟩,⟨(R Z2778 u22 22),(R Z6656 u108 108),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3593,Z7651,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3814,Z7817,(R Z189 u76 76)⟩,⟨Z1236,(R Z5024 u76 76),Z1236,Z1236⟩,⟨(R u106 Z2115 106),(R Z5805 u124 124),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z3013 u124 124),(R Z6905 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4148,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1397,Z5156,Z1397,Z1397⟩,⟨(R Z2373 u42 42),(R Z6104 u82 82),(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3232 63),(R (R Z7163 u108 108) u110 110),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4757,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1631 u24 24),Z5538,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2634 113),(R Z6504 u94 94),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3420,(R Z7448 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z788 79),(R Z4907 u76 76),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5705 u124 124),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2800,(R Z6726 u108 108),Z2800,Z2800⟩,⟨Z3635,(R Z7684 u110 110),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R Z7691 u94 94),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z4912 u76 76),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1892,Z5711,Z1892,Z1892⟩,⟨(R u63 Z2815 63),(R Z6737 u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z194,Z3827,(R (R (R Z7824 u40 40) u104 104) u108 108),Z194⟩,⟨Z1260,(R Z5030 u76 76),Z1260,Z1260⟩,⟨(R u106 Z2172 106),Z5813,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u63 Z3025 63),(R (R Z6912 u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z406,Z4172,Z406,Z406⟩,⟨(R u20 Z1402 20),Z5162,(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6140,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R (R (R Z7195 u40 40) u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4765,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5543,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u20 Z2654 20),(R Z6522 u94 94),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3437,(R (R (R Z7469 u40 40) u104 104) u108 108),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3683,(R (R (R Z7723 u94 94) u108 108) u110 110),(R (R u65 Z34 65) u81 81)⟩,⟨(R u20 Z986 20),(R Z4962 u76 76),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z1922,Z5731,Z1922,Z1922⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6763 u82 82),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z260,Z3861,Z260,Z260⟩,⟨Z1291,Z5088,Z1291,Z1291⟩,⟨Z2230,(R Z5864 u124 124),Z2230,Z2230⟩,⟨Z3093,Z6998,Z3093,Z3093⟩⟩,⟨⟨Z455,Z4523,Z455,Z455⟩,⟨(R (R Z1443 u76 76) u124 124),Z5187,(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u49 Z2510 49),(R Z6200 u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3262 127),(R Z7237 u82 82),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z702,Z4817,Z702,Z702⟩,⟨(R u106 Z1755 106),Z5574,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2699 u84 84) u124 124),(R (R Z6575 u40 40) u104 104),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3496,(R Z7587 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R (R (R Z7750 u40 40) u104 104) u110 110),(R u65 Z68 65)⟩,⟨(R Z1075 u81 81),(R Z4982 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z1960,Z5753,Z1960,Z1960⟩,⟨Z2935,(R Z6836 u94 94),Z2935,Z2935⟩⟩,⟨⟨Z291,Z3884,Z291,Z291⟩,⟨Z1307,Z5116,Z1307,Z1307⟩,⟨(R Z2263 u42 42),(R Z5986 u94 94),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3154 127),(R (R Z7042 u82 82) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4644 u124 124),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R Z1497 u94 94),(R Z5471 u124 124),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z6328,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨(R u127 Z3298 127),(R (R Z7260 u82 82) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4853,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1809,(R Z5623 u124 124),Z1809,Z1809⟩,⟨Z2750,(R (R (R Z6635 u40 40) u104 104) u108 108),Z2750,Z2750⟩,⟨Z3561,(R (R (R Z7636 u40 40) u94 94) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3763,(R (R (R Z7778 u40 40) u104 104) u110 110),(R u20 Z147 20)⟩,⟨(R u83 Z1168 83),(R (R Z5010 u76 76) u124 124),(R u83 Z1168 83),(R u83 Z1168 83)⟩,⟨(R Z2027 u104 104),Z5783,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2987,(R (R Z6866 u40 40) u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z343 79),(R Z4080 u76 76),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u83 Z1369 83),Z5144,(R u83 Z1369 83),(R u83 Z1369 83)⟩,⟨Z2352,Z6028,Z2352,Z2352⟩,⟨Z3200,(R Z7132 u108 108),Z3200,Z3200⟩⟩,⟨⟨Z585,(R Z4742 u76 76),Z585,Z585⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5522,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z6460,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3380,(R (R Z7287 u82 82) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z760 15),Z4891,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1838,Z5676,Z1838,Z1838⟩,⟨(R u86 Z2788 86),(R (R Z6676 u108 108) u110 110),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3603,(R (R Z7667 u40 40) u104 104),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3654,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u1 Z12 1)⟩,⟨(R Z889 u22 22),(R Z4917 u76 76),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1897,Z5716,Z1897,Z1897⟩,⟨(R u127 Z2840 127),Z6745,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u65 Z221 65),Z3831,(R (R (R Z7828 u40 40) u104 104) u110 110),(R u65 Z221 65)⟩,⟨Z1267,(R Z5043 u76 76),Z1267,Z1267⟩,⟨(R (R (R u106 Z2185 106) u108 108) u110 110),Z5824,(R (R (R u106 Z2185 106) u108 108) u110 110),(R (R (R u106 Z2185 106) u108 108) u110 110)⟩,⟨(R u127 Z3062 127),(R Z6971 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4361 u124 124),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1406,Z5167,Z1406,Z1406⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6152 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4800,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5550,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2664,Z6536,Z2664,Z2664⟩,⟨Z3456,(R (R Z7473 u40 40) u104 104),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3697,(R (R Z7728 u94 94) u110 110),(R u1 Z38 1)⟩,⟨(R (R u20 (R Z993 u19 19) 20) u24 24),(R Z4966 u76 76),(R (R u20 (R Z993 u19 19) 20) u24 24),(R (R u20 (R Z993 u19 19) 20) u24 24)⟩,⟨Z1930,(R Z5741 u124 124),Z1930,Z1930⟩,⟨Z2886,(R Z6813 u108 108),Z2886,Z2886⟩⟩,⟨⟨(R Z271 u22 22),Z3866,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1295,(R Z5100 u124 124),Z1295,Z1295⟩,⟨(R Z2240 u108 108),(R Z5869 u124 124),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3097,Z7015,Z3097,Z3097⟩⟩,⟨⟨Z480,Z4540,Z480,Z480⟩,⟨Z1447,Z5191,Z1447,Z1447⟩,⟨(R u49 Z2518 49),(R (R (R Z6208 u40 40) u82 82) u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3266 63),(R (R (R Z7244 u82 82) u94 94) u110 110),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z4823,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,⟨Z1770,(R Z5579 u124 124),Z1770,Z1770⟩,⟨(R u49 Z2706 49),(R Z6588 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3522,(R Z7607 u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3739,(R Z7754 u108 108),(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z4991 u76 76),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R Z1973 u104 104),(R Z5759 u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6843 u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,(R Z3975 u76 76),Z300,Z300⟩,⟨Z1317,Z5127,Z1317,Z1317⟩,⟨Z2300,Z5992,Z2300,Z2300⟩,⟨(R u127 Z3165 127),(R Z7052 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4696,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1506,Z5484,Z1506,Z1506⟩,⟨(R u49 Z2545 49),Z6404,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3318,(R (R Z7268 u82 82) u110 110),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z745 79),(R Z4857 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1815,Z5653,Z1815,Z1815⟩,⟨Z2764,(R (R Z6641 u40 40) u104 104),Z2764,Z2764⟩,⟨Z3574,(R Z7640 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3769,(R Z7788 u108 108),(R u20 Z158 20)⟩,⟨(R u88 Z1216 88),(R Z5016 u76 76),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2104 u42 42),Z5787,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R Z2991 u42 42),(R (R Z6874 u108 108) u110 110),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨Z353,(R Z4092 u76 76),Z353,Z353⟩,⟨(R u83 Z1376 83),Z5148,(R u83 Z1376 83),(R u83 Z1376 83)⟩,⟨Z2362,(R Z6060 u94 94),Z2362,Z2362⟩,⟨Z3214,(R Z7147 u108 108),Z3214,Z3214⟩⟩,⟨⟨Z589,(R Z4747 u76 76),Z589,Z589⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5530 u124 124),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6472,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3397,(R Z7291 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z764 15),Z4897,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1848,Z5686,Z1848,Z1848⟩,⟨Z2793,(R Z6696 u110 110),Z2793,Z2793⟩,⟨Z3616,(R (R Z7671 u40 40) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R Z7710 u94 94),(R u65 Z20 65)⟩,⟨(R u83 Z963 83),(R Z4952 u76 76),(R u83 Z963 83),(R u83 Z963 83)⟩,⟨Z1905,Z5721,Z1905,Z1905⟩,⟨(R u127 Z2850 127),(R (R Z6753 u82 82) u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R (R Z7832 u40 40) u104 104),(R u65 Z232 65)⟩,⟨(R Z1282 u81 81),(R Z5047 u76 76),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨Z2191,Z5853,Z2191,Z2191⟩,⟨Z3075,Z6979,Z3075,Z3075⟩⟩,⟨⟨(R u65 Z437 65),(R Z4416 u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1410,Z5171,Z1410,Z1410⟩,⟨(R Z2476 u40 40),(R Z6182 u82 82),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u127 Z3253 127),(R Z7226 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z683,Z4807,Z683,Z683⟩,⟨(R Z1733 u42 42),Z5555,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨Z2668,Z6548,Z2668,Z2668⟩,⟨Z3463,(R (R Z7571 u40 40) u104 104),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R Z7736 u108 108),(R u1 Z42 1)⟩,⟨(R Z1045 u22 22),(R Z4971 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z1934,(R Z5745 u124 124),Z1934,Z1934⟩,⟨(R u88 Z2900 88),(R (R Z6822 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z277,Z3875,Z277,Z277⟩,⟨Z1299,Z5106,Z1299,Z1299⟩,⟨Z2249,(R Z5910 u94 94),Z2249,Z2249⟩,⟨(R u63 Z3128 63),(R (R Z7020 u40 40) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z484 u42 42),(R Z4547 u124 124),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨Z1471,(R Z5429 u124 124),Z1471,Z1471⟩,⟨(R u113 Z2527 113),(R Z6222 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3270 63),(R Z7248 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z726 15),Z4835,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1789,(R Z5584 u124 124),Z1789,Z1789⟩,⟨(R u113 Z2731 113),(R (R Z6604 u40 40) u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3539,(R (R Z7616 u40 40) u104 104),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z117 65) 83),Z3747,(R Z7763 u110 110),(R u83 (R u65 Z117 65) 83)⟩,⟨(R (R Z1151 u19 19) u24 24),(R Z5001 u76 76),(R (R Z1151 u19 19) u24 24),(R (R Z1151 u19 19) u24 24)⟩,⟨Z1977,Z5775,Z1977,Z1977⟩,⟨(R u113 Z2956 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4061 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R (R Z1335 u82 82) u94 94),Z5135,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2341,(R (R Z6003 u40 40) u104 104),Z2341,Z2341⟩,⟨Z3182,(R Z7107 u94 94),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z556 79),Z4720,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1513,(R Z5501 u124 124),Z1513,Z1513⟩,⟨(R u49 Z2549 49),Z6420,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R (R (R (R Z7274 u40 40) u82 82) u104 104) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z749 79),(R Z4866 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1821,Z5660,Z1821,Z1821⟩,⟨(R Z2775 u22 22),(R (R Z6647 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3579,(R (R Z7645 u40 40) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z174,Z3794,(R (R Z7800 u40 40) u104 104),Z174⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z5020 u76 76),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R u106 Z2110 106),Z5802,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u106 Z3008 106),Z6881,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4116 u76 76) u124 124),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1394,Z5153,Z1394,Z1394⟩,⟨(R Z2369 u42 42),(R (R Z6076 u40 40) u104 104),(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R (R Z3227 u94 94) u110 110),(R (R Z7156 u40 40) u104 104),(R (R Z3227 u94 94) u110 110),(R (R Z3227 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z621 15),Z4753,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),Z5534,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 (R u83 Z2624 83) 113),Z6492,(R u113 (R u83 Z2624 83) 113),(R u113 (R u83 Z2624 83) 113)⟩,⟨Z3415,Z7431,Z3415,Z3415⟩⟩,⟨⟨(R u15 Z768 15),(R Z4901 u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5701,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u86 Z2797 86),Z6719,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3620,(R Z7681 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R (R (R Z7715 u40 40) u94 94) u104 104),(R u65 Z25 65)⟩,⟨(R (R u83 (R Z967 u81 81) 83) u84 84),(R Z4957 u76 76),(R (R u83 (R Z967 u81 81) 83) u84 84),(R (R u83 (R Z967 u81 81) 83) u84 84)⟩,⟨Z1917,Z5727,Z1917,Z1917⟩,⟨Z2860,(R (R Z6759 u82 82) u108 108),Z2860,Z2860⟩⟩,⟨⟨Z244,Z3854,(R Z7849 u110 110),Z244⟩,⟨(R Z1287 u81 81),(R (R Z5052 u76 76) u124 124),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2210,Z5859,Z2210,Z2210⟩,⟨Z3086,(R (R (R Z6985 u40 40) u94 94) u104 104),Z3086,Z3086⟩⟩,⟨⟨(R u65 Z447 65),Z4500,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u20 Z1414 20),Z5182,(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R Z6190 u82 82) u94 94),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3258 127),(R (R Z7233 u82 82) u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z691,(R Z4811 u124 124),Z691,Z691⟩,⟨(R Z1737 u42 42),Z5560,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6558,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3488,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7745,(R u65 Z62 65)⟩,⟨(R u86 Z1051 86),(R Z4976 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1944,Z5749,Z1944,Z1944⟩,⟨(R u49 Z2920 49),(R Z6829 u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u86 Z287 86),Z3880,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1303,Z5111,Z1303,Z1303⟩,⟨Z2259,(R Z5963 u82 82),Z2259,Z2259⟩,⟨(R u63 Z3140 63),(R Z7029 u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u106 Z495 106),Z4577,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1493,(R Z5462 u124 124),Z1493,Z1493⟩,⟨(R u113 Z2532 113),Z6312,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3274 63),(R (R Z7253 u82 82) u110 110),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4848,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1798,Z5599,Z1798,Z1798⟩,⟨(R u113 Z2739 113),Z6624,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R Z7624 u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3759,(R (R Z7769 u40 40) u104 104),(R u65 Z129 65)⟩,⟨(R u88 Z1159 88),(R Z5006 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2015,Z5779,Z2015,Z2015⟩,⟨Z2966,Z6860,Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),(R Z4072 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1341,Z5139,Z1341,Z1341⟩,⟨(R Z2345 u110 110),(R Z6012 u108 108),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3196,(R (R Z7123 u94 94) u108 108),Z3196,Z3196⟩⟩,⟨⟨Z569,(R Z4738 u76 76),Z569,Z569⟩,⟨(R Z1525 u22 22),(R Z5508 u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u113 Z2569 113),(R Z6436 u110 110),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R (R Z7278 u82 82) u108 108),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),(R Z4874 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1828,Z5669,Z1828,Z1828⟩,⟨(R Z2779 u22 22),(R Z6660 u110 110),(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3596,(R (R Z7653 u40 40) u104 104),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3816,(R (R (R Z7818 u40 40) u104 104) u108 108),(R Z190 u84 84)⟩,⟨Z1241,(R Z5025 u76 76),Z1241,Z1241⟩,⟨(R u106 Z2116 106),Z5807,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3018,(R (R Z6906 u82 82) u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u88 Z385 88),Z4153,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1398,Z5157,Z1398,Z1398⟩,⟨(R Z2374 u42 42),Z6120,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u63 Z3233 63),(R Z7164 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4758,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1649 88),Z5539,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 (R u83 Z2635 83) 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 (R u83 Z2635 83) 113),(R u113 (R u83 Z2635 83) 113)⟩,⟨Z3432,(R Z7449 u110 110),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z792 79),(R Z4908 u76 76),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R Z1870 u104 104) u108 108),Z5706,(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨Z2806,(R Z6727 u110 110),Z2806,Z2806⟩,⟨Z3637,Z7686,Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,(R (R Z7692 u94 94) u108 108),(R u1 Z5 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4913 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1893,Z5713,Z1893,Z1893⟩,⟨(R u63 Z2826 63),Z6738,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3828,(R (R (R Z7825 u40 40) u104 104) u108 108),(R u1 Z200 1)⟩,⟨Z1262,(R Z5032 u76 76),Z1262,Z1262⟩,⟨(R u106 Z2182 106),(R Z5814 u124 124),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u127 Z3056 127),(R Z6914 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4175,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u20 Z1403 20),(R Z5163 u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6143 u40 40) u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3245 63),(R (R Z7197 u82 82) u108 108),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4766 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5546,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u20 Z2656 20),(R Z6528 u94 94),(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3439,(R (R (R Z7470 u40 40) u104 104) u110 110),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z35,Z3684,(R (R Z7724 u94 94) u108 108),Z35⟩,⟨(R u20 Z990 20),(R Z4963 u76 76),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1923,Z5738,Z1923,Z1923⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6786 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z262,Z3862,Z262,Z262⟩,⟨Z1292,Z5092,Z1292,Z1292⟩,⟨(R Z2236 u108 108),Z5865,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3094,Z7000,Z3094,Z3094⟩⟩,⟨⟨Z459,Z4524,Z459,Z459⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5188 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2511 49),(R Z6204 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R (R Z7238 u82 82) u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z708,Z4820,Z708,Z708⟩,⟨(R u106 Z1756 106),(R Z5575 u124 124),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2700,(R (R Z6576 u40 40) u104 104),Z2700,Z2700⟩,⟨Z3510,(R (R Z7590 u40 40) u104 104),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R (R Z7751 u40 40) u104 104),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4987 u76 76),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z1969,Z5756,Z1969,Z1969⟩,⟨(R u113 Z2940 113),(R Z6837 u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z292 86),Z3885,(R u86 Z292 86),(R u86 Z292 86)⟩,⟨Z1308,Z5118,Z1308,Z1308⟩,⟨(R Z2264 u42 42),(R Z5988 u94 94),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u127 Z3162 127),(R Z7043 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4680,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1501,Z5477,Z1501,Z1501⟩,⟨(R u49 Z2542 49),(R Z6336 u110 110),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3300 127),(R Z7262 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4854,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1812,(R Z5630 u124 124),Z1812,Z1812⟩,⟨Z2753,(R (R (R Z6636 u40 40) u104 104) u108 108),Z2753,Z2753⟩,⟨Z3563,(R Z7637 u94 94),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3764,(R (R Z7779 u40 40) u104 104),(R u20 Z149 20)⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z5011 u76 76),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5784 u124 124),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z2988 u42 42),(R (R Z6867 u40 40) u104 104),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4084 u76 76),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1370,Z5145,Z1370,Z1370⟩,⟨Z2356,Z6032,Z2356,Z2356⟩,⟨Z3201,Z7134,Z3201,Z3201⟩⟩,⟨⟨Z586,(R Z4743 u76 76),Z586,Z586⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5523,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u82 82),Z6464,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3392,(R (R Z7288 u82 82) u110 110),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),(R Z4892 u124 124),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1843 u40 40),Z5677,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R u86 Z2789 86),(R Z6679 u108 108),(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3613,(R (R (R Z7668 u40 40) u104 104) u108 108),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3656,(R (R (R Z7705 u40 40) u94 94) u104 104),(R u1 Z14 1)⟩,⟨(R u83 Z960 83),(R Z4918 u76 76),(R u83 Z960 83),(R u83 Z960 83)⟩,⟨Z1899,Z5717,Z1899,Z1899⟩,⟨(R u127 Z2846 127),(R Z6749 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z225 65),Z3832,(R (R (R Z7829 u40 40) u104 104) u110 110),(R u65 Z225 65)⟩,⟨Z1268,(R Z5044 u76 76),Z1268,Z1268⟩,⟨(R (R u106 Z2186 106) u108 108),(R Z5826 u124 124),(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u127 Z3063 127),(R (R Z6975 u40 40) u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4363 u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1407,Z5168,Z1407,Z1407⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6156 u110 110),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R (R Z7222 u82 82) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4803,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5551,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u20 Z2665 20),Z6540,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3458,(R (R Z7479 u108 108) u110 110),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,(R (R Z7729 u94 94) u110 110),(R u1 Z39 1)⟩,⟨(R (R u20 (R Z995 u19 19) 20) u24 24),(R Z4968 u76 76),(R (R u20 (R Z995 u19 19) 20) u24 24),(R (R u20 (R Z995 u19 19) 20) u24 24)⟩,⟨Z1931,Z5742,Z1931,Z1931⟩,⟨(R u88 Z2889 88),Z6817,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R Z272 u22 22),Z3868,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1296,Z5103,Z1296,Z1296⟩,⟨Z2241,Z5870,Z2241,Z2241⟩,⟨Z3124,(R (R (R Z7017 u40 40) u104 104) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R Z481 u42 42),Z4543,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1452,(R Z5192 u124 124),Z1452,Z1452⟩,⟨(R u49 Z2524 49),(R Z6212 u82 82),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3267 63),(R (R Z7245 u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R Z4824 u124 124),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,⟨Z1786,Z5581,Z1786,Z1786⟩,⟨(R u49 Z2707 49),Z6590,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3524,(R (R (R Z7613 u40 40) u104 104) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z113 u19 19),Z3742,(R (R Z7759 u108 108) u110 110),(R Z113 u19 19)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z4993 u76 76),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5760,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u113 Z2952 113),(R Z6844 u110 110),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4005,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1318,Z5128,Z1318,Z1318⟩,⟨Z2318,Z5994,Z2318,Z2318⟩,⟨(R u127 Z3166 127),(R (R Z7100 u40 40) u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4704 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1507,(R Z5486 u124 124),Z1507,Z1507⟩,⟨(R u49 Z2546 49),(R Z6408 u94 94),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3320,(R Z7270 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z746 79),Z4858,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1817,Z5654,Z1817,Z1817⟩,⟨Z2765,(R (R Z6642 u40 40) u104 104),Z2765,Z2765⟩,⟨Z3575,(R Z7641 u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z159,Z3771,(R Z7789 u108 108),Z159⟩,⟨(R u88 Z1217 88),(R Z5017 u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2105 u42 42),(R Z5788 u124 124),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u106 Z2997 106),(R Z6875 u108 108),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z354,(R Z4100 u76 76),Z354,Z354⟩,⟨(R u83 Z1381 83),Z5149,(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2363,Z6064,Z2363,Z2363⟩,⟨(R Z3224 u110 110),(R (R (R Z7153 u40 40) u104 104) u108 108),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨Z590,(R Z4748 u76 76),Z590,Z590⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5531,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),(R Z6476 u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3399,(R Z7292 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z765 15),Z4898,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1854,Z5694,Z1854,Z1854⟩,⟨(R u86 Z2794 86),(R Z6700 u110 110),(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3617,(R (R Z7672 u40 40) u104 104),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u65 Z21 65)⟩,⟨(R (R u83 (R Z964 u81 81) 83) u84 84),(R Z4953 u76 76),(R (R u83 (R Z964 u81 81) 83) u84 84),(R (R u83 (R Z964 u81 81) 83) u84 84)⟩,⟨Z1906,Z5722,Z1906,Z1906⟩,⟨(R u127 Z2852 127),(R Z6754 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R (R Z7833 u108 108) u110 110),(R u65 Z237 65)⟩,⟨(R Z1283 u81 81),(R (R Z5049 u76 76) u124 124),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2197,(R Z5855 u124 124),Z2197,Z2197⟩,⟨Z3083,Z6981,Z3083,Z3083⟩⟩,⟨⟨(R u65 Z440 65),Z4420,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u20 Z1411 20),Z5178,(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨Z2477,(R Z6184 u82 82),Z2477,Z2477⟩,⟨(R u127 Z3254 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z688,Z4808,Z688,Z688⟩,⟨(R Z1734 u42 42),Z5556,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2679,(R Z6551 u108 108),Z2679,Z2679⟩,⟨Z3464,Z7575,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3706,Z7739,(R u1 Z43 1)⟩,⟨(R Z1046 u22 22),(R Z4973 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1941,Z5746,Z1941,Z1941⟩,⟨(R u88 Z2903 88),(R Z6824 u108 108),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u86 Z281 86),Z3877,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1300,Z5107,Z1300,Z1300⟩,⟨Z2250,Z5956,Z2250,Z2250⟩,⟨(R u63 Z3136 63),(R (R Z7021 u40 40) u104 104),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R Z485 u42 42),(R Z4548 u124 124),(R Z485 u42 42),(R Z485 u42 42)⟩,⟨Z1490,Z5430,Z1490,Z1490⟩,⟨(R u113 Z2528 113),(R Z6227 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3271 63),(R Z7249 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4836 u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1791,Z5585,Z1791,Z1791⟩,⟨(R u113 Z2732 113),(R Z6612 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3540,(R (R Z7617 u40 40) u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3749,(R Z7764 u110 110),(R u65 Z118 65)⟩,⟨(R Z1153 u24 24),(R Z5002 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2001 u40 40),Z5776,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2958 113),(R Z6851 u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4063 u76 76),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5136 u124 124),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2342 u110 110),Z6007,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3185,(R (R Z7111 u40 40) u104 104),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z557 79),(R Z4733 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,Z5503,Z1516,Z1516⟩,⟨(R u49 Z2550 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z750 79),Z4867,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1822,(R Z5661 u124 124),Z1822,Z1822⟩,⟨(R Z2776 u22 22),(R (R Z6648 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3589,(R Z7648 u110 110),Z3589,Z3589⟩⟩⟩,⟨⟨⟨Z180,Z3810,(R (R Z7801 u40 40) u104 104),Z180⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5021 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u106 Z2112 106),Z5803,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u106 Z3010 106),Z6882,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4136,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1395,Z5154,Z1395,Z1395⟩,⟨(R Z2370 u42 42),(R Z6084 u108 108),(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R (R Z3228 u94 94) u110 110),(R (R Z7157 u40 40) u104 104),(R (R Z3228 u94 94) u110 110),(R (R Z3228 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z622 15),Z4754,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,Z5536,Z1629,Z1629⟩,⟨(R u113 Z2632 113),(R Z6496 u94 94),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3417,(R Z7434 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z786 79),Z4902,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1867 u104 104),(R Z5703 u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u86 Z2798 86),(R Z6720 u94 94),(R u86 Z2798 86),(R u86 Z2798 86)⟩,⟨Z3632,(R Z7682 u110 110),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3677,(R (R (R Z7716 u40 40) u94 94) u104 104),(R u65 Z27 65)⟩,⟨(R u83 (R Z969 u81 81) 83),(R Z4958 u76 76),(R u83 (R Z969 u81 81) 83),(R u83 (R Z969 u81 81) 83)⟩,⟨Z1918,Z5728,Z1918,Z1918⟩,⟨Z2870,(R (R Z6760 u82 82) u110 110),Z2870,Z2870⟩⟩,⟨⟨Z247,Z3858,(R Z7851 u110 110),Z247⟩,⟨Z1288,(R Z5053 u76 76),Z1288,Z1288⟩,⟨Z2212,(R Z5860 u124 124),Z2212,Z2212⟩,⟨Z3087,(R (R Z6987 u94 94) u108 108),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z449 65),(R Z4508 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,Z5183,Z1421,Z1421⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R Z6192 u82 82) u94 94),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨(R u127 Z3259 127),(R (R Z7234 u82 82) u110 110),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z693,Z4812,Z693,Z693⟩,⟨(R u106 Z1749 106),(R Z5564 u124 124),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R Z2696 u84 84),Z6564,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3491,(R (R Z7583 u94 94) u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3725,Z7747,(R u65 Z63 65)⟩,⟨(R u86 Z1057 86),(R (R Z4977 u76 76) u124 124),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z1950 u40 40),(R Z5750 u124 124),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2921 49),(R (R (R Z6832 u40 40) u94 94) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z288,Z3881,Z288,Z288⟩,⟨Z1304,Z5112,Z1304,Z1304⟩,⟨Z2260,(R Z5964 u82 82),Z2260,Z2260⟩,⟨(R u127 Z3151 127),(R Z7031 u110 110),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z502,(R Z4584 u124 124),Z502,Z502⟩,⟨(R Z1494 u94 94),Z5464,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 Z2534 113),Z6316,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),(R Z7254 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4849,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1799,Z5600,Z1799,Z1799⟩,⟨(R u113 Z2743 113),Z6628,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3557,(R Z7629 u110 110),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z130 65) 83),Z3760,Z7773,(R u83 (R u65 Z130 65) 83)⟩,⟨(R u88 (R u83 Z1161 83) 88),(R Z5007 u76 76),(R u88 (R u83 Z1161 83) 88),(R u88 (R u83 Z1161 83) 88)⟩,⟨Z2022,Z5780,Z2022,Z2022⟩,⟨Z2976,(R (R Z6863 u40 40) u104 104),Z2976,Z2976⟩⟩,⟨⟨(R u79 Z335 79),(R Z4076 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1363 u19 19),Z5140,(R Z1363 u19 19),(R Z1363 u19 19)⟩,⟨Z2347,(R Z6016 u110 110),Z2347,Z2347⟩,⟨Z3197,(R Z7125 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z579,(R Z4739 u76 76),Z579,Z579⟩,⟨(R Z1526 u22 22),Z5510,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u113 Z2570 113),Z6438,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3375,(R (R (R Z7283 u82 82) u108 108) u110 110),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z757 79),Z4875,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1832,Z5671,Z1832,Z1832⟩,⟨Z2781,Z6663,Z2781,Z2781⟩,⟨Z3598,Z7657,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3817,(R (R (R Z7819 u40 40) u104 104) u110 110),(R (R Z191 u76 76) u84 84)⟩,⟨Z1256,(R Z5026 u76 76),Z1256,Z1256⟩,⟨Z2135,(R Z5809 u124 124),Z2135,Z2135⟩,⟨(R u63 Z3019 63),(R Z6907 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u88 Z391 88),Z4155,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R u20 Z1399 20),Z5159,(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2401,(R Z6128 u94 94),Z2401,Z2401⟩,⟨(R u63 Z3234 63),(R Z7168 u110 110),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4759,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u88 Z1650 88),(R Z5540 u124 124),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 (R u83 Z2636 83) 113),(R Z6512 u94 94),(R u113 (R u83 Z2636 83) 113),(R u113 (R u83 Z2636 83) 113)⟩,⟨Z3433,Z7450,Z3433,Z3433⟩⟩,⟨⟨(R u79 Z793 79),(R Z4909 u76 76),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1871,(R Z5707 u124 124),Z1871,Z1871⟩,⟨(R u63 Z2808 63),Z6728,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3639,Z7687,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3647,(R (R Z7693 u94 94) u110 110),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4915 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1894,Z5714,Z1894,Z1894⟩,⟨(R u127 Z2834 127),(R (R Z6741 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u1 Z201 1),Z3829,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u1 Z201 1)⟩,⟨Z1264,(R (R Z5034 u76 76) u124 124),Z1264,Z1264⟩,⟨(R (R (R u106 Z2183 106) u108 108) u110 110),Z5815,(R (R (R u106 Z2183 106) u108 108) u110 110),(R (R (R u106 Z2183 106) u108 108) u110 110)⟩,⟨(R u127 Z3057 127),(R Z6915 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4176,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1404,Z5164,Z1404,Z1404⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6144 u40 40) u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),(R Z7215 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4767,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5547,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2658,(R Z6532 u94 94),Z2658,Z2658⟩,⟨Z3451,(R (R Z7471 u40 40) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R (R Z7725 u94 94) u108 108),(R u1 Z36 1)⟩,⟨(R (R u20 (R Z991 u19 19) 20) u24 24),(R (R Z4964 u76 76) u124 124),(R (R u20 (R Z991 u19 19) 20) u24 24),(R (R u20 (R Z991 u19 19) 20) u24 24)⟩,⟨Z1924,Z5739,Z1924,Z1924⟩,⟨(R (R Z2884 u24 24) u40 40),Z6790,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z268 u22 22),Z3863,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1293,Z5093,Z1293,Z1293⟩,⟨(R Z2237 u108 108),(R Z5866 u124 124),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3095,(R (R Z7002 u40 40) u104 104),Z3095,Z3095⟩⟩,⟨⟨Z460,Z4536,Z460,Z460⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z5189,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u49 Z2514 49),(R (R (R Z6206 u40 40) u82 82) u104 104),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R Z718 u94 94),Z4821,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1761,Z5577,Z1761,Z1761⟩,⟨(R u49 Z2701 49),Z6580,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3517,(R Z7592 u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3737,(R (R Z7752 u40 40) u104 104),(R Z87 u82 82)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4988 u76 76),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R (R Z1971 u104 104) u110 110),Z5757,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u113 Z2943 113),Z6839,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z293 86),Z3886,(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1310,Z5124,Z1310,Z1310⟩,⟨(R Z2266 u42 42),Z5990,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u127 Z3163 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,(R Z4688 u124 124),Z512,Z512⟩,⟨Z1503,Z5478,Z1503,Z1503⟩,⟨(R u49 Z2543 49),Z6338,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R Z3316 u124 124),(R (R (R Z7265 u40 40) u82 82) u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4855,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1813,Z5640,Z1813,Z1813⟩,⟨Z2755,(R (R (R Z6639 u40 40) u104 104) u110 110),Z2755,Z2755⟩,⟨Z3564,(R (R Z7638 u94 94) u108 108),Z3564,Z3564⟩⟩⟩,⟨⟨⟨Z152,Z3765,(R (R Z7780 u40 40) u104 104),Z152⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z5012 u76 76),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2029,Z5785,Z2029,Z2029⟩,⟨(R Z2989 u42 42),(R (R Z6868 u40 40) u104 104),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4085 u76 76),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1371,(R Z5146 u124 124),Z1371,Z1371⟩,⟨Z2357,(R Z6036 u82 82),Z2357,Z2357⟩,⟨Z3203,(R (R Z7138 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨Z587,(R Z4745 u76 76),Z587,Z587⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5528,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,(R (R Z6467 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3394,(R (R Z7289 u82 82) u110 110),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z762 15),Z4893,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1844 u40 40),(R Z5678 u124 124),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2791,(R Z6684 u108 108),Z2791,Z2791⟩,⟨Z3614,(R (R (R Z7669 u40 40) u104 104) u110 110),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3660,(R (R Z7707 u94 94) u108 108),(R u1 Z18 1)⟩,⟨(R u83 Z961 83),(R (R Z4919 u76 76) u124 124),(R u83 Z961 83),(R u83 Z961 83)⟩,⟨Z1900,Z5719,Z1900,Z1900⟩,⟨(R u127 Z2847 127),(R Z6751 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z226 65),Z3841,(R (R Z7830 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1273,(R (R Z5045 u76 76) u124 124),Z1273,Z1273⟩,⟨(R (R (R u106 Z2188 106) u108 108) u110 110),(R Z5833 u124 124),(R (R (R u106 Z2188 106) u108 108) u110 110),(R (R (R u106 Z2188 106) u108 108) u110 110)⟩,⟨(R Z3068 u124 124),(R Z6977 u108 108),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4364 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u20 Z1408 20),Z5169,(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2454,Z6159,Z2454,Z2454⟩,⟨(R u127 Z3251 127),(R (R Z7223 u82 82) u110 110),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z669,Z4804,Z669,Z669⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5553,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u20 Z2666 20),(R (R Z6543 u40 40) u104 104),(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3460,(R Z7480 u108 108),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R Z7731 u94 94),(R u1 Z40 1)⟩,⟨(R (R u20 Z996 20) u24 24),(R Z4969 u76 76),(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z1932,Z5743,Z1932,Z1932⟩,⟨(R u88 Z2892 88),(R Z6818 u94 94),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R Z273 u22 22),Z3873,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1297,Z5104,Z1297,Z1297⟩,⟨Z2247,(R Z5871 u124 124),Z2247,Z2247⟩,⟨(R u63 Z3125 63),(R (R (R Z7018 u40 40) u104 104) u110 110),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z482 u42 42),Z4544,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1469,Z5420,Z1469,Z1469⟩,⟨(R u113 Z2525 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3268 63),(R (R Z7246 u82 82) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z4825,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,⟨Z1787,(R Z5582 u124 124),Z1787,Z1787⟩,⟨(R u49 Z2719 49),Z6600,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3525,(R (R (R Z7614 u40 40) u104 104) u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3745,(R Z7760 u108 108),(R u65 Z115 65)⟩,⟨Z1129,(R Z4998 u76 76),Z1129,Z1129⟩,⟨(R Z1975 u110 110),Z5765,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u113 Z2953 113),Z6845,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4007,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1324,Z5129,Z1324,Z1324⟩,⟨Z2319,Z5996,Z2319,Z2319⟩,⟨Z3175,Z7104,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z551 79),Z4708,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,Z5495,Z1510,Z1510⟩,⟨(R u49 Z2547 49),Z6412,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z747 79),Z4859,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1818,Z5655,Z1818,Z1818⟩,⟨Z2767,(R (R Z6643 u40 40) u104 104),Z2767,Z2767⟩,⟨Z3577,(R Z7642 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3773,(R (R (R Z7798 u40 40) u104 104) u108 108),(R u20 Z160 20)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z5018 u76 76),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2107 u42 42),Z5790,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2998,(R Z6876 u108 108),Z2998,Z2998⟩⟩,⟨⟨(R Z374 u24 24),(R Z4104 u76 76),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u83 Z1382 83),Z5151,(R u83 Z1382 83),(R u83 Z1382 83)⟩,⟨Z2364,Z6068,Z2364,Z2364⟩,⟨(R Z3225 u94 94),(R (R (R Z7154 u40 40) u104 104) u110 110),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z591,(R (R Z4749 u76 76) u124 124),Z591,Z591⟩,⟨Z1606,Z5532,Z1606,Z1606⟩,⟨(R u113 Z2622 113),(R Z6480 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3412,(R Z7423 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z766 15),(R Z4899 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1860,Z5695,Z1860,Z1860⟩,⟨(R u86 Z2795 86),Z6712,(R u86 Z2795 86),(R u86 Z2795 86)⟩,⟨Z3618,Z7675,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3666,(R (R (R (R Z7713 u40 40) u94 94) u104 104) u108 108),(R u65 Z23 65)⟩,⟨(R (R u83 (R Z965 u81 81) 83) u84 84),(R Z4955 u76 76),(R (R u83 (R Z965 u81 81) 83) u84 84),(R (R u83 (R Z965 u81 81) 83) u84 84)⟩,⟨Z1911,(R Z5723 u124 124),Z1911,Z1911⟩,⟨Z2855,(R Z6755 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z238 65),Z3848,(R (R Z7844 u108 108) u110 110),(R u65 Z238 65)⟩,⟨(R Z1285 u81 81),(R Z5050 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨Z2199,Z5857,Z2199,Z2199⟩,⟨Z3084,(R Z6982 u94 94),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z441 65),Z4428,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u20 Z1412 20),Z5179,(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨(R Z2478 u40 40),(R Z6186 u82 82),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3255 127),(R Z7228 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z689,Z4809,Z689,Z689⟩,⟨Z1735,(R Z5557 u124 124),Z1735,Z1735⟩,⟨Z2685,(R Z6552 u108 108),Z2685,Z2685⟩,⟨Z3465,Z7577,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R (R Z7741 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R Z1048 u22 22),(R Z4974 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1942,Z5747,Z1942,Z1942⟩,⟨(R Z2906 u104 104),(R Z6825 u110 110),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u86 Z283 86),Z3878,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1301,Z5109,Z1301,Z1301⟩,⟨Z2251,Z5959,Z2251,Z2251⟩,⟨(R u63 Z3137 63),(R (R Z7027 u108 108) u110 110),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z491,Z4552,Z491,Z491⟩,⟨Z1491,Z5445,Z1491,Z1491⟩,⟨(R u113 Z2530 113),(R Z6232 u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4838,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1796,(R Z5586 u124 124),Z1796,Z1796⟩,⟨(R u113 Z2733 113),(R Z6616 u110 110),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3542,(R Z7618 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u83 (R u65 Z126 65) 83),Z3756,Z7766,(R u83 (R u65 Z126 65) 83)⟩,⟨(R (R Z1154 u19 19) u24 24),(R Z5003 u76 76),(R (R Z1154 u19 19) u24 24),(R (R Z1154 u19 19) u24 24)⟩,⟨(R Z2002 u40 40),(R Z5777 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2961,Z6854,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R Z4064 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5137,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2343 u110 110),Z6008,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3194,(R Z7118 u94 94),Z3194,Z3194⟩⟩,⟨⟨(R Z562 u76 76),(R Z4736 u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1519,(R Z5504 u124 124),Z1519,Z1519⟩,⟨(R u49 Z2551 49),Z6428,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),Z4870,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1826,Z5662,Z1826,Z1826⟩,⟨(R Z2777 u22 22),(R (R Z6651 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3591,Z7649,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3813,(R (R Z7802 u40 40) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1235,(R Z5023 u76 76),Z1235,Z1235⟩,⟨(R u106 Z2113 106),Z5804,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u106 Z3011 106),(R (R Z6894 u40 40) u104 104),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4147,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u20 Z1396 20),(R Z5155 u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨(R Z2371 u42 42),Z6092,(R Z2371 u42 42),(R Z2371 u42 42)⟩,⟨(R (R Z3229 u94 94) u110 110),(R Z7158 u108 108),(R (R Z3229 u94 94) u110 110),(R (R Z3229 u94 94) u110 110)⟩⟩,⟨⟨(R u15 Z630 15),Z4756,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1630 u24 24),Z5537,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 (R u83 Z2633 83) 113),(R Z6500 u94 94),(R u113 (R u83 Z2633 83) 113),(R u113 (R u83 Z2633 83) 113)⟩,⟨Z3418,(R (R Z7446 u40 40) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z787 79),(R Z4906 u76 76),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1868 u108 108),Z5704,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u86 Z2799 86),(R (R Z6724 u40 40) u104 104),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3633,(R Z7683 u110 110),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R (R (R Z7717 u40 40) u94 94) u104 104),(R u65 Z28 65)⟩,⟨(R u20 Z984 20),(R Z4960 u76 76),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z1919,Z5729,Z1919,Z1919⟩,⟨(R Z2880 u40 40),(R Z6761 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z251,Z3859,Z251,Z251⟩,⟨Z1289,(R (R Z5054 u76 76) u124 124),Z1289,Z1289⟩,⟨Z2214,Z5861,Z2214,Z2214⟩,⟨Z3091,(R Z6990 u94 94),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z450 65),Z4516,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5185 u124 124),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6194 u82 82),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3260 127),(R Z7235 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z694,Z4815,Z694,Z694⟩,⟨(R u106 Z1752 106),Z5565,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2697 u84 84) u124 124),Z6568,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3493,(R (R Z7584 u94 94) u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3726,(R (R Z7748 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R u86 Z1058 86),(R Z4978 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1956,Z5751,Z1956,Z1956⟩,⟨(R u49 Z2927 49),(R (R Z6834 u94 94) u108 108),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u86 Z289 86),Z3882,(R u86 Z289 86),(R u86 Z289 86)⟩,⟨Z1305,(R Z5113 u124 124),Z1305,Z1305⟩,⟨Z2261,Z5978,Z2261,Z2261⟩,⟨(R u127 Z3152 127),Z7036,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u106 Z503 106),Z4604,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R Z1495 u94 94),Z5469,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2535 113),Z6320,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),(R Z7255 u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4850,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1800,(R Z5606 u124 124),Z1800,Z1800⟩,⟨(R u113 Z2744 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3559,(R Z7633 u94 94),Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z141,Z3761,(R (R Z7776 u40 40) u104 104),Z141⟩,⟨(R u88 (R u83 Z1162 83) 88),(R Z5008 u76 76),(R u88 (R u83 Z1162 83) 88),(R u88 (R u83 Z1162 83) 88)⟩,⟨(R Z2024 u104 104),(R Z5781 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2978,(R (R (R Z6864 u40 40) u104 104) u108 108),Z2978,Z2978⟩⟩,⟨⟨(R u79 Z340 79),(R Z4077 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1364,Z5142,Z1364,Z1364⟩,⟨Z2350,Z6018,Z2350,Z2350⟩,⟨Z3198,(R Z7127 u94 94),Z3198,Z3198⟩⟩,⟨⟨Z580,(R Z4740 u76 76),Z580,Z580⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5519 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),Z6448,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3376,(R (R Z7284 u82 82) u108 108),Z3376,Z3376⟩⟩,⟨⟨Z758,Z4880,Z758,Z758⟩,⟨Z1833,Z5672,Z1833,Z1833⟩,⟨Z2782,Z6668,Z2782,Z2782⟩,⟨Z3601,(R (R Z7660 u40 40) u104 104),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3823,(R (R Z7820 u40 40) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z1257,(R (R Z5027 u76 76) u124 124),Z1257,Z1257⟩,⟨(R u106 Z2170 106),Z5810,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u63 Z3023 63),(R Z6909 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u88 Z396 88),Z4156,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1400,Z5160,Z1400,Z1400⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6132,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3237 63),(R Z7190 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4763,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1655 u94 94),Z5541,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2647,(R (R Z6516 u94 94) u108 108),Z2647,Z2647⟩,⟨Z3434,(R (R Z7461 u40 40) u104 104),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z794 79),(R Z4910 u76 76),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1873,Z5708,Z1873,Z1873⟩,⟨(R u63 Z2811 63),(R Z6731 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3641,(R Z7689 u94 94),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29791 ok29791)
