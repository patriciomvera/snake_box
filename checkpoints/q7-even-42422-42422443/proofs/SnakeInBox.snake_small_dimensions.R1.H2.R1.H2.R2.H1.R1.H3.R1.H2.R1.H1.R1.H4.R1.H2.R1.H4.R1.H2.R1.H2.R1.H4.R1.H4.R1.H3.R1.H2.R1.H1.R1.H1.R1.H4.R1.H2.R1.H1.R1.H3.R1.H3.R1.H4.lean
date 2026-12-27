import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s37048 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3490121) (lf 6936723459416915230756) (lf 57349)) (node (lf 1384489) (lf 1080963973643681808) (lf 909834884116725828) (lf 1384489)) (node (lf 58829979639883) (lf 9298239979323086733370) (lf 58829979639883) (lf 58829979639883)) (node (lf 1990887) (lf 945863686705791044) (lf 1990887) (lf 1990887))) (node (node (lf 13624254603) (lf 3391869) (lf 909817291662245924) (lf 13624254603)) (node (lf 131403384971431) (lf 8043555121041219354652) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510223433) (lf 9150593984532266614870) (lf 6510223433) (lf 6510223433)) (node (lf 16175194287) (lf 14966128728) (lf 16175194287) (lf 16175194287))) (node (node (lf 1237127) (lf 1080958479508570156) (lf 846770195682263082) (lf 1237127)) (node (lf 9076653869361651925158) (lf 7896107275837910876200) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510330671253) (lf 1004411578487455764) (lf 121510330671253) (lf 121510330671253)) (node (lf 8255332443) (lf 7231970430594467725324) (lf 8255332443) (lf 8255332443))) (node (node (lf 221207) (lf 1135024766928781398) (lf 891813887195267128) (lf 221207)) (node (lf 1135011022429847708) (lf 9150666019036560490540) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 8389369947) (lf 1004423674323501094) (lf 8389369947) (lf 8389369947)) (node (lf 3187075) (lf 6789203541226405904404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 3359063) (lf 765702103586127908) (lf 1204363)) (node (lf 101166412513444) (lf 1117002666804314128) (lf 7674755370644922777670) (lf 101166412513444)) (node (lf 5033730061) (lf 9298122893429356281928) (lf 5033730061) (lf 5033730061)) (node (lf 7315693605) (lf 936857580520210502) (lf 7315693605) (lf 7315693605))) (node (node (lf 94567463469188) (lf 107214061027344) (lf 7231889380094826070054) (lf 94567463469188)) (node (lf 335889) (lf 7896107269240841109532) (lf 335889) (lf 335889)) (node (lf 123159329751240) (lf 1004384090159480844) (lf 123159329751240) (lf 123159329751240)) (node (lf 140753663541456) (lf 7231790286609372577804) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1269787) (lf 1135002774548742190) (lf 7674674294856513683506) (lf 1269787)) (node (lf 16711622839) (lf 9298122875837170237480) (lf 16711622839) (lf 16711622839)) (node (lf 135804116066455) (lf 81371108990996) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852675792889672121417788) (lf 882782500026875916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1826967) (lf 819740897712504848) (lf 990893079266000952) (lf 1826967)) (node (lf 5704851525) (lf 7822320302841473335342) (lf 5704851525) (lf 5704851525)) (node (lf 123709890977949) (lf 122606955888682) (lf 123709890977949) (lf 123709890977949)) (node (lf 3408159) (lf 7748461254658811691028) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1613957) (lf 3408225) (lf 7453313358275015016484) (lf 1613957)) (node (lf 4094009387) (lf 1008923970718318608) (lf 111057922883658) (lf 4094009387)) (node (lf 44535523139655) (lf 8265105228598277226574) (lf 44535523139655) (lf 44535523139655)) (node (lf 62129454243913) (lf 111057050468426) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1140973581) (lf 136350381572112) (lf 846767996390572070) (lf 1140973581)) (node (lf 3825623077) (lf 8265123215508996046876) (lf 3825623077) (lf 3825623077)) (node (lf 120410819158163) (lf 891789698409218060) (lf 120410819158163) (lf 120410819158163)) (node (lf 991317) (lf 7674584201973245181964) (lf 991317) (lf 991317))) (node (node (lf 51129237020685) (lf 981894680869027912) (lf 882803390747803698) (lf 51129237020685)) (node (lf 102816351084699) (lf 7895990184446622285868) (lf 102816351084699) (lf 102816351084699)) (node (lf 103972048137830297584173128) (lf 909817291058266148) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 2105591) (lf 945832894541742092) (lf 2105591) (lf 2105591))) (node (node (lf 352291) (lf 963862685005709328) (lf 891816086218522684) (lf 352291)) (node (lf 98531217821732469624815622) (lf 9298113871936450363438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 778331) (lf 1004406083345154104) (lf 778331) (lf 778331)) (node (lf 3326251) (lf 7674728321559367811092) (lf 3326251) (lf 3326251)))) (node (node (node (lf 11208417415) (lf 3342697) (lf 7674728330355460833316) (lf 11208417415)) (node (lf 59927477723173) (lf 6715371533333206204444) (lf 59927477723173) (lf 59927477723173)) (node (lf 8781650092566125297862) (lf 9150548947436481200212) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943787) (lf 114356189388880) (lf 16040943787) (lf 16040943787))) (node (node (lf 14161436819) (lf 1135014318951071772) (lf 936839988938145830) (lf 14161436819)) (node (lf 303125) (lf 7600842277067709333544) (lf 303125) (lf 303125)) (node (lf 6241820755) (lf 122604942622732) (lf 6241820755) (lf 6241820755)) (node (lf 2039929) (lf 765688909715030028) (lf 2039929) (lf 2039929))) (node (node (lf 121506840682645) (lf 963886881576763476) (lf 7453331383668640809016) (lf 121506840682645)) (node (lf 68723570860061) (lf 7896134299634698403884) (lf 68723570860061) (lf 68723570860061)) (node (lf 138003542139083) (lf 122606553235492) (lf 138003542139083) (lf 138003542139083)) (node (lf 8658067553) (lf 7748371182666264117268) (lf 8658067553) (lf 8658067553))) (node (node (lf 1026913085091496068) (lf 1135001672419213328) (lf 103361073053756) (lf 1026913085091496068)) (node (lf 48933703852103) (lf 9150485880549023481910) (lf 48933703852103) (lf 48933703852103)) (node (lf 1153045214564942032) (lf 1004418178241675324) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3408193) (lf 936830092259754004) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 90119) (lf 3359055) (lf 7674593222366639472676) (lf 90119)) (node (lf 3825541159) (lf 927843783054671888) (lf 936856481612562500) (lf 3825541159)) (node (lf 129207314768011) (lf 8265069196502723313736) (lf 129207314768011) (lf 129207314768011)) (node (lf 1925315) (lf 122608700555332) (lf 1925315) (lf 1925315))) (node (node (lf 13624369291) (lf 3383707) (lf 8117504231320823922724) (lf 13624369291)) (node (lf 1071961176664260750) (lf 9297933718055750565916) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 6510223377) (lf 9298276023513268551766) (lf 6510223377) (lf 6510223377)) (node (lf 16040911023) (lf 120953259155548) (lf 16040911023) (lf 16040911023))) (node (node (lf 14429642899) (lf 819750800632234030) (lf 882798992701292586) (lf 14429642899)) (node (lf 1515577) (lf 9298059825442386935848) (lf 1515577) (lf 1515577)) (node (lf 117112082825364) (lf 1004417076045676564) (lf 117112082825364) (lf 117112082825364)) (node (lf 16980599003) (lf 7748479264659274694668) (lf 16980599003) (lf 16980599003))) (node (node (lf 10551960966120767406094) (lf 1080983768276009050) (lf 909828285704781880) (lf 10551960966120767406094)) (node (lf 1564847) (lf 7600878309163263246382) (lf 1564847) (lf 1564847)) (node (lf 68725987057749) (lf 122606687453222) (lf 68725987057749) (lf 68725987057749)) (node (lf 3293453) (lf 7453286327881157722132) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597587) (lf 3539287) (lf 7231925407792333471780) (lf 1597587)) (node (lf 102816082665643) (lf 981897974504865808) (lf 936857581124190278) (lf 102816082665643)) (node (lf 6241787973) (lf 8855446071655795523656) (lf 6241787973) (lf 6241787973)) (node (lf 15369543845) (lf 108858027212870) (lf 15369543845) (lf 15369543845))) (node (node (lf 1171471) (lf 109964249595920) (lf 6936804525309719674918) (lf 1171471)) (node (lf 11216124825265393434640) (lf 9150485866255372320796) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 131956429430984) (lf 860278797688422412) (lf 131956429430984) (lf 131956429430984)) (node (lf 942163) (lf 7748299120674179547148) (lf 942163) (lf 942163))) (node (node (lf 10537361555) (lf 1008913531129298998) (lf 7674692309255023198258) (lf 10537361555)) (node (lf 33539064487979) (lf 9298140890235679752232) (lf 33539064487979) (lf 33539064487979)) (node (lf 1108007568553853078) (lf 860280998322323492) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140754468946108) (lf 891789699013197836) (lf 140754468946108) (lf 140754468946108))) (node (node (lf 1318945) (lf 954848888546885648) (lf 990893080339775544) (lf 1318945)) (node (lf 1026937276696404162) (lf 9150485876150976970798) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 139103322218709) (lf 882810542271004722) (lf 139103322218709) (lf 139103322218709)) (node (lf 3178789) (lf 828743702544842772) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 8117396144929766834212) (lf 11074183301)) (node (lf 24741897609229) (lf 1008926169741606928) (lf 114356189331536) (lf 24741897609229)) (node (lf 100949364644900102929465414) (lf 8265123242996786741326) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 66527500509225) (lf 111063493050442) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1204243) (lf 900809546141335580) (lf 7674728331454972461094) (lf 1204243)) (node (lf 4094058517) (lf 9298239962830412316700) (lf 4094058517) (lf 4094058517)) (node (lf 133605361344659) (lf 936825694683004940) (lf 133605361344659) (lf 133605361344659)) (node (lf 8121147447) (lf 738667311682322444) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127537679366701088780) (lf 1080973874818842696) (lf 8117477217419641045042) (lf 85837127537679366701088780)) (node (lf 7010609527555859234970) (lf 9297942734051098345516) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 12691900407449987498056) (lf 945860936114782244) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 2056439) (lf 76973062422540) (lf 2056439) (lf 2056439))) (node (node (lf 1400995) (lf 1116985074618007568) (lf 7674755365147364638780) (lf 1400995)) (node (lf 113812943986823) (lf 9298122879135705120814) (lf 113812943986823) (lf 113812943986823)) (node (lf 1827035) (lf 1004418177973239864) (lf 1827035) (lf 1827035)) (node (lf 3359031) (lf 882786897804951572) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646727) (lf 3342701) (lf 882795693897973796) (lf 1646727)) (node (lf 95119232770189) (lf 8043537106642709839900) (lf 95119232770189) (lf 95119232770189)) (node (lf 8781650092016033906830) (lf 9150566961834990714964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930667) (lf 115455096979538) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10182981046450943836164) (lf 963877533915988008) (lf 990883184466690086) (lf 10182981046450943836164)) (node (lf 30239992635415) (lf 8855220874082240544808) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133264076869) (lf 1004393986301149204) (lf 51133264076869) (lf 51133264076869)) (node (lf 70926621024345) (lf 7305712370893166362636) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 103914386137229) (lf 1008922877850550356) (lf 846777891995222072) (lf 103914386137229)) (node (lf 4094009373) (lf 8855392013067104190508) (lf 4094009373) (lf 4094009373)) (node (lf 9224371956933029675210) (lf 860288695038050342) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056889) (lf 738671709997269012) (lf 1056889) (lf 1056889))) (node (node (lf 88859811084653856798556166) (lf 927837185984806928) (lf 103361341620284) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 9150566945342316298294) (lf 57729796874309) (lf 57729796874309)) (node (lf 1153045214564843680) (lf 1004423675799896124) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3547567) (lf 945837291514511380) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1106053) (lf 3490127) (lf 747687705076613156) (lf 1106053)) (node (lf 7046766629) (lf 1116994970222805008) (lf 945863680867319876) (lf 7046766629)) (node (lf 1053962173196812426) (lf 8265096218100487585864) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8929278100447367282850) (lf 107764958167108) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1946296333) (lf 3506559) (lf 8117513238520078680100) (lf 1946296333)) (node (lf 385065) (lf 8855220867485170778140) (lf 385065) (lf 385065)) (node (lf 62127843385361) (lf 9298239996915272777818) (lf 62127843385361) (lf 62127843385361)) (node (lf 62129722695761) (lf 12818677864) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237141) (lf 954870335063883822) (lf 936842186887659562) (lf 1237141)) (node (lf 3825655849) (lf 7896161319033439420456) (lf 3825655849) (lf 3825655849)) (node (lf 48934106587207) (lf 105013293285396) (lf 48934106587207) (lf 48934106587207)) (node (lf 16846250203) (lf 846753703007846412) (lf 16846250203) (lf 16846250203))) (node (node (lf 1564833) (lf 1080987066810892384) (lf 7748569360841078079544) (lf 1564833)) (node (lf 581699) (lf 9150404811357684154414) (lf 581699) (lf 581699)) (node (lf 68725987057693) (lf 882810541734133802) (lf 68725987057693) (lf 68725987057693)) (node (lf 3277077) (lf 8117369114535909539860) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483134469) (lf 3293529) (lf 7748434241857140441124) (lf 2483134469)) (node (lf 102816082649227) (lf 1135020364117164048) (lf 936859779073704010) (lf 102816082649227)) (node (lf 6241787917) (lf 9298239987019668127816) (lf 6241787917) (lf 6241787917)) (node (lf 7047274535) (lf 108858631249990) (lf 7047274535) (lf 7047274535))) (node (node (lf 5301723143) (lf 116561319460880) (lf 7674674288259443916838) (lf 5301723143)) (node (lf 133603213631667) (lf 9150512887853136592924) (lf 133603213631667) (lf 133603213631667)) (node (lf 102158438020456222141603906) (lf 801717705861644300) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880275) (lf 6125057699778824273932) (lf 16577880275) (lf 16577880275))) (node (node (lf 12550627475) (lf 963877535123947578) (lf 846774593728774194) (lf 12550627475)) (node (lf 11585104750433446281258) (lf 9150666016837537234984) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 66526426882133) (lf 1004403882979688484) (lf 66526426882133) (lf 66526426882133)) (node (lf 140754468700348) (lf 909804096448970764) (lf 140754468700348) (lf 140754468700348))) (node (node (lf 270353) (lf 1116978477548142608) (lf 7674728343549600366652) (lf 270353)) (node (lf 1026937276495052932) (lf 8043708253324154880046) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1135030266232520916) (lf 1004411580500721714) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 3309861) (lf 7674692292762348781588) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4764917767) (lf 3260771) (lf 7453331372673524531236) (lf 4764917767)) (node (lf 59926403964941) (lf 1080987063388209168) (lf 114356457898064) (lf 59926403964941)) (node (lf 114912858300615) (lf 9150593980134220103758) (lf 114912858300615) (lf 114912858300615)) (node (lf 108807751456828358694338600) (lf 122609103372362) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 10134659219) (lf 954870333855924252) (lf 882796793678037030) (lf 10134659219)) (node (lf 417813) (lf 6862963506918730334248) (lf 417813) (lf 417813)) (node (lf 8929206032956583854226) (lf 76972190007308) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130775) (lf 7305658327697637818380) (lf 16712130775) (lf 16712130775))) (node (node (lf 85837127663781805736230924) (lf 954876383787122766) (lf 936846586007912498) (lf 85837127663781805736230924)) (node (lf 9224227823600260169882) (lf 9297996777246626889772) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 51133398212635) (lf 90166329540644) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023663) (lf 6125057704176870785044) (lf 2023663) (lf 2023663))) (node (node (lf 88255274378863047984037892) (lf 900814488306286608) (lf 909830485801779260) (lf 88255274378863047984037892)) (node (lf 7896134315035445444742) (lf 8855446057362144362542) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 70925010313305) (lf 101162049855544) (lf 70925010313305) (lf 70925010313305)) (node (lf 3522871) (lf 891794097059708948) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646761) (lf 3178869) (lf 891802892078989348) (lf 1646761)) (node (lf 103365704237220) (lf 9297915703657241051164) (lf 103365704237220) (lf 103365704237220)) (node (lf 7583965263) (lf 9150666041026793046100) (lf 7583965263) (lf 7583965263)) (node (lf 8389500973) (lf 122609640210514) (lf 8389500973) (lf 8389500973))) (node (node (lf 10537312389) (lf 783720904101576748) (lf 7674647268860702900266) (lf 10537312389)) (node (lf 11437512781245968695318) (lf 7822239234749645635624) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 48933972254741) (lf 1004400583371014164) (lf 48933972254741) (lf 48933972254741)) (node (lf 140754200477880) (lf 6936804511016068513804) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 6936696433977169445004) (lf 981902377450422358) (lf 7674728341350577111096) (lf 6936696433977169445004)) (node (lf 103916399599773) (lf 8265105209906579554348) (lf 103916399599773) (lf 103916399599773)) (node (lf 9224371956382669815962) (lf 882796792805621798) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050873) (lf 7231871355800711905300) (lf 17249050873) (lf 17249050873))) (node (node (lf 100616656707719) (lf 1008901980485435408) (lf 8117459212916736180292) (lf 100616656707719)) (node (lf 12101532535098593321028) (lf 9298059835337991585850) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 942187) (lf 891820484734795844) (lf 942187) (lf 942187)) (node (lf 3260741) (lf 990873288056700948) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1597573) (lf 3195219) (lf 6936741473815424745508) (lf 1597573)) (node (lf 101716168335525) (lf 963880277192015888) (lf 107759388000324) (lf 101716168335525)) (node (lf 7315529803) (lf 8043744296414825070664) (lf 7315529803) (lf 7315529803)) (node (lf 7047258181) (lf 107759388057668) (lf 7047258181) (lf 7047258181))) (node (node (lf 95118293049483) (lf 92369915805712) (lf 90167201955876) (lf 95118293049483)) (node (lf 7583686673) (lf 7896044218846057807900) (lf 7583686673) (lf 7583686673)) (node (lf 132505178595529) (lf 9298276029010826690656) (lf 132505178595529) (lf 132505178595529)) (node (lf 111225898279995991999184976) (lf 6124985642184786214924) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 12416458901) (lf 1008913530592428078) (lf 93465736970282) (lf 12416458901)) (node (lf 8120639529) (lf 9298113868637915480104) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215151126) (lf 1004423673115541524) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2072701) (lf 7748515293456293724172) (lf 2072701) (lf 2072701))) (node (node (lf 1564827) (lf 1135043458626453624) (lf 936849884811231288) (lf 1564827)) (node (lf 1630403) (lf 7896044228741662457902) (lf 1630403) (lf 1630403)) (node (lf 8389369885) (lf 105014769680426) (lf 8389369885) (lf 8389369885)) (node (lf 3473693) (lf 7231952420594004721684) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630814725) (lf 3178845) (lf 801730900873592868) (lf 4630814725)) (node (lf 8633913990596238000266) (lf 1080980466318344208) (lf 945866979402203210) (lf 8633913990596238000266)) (node (lf 7315431437) (lf 8265096221399022469198) (lf 7315431437) (lf 7315431437)) (node (lf 16577781959) (lf 936859779543466058) (lf 16577781959) (lf 16577781959))) (node (node (lf 11745222791) (lf 123156241842192) (lf 828753598149492774) (lf 11745222791)) (node (lf 1089973376620322978) (lf 8043744272225569259548) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 120410953392339) (lf 1004406080392364044) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 6936714439023520940044) (lf 16309182643) (lf 16309182643))) (node (node (lf 14698373275) (lf 927851487487967304) (lf 7748515314347014651954) (lf 14698373275)) (node (lf 103916399648923) (lf 6862972516317008347180) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332287332425) (lf 1004410480049553444) (lf 53332287332425) (lf 53332287332425)) (node (lf 1007735) (lf 936825694213242892) (lf 1007735) (lf 1007735))) (node (node (lf 15100813469) (lf 819747494782369808) (lf 882808888037507132) (lf 15100813469)) (node (lf 43435608825863) (lf 7896161322331974303790) (lf 43435608825863) (lf 43435608825863)) (node (lf 1135028616763703452) (lf 105015306682418) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3309863) (lf 846758100785922068) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3211625) (lf 846766896878944292) (lf 1368199)) (node (lf 4094009357) (lf 1135039055815114768) (lf 120953527566424) (lf 4094009357)) (node (lf 114912858267791) (lf 9298276019115222040654) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315742795) (lf 114355585351760) (lf 7315742795) (lf 7315742795))) (node (node (lf 12013723795) (lf 1008913529384468508) (lf 7674755353052736733222) (lf 12013723795)) (node (lf 466965) (lf 8855211866882985787432) (lf 466965) (lf 466965)) (node (lf 48933972369477) (lf 105012756545548) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577781975) (lf 747674511205515276) (lf 16577781975) (lf 16577781975))) (node (node (lf 103914386186381) (lf 1008919579315667022) (lf 990889781536456754) (lf 103914386186381)) (node (lf 4094124061) (lf 8265042159511796252716) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 105014367158308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1958079) (lf 7231862348601457147924) (lf 1958079) (lf 1958079))) (node (node (lf 125905692565637) (lf 981879282806915088) (lf 936852083566051388) (lf 125905692565637)) (node (lf 1646665) (lf 9298239972726016966702) (lf 1646665) (lf 1646665)) (node (lf 106390194929471084095471648) (lf 882808887433527356) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3506491) (lf 8117477200926966628372) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033517067) (lf 3449251) (lf 7674755351953225105444) (lf 5033517067)) (node (lf 103365704188044) (lf 7379472334386467536924) (lf 103365704188044) (lf 103365704188044)) (node (lf 44535523123217) (lf 8855419057754612645974) (lf 44535523123217) (lf 44535523123217)) (node (lf 7449731119) (lf 120952655151192) (lf 7449731119) (lf 7449731119))) (node (node (lf 1237015) (lf 954857689941966892) (lf 828755795830571050) (lf 1237015)) (node (lf 101717107859607) (lf 7379535391378320605224) (lf 101717107859607) (lf 101717107859607)) (node (lf 5704818709) (lf 882810540257738772) (lf 5704818709) (lf 5704818709)) (node (lf 17181909176) (lf 828739303156154380) (lf 17181909176) (lf 17181909176))) (node (node (lf 8117414157133615890572) (lf 1080981569252753494) (lf 882806689014251576) (lf 8117414157133615890572)) (node (lf 103916332482716) (lf 9150566939844758159404) (lf 103916332482716) (lf 103916332482716)) (node (lf 68725987057755) (lf 1004417077253636134) (lf 68725987057755) (lf 68725987057755)) (node (lf 17249018081) (lf 747678908983590932) (lf 17249018081) (lf 17249018081))) (node (node (lf 6715398561535624495238) (lf 837769590141796368) (lf 7748542345840383574084) (lf 6715398561535624495238)) (node (lf 14027399365) (lf 8265123232001670463546) (lf 14027399365) (lf 14027399365)) (node (lf 1990885) (lf 1004413780731969604) (lf 1990885) (lf 1990885)) (node (lf 3211591) (lf 990873289130475540) (lf 3211591) (lf 3211591)))))) (node (node (node (node (node (lf 90117) (lf 3162443) (lf 7231871364596804927524) (lf 90117)) (node (lf 2751782949) (lf 1116992771199516688) (lf 7748569367438147846212) (lf 2751782949)) (node (lf 99740291233317385788735498) (lf 9298276008120105762874) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892547) (lf 945863680263340100) (lf 1892547) (lf 1892547))) (node (node (lf 11476787339) (lf 3416479) (lf 909817291930681380) (lf 11476787339)) (node (lf 131403384971407) (lf 8264916049926136627228) (lf 131403384971407) (lf 131403384971407)) (node (lf 7583965257) (lf 9298167937122211463254) (lf 7583965257) (lf 7583965257)) (node (lf 16040943823) (lf 12818677848) (lf 16040943823) (lf 16040943823))) (node (node (lf 1499287) (lf 1080958476085649452) (lf 7453367404769078444074) (lf 1499287)) (node (lf 9076653869361651925142) (lf 8265042157312772997160) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120960574963908) (lf 909808494965243924) (lf 120960574963908) (lf 120960574963908)) (node (lf 8255135803) (lf 7305757406889440149516) (lf 8255135803) (lf 8255135803))) (node (node (lf 221199) (lf 1008926169741606947) (lf 891813888269008952) (lf 221199)) (node (lf 138551150084252) (lf 9298239971626505338924) (lf 138551150084252) (lf 138551150084252)) (node (lf 6241869853) (lf 91266445205542) (lf 6241869853) (lf 6241869853)) (node (lf 3219847) (lf 6936777493816350752788) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 3408215) (lf 765702103854563364) (lf 1335435)) (node (lf 1400875) (lf 1135017065582231568) (lf 909835982286176326) (lf 1400875)) (node (lf 7315628107) (lf 8265123239698251857992) (lf 7315628107) (lf 7315628107)) (node (lf 827461) (lf 945864779774967878) (lf 827461) (lf 827461))) (node (node (lf 94568470126730) (lf 100066497314832) (lf 765703202024013862) (lf 94568470126730)) (node (lf 925737) (lf 8043681221830785957916) (lf 925737) (lf 925737)) (node (lf 131955422773448) (lf 860277698176778252) (lf 131955422773448) (lf 131955422773448)) (node (lf 140753663541456) (lf 7305577262904345001996) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 3959660571) (lf 900827140072210486) (lf 828760193877082162) (lf 3959660571)) (node (lf 16711622825) (lf 8265123222106065813544) (lf 16711622825) (lf 16711622825)) (node (lf 1108007568553951430) (lf 122605479493652) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139105067049149) (lf 7453376395475658784780) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1564815) (lf 837755296490422288) (lf 101162049798200) (lf 1564815)) (node (lf 97926681115941660810297348) (lf 8043681231726390607918) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139103053766869) (lf 1004403883919212594) (lf 139103053766869) (lf 139103053766869)) (node (lf 3440927) (lf 828743701202665492) (lf 3440927) (lf 3440927)))) (node (node (node (lf 10000375941) (lf 3440993) (lf 7674674287159932289060) (lf 10000375941)) (node (lf 3020251149) (lf 1080981565829988368) (lf 990902975675990090) (lf 3020251149)) (node (lf 61028331806791) (lf 8855401038958056620110) (lf 61028331806791) (lf 61028331806791)) (node (lf 66528037642313) (lf 122609103208522) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 5435957261) (lf 138549404860432) (lf 846767996659007526) (lf 5435957261)) (node (lf 3825623061) (lf 9298140883638609985564) (lf 3825623061) (lf 3825623061)) (node (lf 133605361377491) (lf 1004411577950584844) (lf 133605361377491) (lf 133605361377491)) (node (lf 1024085) (lf 7748371178268217606156) (lf 1024085) (lf 1024085))) (node (node (lf 51131384569877) (lf 981894683016511560) (lf 7674737345251296985138) (lf 51131384569877)) (node (lf 138001260109995) (lf 8264925065921484406828) (lf 138001260109995) (lf 138001260109995)) (node (lf 12691792317210438565960) (lf 1004413778584485924) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 2105583) (lf 945832894810177548) (lf 2105583) (lf 2105583))) (node (node (lf 417827) (lf 981877083783626768) (lf 8117459208518689669180) (lf 417827)) (node (lf 98531217821735768159698950) (lf 8265105211006091182126) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 778327) (lf 1004410481391730744) (lf 778327) (lf 778327)) (node (lf 3211569) (lf 7748515297854340235284) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13355901063) (lf 3178861) (lf 7748515306650433257508) (lf 13355901063)) (node (lf 59926403915789) (lf 6862945485923151052828) (lf 59926403915789) (lf 59926403915789)) (node (lf 8191291231262545068174) (lf 9298122900026426048596) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16846250187) (lf 122609505992784) (lf 16846250187) (lf 16846250187))) (node (node (lf 7748434236364146507923) (lf 783718705078321192) (lf 936839989206581286) (lf 7748434236364146507923)) (node (lf 11363464596172407341076) (lf 7822203205952626606120) (lf 11363464596172407341076) (lf 11363464596172407341076)) (node (lf 5704933445) (lf 860277698713649172) (lf 5704933445) (lf 5704933445)) (node (lf 8121032793) (lf 6789203536828359393292) (lf 8121032793) (lf 8121032793))) (node (node (lf 103914654638221) (lf 981901280086278228) (lf 7674692312553558081592) (lf 103914654638221)) (node (lf 499757) (lf 8265069181109560524844) (lf 499757) (lf 499757)) (node (lf 121510733373595) (lf 1004396186532397094) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056893) (lf 738671708655091732) (lf 1056893) (lf 1056893))) (node (node (lf 1026915284114751620) (lf 819750793317302288) (lf 103361341489212) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 8855392018564662329398) (lf 57729796874311) (lf 57729796874311)) (node (lf 1013431976714698912) (lf 105015977639996) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3440961) (lf 8117504222524730900500) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 155655) (lf 3408207) (lf 7748380198661611896868) (lf 155655)) (node (lf 7046766631) (lf 963872580610506768) (lf 936856481880997956) (lf 7046766631)) (node (lf 1053962173398212802) (lf 8855365006862502707272) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1925283) (lf 990899682979577924) (lf 1925283) (lf 1925283))) (node (node (lf 13624500363) (lf 3408255) (lf 936838889426518052) (lf 13624500363)) (node (lf 1071961176664227982) (lf 6715398554930970476572) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 7583965201) (lf 8855446081551400173658) (lf 7583965201) (lf 7583965201)) (node (lf 16040714415) (lf 122610311299164) (lf 16040714415) (lf 16040714415))) (node (node (lf 12282159239) (lf 900827139535339566) (lf 7674737340853250474026) (lf 12282159239)) (node (lf 466999) (lf 8265069178910537269288) (lf 466999) (lf 466999)) (node (lf 990909030104334484) (lf 945860935041040404) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980598971) (lf 846753701665669132) (lf 16980598971) (lf 16980598971))) (node (node (lf 1319067) (lf 1080983770423492698) (lf 8117477220718175928376) (lf 1319067)) (node (lf 499769) (lf 7822239238048180518958) (lf 499769) (lf 499769)) (node (lf 53332555767837) (lf 1004400584847409194) (lf 53332555767837) (lf 53332555767837)) (node (lf 3375377) (lf 7674647256766074994708) (lf 3375377) (lf 3375377)))) (node (node (node (lf 7158066364012550996100) (lf 3178841) (lf 7305712384087305895972) (lf 7158066364012550996100)) (node (lf 96218878664843) (lf 1008919572671741968) (lf 936857581392625734) (lf 96218878664843)) (node (lf 7315529797) (lf 9150593976835685220424) (lf 7315529797) (lf 7315529797)) (node (lf 15369535652) (lf 122608834773062) (lf 15369535652) (lf 15369535652))) (node (node (lf 3154255887) (lf 113260637044752) (lf 7231952430489609371686) (lf 3154255887)) (node (lf 1466419) (lf 9298059818845317169180) (lf 1466419) (lf 1466419)) (node (lf 1728595) (lf 1004393985764278284) (lf 1728595) (lf 1728595)) (node (lf 942131) (lf 666609716570521612) (lf 942131) (lf 942131))) (node (node (lf 10537361547) (lf 1080963977066709046) (lf 846774592386596914) (lf 10537361547)) (node (lf 32439015923739) (lf 8855446054063609479208) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076798001593970114710) (lf 860285396368900132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606779068) (lf 891789699281633292) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 2214830097) (lf 963856087935844368) (lf 101162318364728) (lf 2214830097)) (node (lf 954873085387358340) (lf 9298059828740921819182) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 123709890928797) (lf 882803389875388466) (lf 123709890928797) (lf 123709890928797)) (node (lf 3195173) (lf 7231970434992514236436) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221666949) (lf 3539297) (lf 828752498369429540) (lf 13221666949)) (node (lf 59926403964965) (lf 1080983764853276688) (lf 114356457766992) (lf 59926403964965)) (node (lf 100948774286038799349235726) (lf 8855419053356566134862) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 108807751488355205487820872) (lf 111057654505546) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 3422724115) (lf 900827138327379996) (lf 7748515307749944885286) (lf 3422724115)) (node (lf 499763) (lf 9298275991627431346204) (lf 499763) (lf 499763)) (node (lf 8929206034056162730178) (lf 945832893937762316) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986667575) (lf 738667311950757900) (lf 7986667575) (lf 7986667575))) (node (node (lf 85837127663781805736280084) (lf 1117002671837872200) (lf 7748569357542543196210) (lf 85837127663781805736280084)) (node (lf 9224227824150620029098) (lf 8855256905078282829868) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1794139) (lf 945846088077295652) (lf 1794139) (lf 1794139)) (node (lf 2056431) (lf 990868890815528972) (lf 2056431) (lf 2056431))) (node (node (lf 1466531) (lf 1134999473395925008) (lf 7748542341442337062972) (lf 1466531)) (node (lf 127008023060679) (lf 8265123225404600696878) (lf 127008023060679) (lf 127008023060679)) (node (lf 1827031) (lf 105015709204536) (lf 1827031) (lf 1827031)) (node (lf 3408183) (lf 882786898073387028) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1384581) (lf 3285391) (lf 882795694166409252) (lf 1384581)) (node (lf 103915460059277) (lf 8264898035527627112476) (lf 103915460059277) (lf 103915460059277)) (node (lf 1712209) (lf 8855446078252865290324) (lf 1712209) (lf 1712209)) (node (lf 8389501035) (lf 990907373118521426) (lf 8389501035) (lf 8389501035))) (node (node (lf 10537312403) (lf 1008913530189774888) (lf 990883184735125542) (lf 10537312403)) (node (lf 65424633258023) (lf 9150368779262130241576) (lf 65424633258023) (lf 65424633258023)) (node (lf 6241853525) (lf 860280997248581652) (lf 6241853525) (lf 6241853525)) (node (lf 66527500640313) (lf 8117369110137863028748) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 121506572181645) (lf 1080980471888609364) (lf 846777892263657528) (lf 121506572181645)) (node (lf 8389107757) (lf 9150539918246993887276) (lf 8389107757) (lf 8389107757)) (node (lf 8191345281055680184474) (lf 1004403883113906214) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 6272640663966070390804) (lf 8657969249) (lf 8657969249))) (node (node (lf 100617059377319) (lf 954858784151683088) (lf 7453376426261984362564) (lf 100617059377319)) (node (lf 57730333745221) (lf 9150593966940080570422) (lf 57730333745221) (lf 57730333745221)) (node (lf 843877) (lf 105015977771068) (lf 843877) (lf 843877)) (node (lf 3178821) (lf 8117513229723985657876) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1138821) (lf 3539279) (lf 747687705345048612) (lf 1138821)) (node (lf 57728185999397) (lf 1135009369000722448) (lf 945863681135755332) (lf 57728185999397)) (node (lf 8634058124478159274122) (lf 8855392028460266979400) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1876069) (lf 107759119622212) (lf 1876069) (lf 1876069))) (node (node (lf 3020038157) (lf 3539327) (lf 945846088681275428) (lf 3020038157)) (node (lf 3154452497) (lf 9297942725255005323292) (lf 3154452497) (lf 3154452497)) (node (lf 62128917192721) (lf 9298276025712291807322) (lf 62128917192721) (lf 62128917192721)) (node (lf 7584194665) (lf 7248609375) (lf 7584194665) (lf 7584194665))) (node (node (lf 12416376981) (lf 963877534318641198) (lf 936842187961401386) (lf 12416376981)) (node (lf 8120639543) (lf 8265096200508301541416) (lf 8120639543) (lf 8120639543)) (node (lf 48934106587159) (lf 81370236518420) (lf 48934106587159) (lf 48934106587159)) (node (lf 16846250171) (lf 7305793435686459179020) (lf 16846250171) (lf 16846250171))) (node (node (lf 1826977) (lf 1080987068958376032) (lf 936849883469054008) (lf 1826977)) (node (lf 614467) (lf 9297978763947629002798) (lf 614467) (lf 614467)) (node (lf 8389369941) (lf 882798991828877354) (lf 8389369941) (lf 8389369941)) (node (lf 3326229) (lf 801722104512135188) (lf 3326229) (lf 3326229)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 801730899531415588) (lf 4630618117)) (node (lf 129204361715851) (lf 963886874261880848) (lf 8117504252211544850506) (lf 129204361715851)) (node (lf 7315529741) (lf 9298276015816687157320) (lf 7315529741) (lf 7315529741)) (node (lf 6912794663) (lf 122608834904134) (lf 6912794663) (lf 6912794663))) (node (node (lf 5301985295) (lf 117658683621392) (lf 828753596807315494) (lf 5301985295)) (node (lf 133602945163411) (lf 7896161312436369653788) (lf 133602945163411) (lf 133602945163411)) (node (lf 102157552558725185994768402) (lf 860288693293219852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880243) (lf 6272631652368769122316) (lf 16577880243) (lf 16577880243))) (node (node (lf 14698111123) (lf 1008913531397734458) (lf 7305793456577180106802) (lf 14698111123)) (node (lf 11585104750433446281242) (lf 9298239969427482083368) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 53332287348809) (lf 1004406082002976804) (lf 53332287348809) (lf 53332287348809)) (node (lf 1056891) (lf 8117477196528920117260) (lf 1056891) (lf 1056891))) (node (node (lf 6509830161) (lf 1134992876326060048) (lf 7748515319844572790844) (lf 6509830161)) (node (lf 1630279) (lf 8265069182209072152622) (lf 1630279) (lf 1630279)) (node (lf 1008927827197329564) (lf 105015306551346) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326245) (lf 7748479269057321205780) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4765048839) (lf 3309923) (lf 7674692301558441803812) (lf 4765048839)) (node (lf 4094009381) (lf 1117015860944044048) (lf 990907372917162066) (lf 4094009381)) (node (lf 131405666967755) (lf 9298167932724164952142) (lf 131405666967755) (lf 131405666967755)) (node (lf 108807751488355205487591464) (lf 945870277333106768) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 10403094675) (lf 963877533110681628) (lf 7674737338654227218470) (lf 10403094675)) (node (lf 499769) (lf 7379472340983537303592) (lf 499769) (lf 499769)) (node (lf 8929206034056095482002) (lf 122604942458892) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130743) (lf 7674593209172499939340) (lf 16712130743) (lf 16712130743))) (node (node (lf 86322065875085) (lf 963883583041880142) (lf 936846586276347954) (lf 86322065875085)) (node (lf 1548349) (lf 7600959372857044434988) (lf 1548349) (lf 1548349)) (node (lf 67626072629275) (lf 122606553071652) (lf 67626072629275) (lf 67626072629275)) (node (lf 2023647) (lf 6567779561946705330196) (lf 2023647) (lf 2023647))) (node (node (lf 95119098552453) (lf 927836086473162768) (lf 909830486070214716) (lf 95119098552453)) (node (lf 8486430125394151096454) (lf 9150593962542034059310) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 53332555800609) (lf 105015709368376) (lf 53332555800609) (lf 53332555800609)) (node (lf 3359035) (lf 7674755343157132083220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 109962438164612) (lf 3277173) (lf 8117459195324550135844) (lf 109962438164612)) (node (lf 95119165653132) (lf 6420241642551826022428) (lf 95119165653132) (lf 95119165653132)) (node (lf 5436465169) (lf 9298239993616737894484) (lf 5436465169) (lf 5436465169)) (node (lf 110016824881924623630630956) (lf 115455969452114) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14295474325) (lf 878297596391964716) (lf 6936804527508742930474) (lf 14295474325)) (node (lf 101717107957927) (lf 8264961092519480180776) (lf 101717107957927) (lf 101717107957927)) (node (lf 5973385237) (lf 1004403881905946644) (lf 5973385237) (lf 5973385237)) (node (lf 140754200477880) (lf 7231952416195958210572) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117288054694580748428) (lf 981902379597906006) (lf 7748515317645549535288) (lf 8117288054694580748428)) (node (lf 139100906021037) (lf 8855401020266358947884) (lf 139100906021037) (lf 139100906021037)) (node (lf 1810525) (lf 1004410480183771174) (lf 1810525) (lf 1810525)) (node (lf 17249050865) (lf 7305658332095684329492) (lf 17249050865) (lf 17249050865))) (node (node (lf 127005875314855) (lf 1080959575597105168) (lf 891820485338775620) (lf 127005875314855)) (node (lf 114912455614661) (lf 9298113878533520130106) (lf 114912455614661) (lf 114912455614661)) (node (lf 106994141370981130044981282) (lf 1004411581708681284) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293509) (lf 81370840498196) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1138823) (lf 3227987) (lf 7231889378995314442276) (lf 1138823)) (node (lf 11342766245) (lf 981894675969933328) (lf 990899677141106756) (lf 11342766245)) (node (lf 5436432397) (lf 8265105225299742343240) (lf 5436432397) (lf 5436432397)) (node (lf 7047258149) (lf 122608700719172) (lf 7047258149) (lf 7047258149))) (node (node (lf 95118293049477) (lf 94568939094032) (lf 990882084955062308) (lf 95118293049477)) (node (lf 368681) (lf 8855274910680699322396) (lf 368681) (lf 368681)) (node (lf 132506252353743) (lf 9298276037806919712880) (lf 132506252353743) (lf 132506252353743)) (node (lf 140753663541456) (lf 6567707499954620760076) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 1515669) (lf 1080959579020197934) (lf 6936804531906789441586) (lf 1515669)) (node (lf 8120639529) (lf 8265105207707556298792) (lf 8120639529) (lf 8120639529)) (node (lf 103367511432038939215052822) (lf 105013293416468) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389501021) (lf 882782498684698636) (lf 8389501021) (lf 8389501021))) (node (node (lf 1826971) (lf 756690501989793808) (lf 945857082723811384) (lf 1826971)) (node (lf 1663171) (lf 8264979110216524578862) (lf 1663171) (lf 1663171)) (node (lf 105181121531399715726983196) (lf 122606955724842) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 3490077) (lf 7305739396888977145876) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1155205) (lf 3244381) (lf 6936804524210208047140) (lf 1155205)) (node (lf 8633913991695749628042) (lf 1117009263874179088) (lf 945866979670638666) (lf 8633913991695749628042)) (node (lf 7315628045) (lf 8855392031758801862734) (lf 7315628045) (lf 7315628045)) (node (lf 16577781927) (lf 1004417079669555274) (lf 16577781927) (lf 16577781927))) (node (node (lf 13892706439) (lf 123158389325840) (lf 7231970444888118886438) (lf 13892706439)) (node (lf 1089971177395601554) (lf 8265105201110486532124) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 133605092925651) (lf 882810539720867852) (lf 133605092925651) (lf 133605092925651)) (node (lf 1126035163082014898) (lf 7231862344203410636812) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 8043618171440365453450) (lf 954873085252239432) (lf 882803389405626418) (lf 8043618171440365453450)) (node (lf 138001394393267) (lf 7379481350381815316524) (lf 138001394393267) (lf 138001394393267)) (node (lf 66526963769429) (lf 891802892548751396) (lf 66526963769429) (lf 66526963769429)) (node (lf 1007727) (lf 8117504218126684389388) (lf 1007727) (lf 1007727))) (node (node (lf 1843361) (lf 900812289282998288) (lf 882808888305942588) (lf 1843361)) (node (lf 47834057990151) (lf 8265096203806836424750) (lf 47834057990151) (lf 47834057990151)) (node (lf 1135030266232471708) (lf 105015306715186) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 3424553) (lf 846758101054357524) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1630343) (lf 3228009) (lf 846766897147379748) (lf 1630343)) (node (lf 7315365933) (lf 1135043453861691408) (lf 7248609368) (lf 7315365933)) (node (lf 131405666967695) (lf 8043744303011894837332) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315742763) (lf 122609505861712) (lf 7315742763) (lf 7315742763))) (node (node (lf 14161207443) (lf 1080971123422527516) (lf 909818391173873702) (lf 14161207443)) (node (lf 4093943829) (lf 9150359772062875484200) (lf 4093943829) (lf 4093943829)) (node (lf 5973385299) (lf 76972794044428) (lf 5973385299) (lf 5973385299)) (node (lf 16577781943) (lf 6936741460621285212172) (lf 16577781943) (lf 16577781943))) (node (node (lf 121506572230797) (lf 1080977171206242382) (lf 97863783481394) (lf 121506572230797)) (node (lf 8389107771) (lf 8855337969871575646252) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439179) (lf 90166933577764) (lf 121510733439179) (lf 121510733439179)) (node (lf 1827007) (lf 7305649324896429572116) (lf 1827007) (lf 1827007))) (node (node (lf 774711505958748292) (lf 1008900880973791248) (lf 936852083834486844) (lf 774711505958748292)) (node (lf 44535120453701) (lf 9298276001523035996206) (lf 44535120453701) (lf 44535120453701)) (node (lf 106390194929471083827036192) (lf 1004410481660166204) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3522875) (lf 909808495569223700) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597722763) (lf 3506553) (lf 7748542328248197529636) (lf 9597722763)) (node (lf 1433647) (lf 7600833263271384809500) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 9150566962934502342742) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 122610311200856) (lf 16175194347) (lf 16175194347))) (node (node (lf 3691175943) (lf 954870334929666092) (lf 828755797172748330) (lf 3691175943)) (node (lf 135802102669479) (lf 8855274917277769089064) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510330785989) (lf 882786897200971796) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056315) (lf 8117396131735627300876) (lf 2056315) (lf 2056315))) (node (node (lf 270363) (lf 1080981571400237142) (lf 882806689282687032) (lf 270363)) (node (lf 138551150198956) (lf 8855446056262632734764) (lf 138551150198956) (lf 138551150198956)) (node (lf 53332555816989) (lf 1004418176765280294) (lf 53332555816989) (lf 53332555816989)) (node (lf 17248952545) (lf 747678909252026388) (lf 17248952545) (lf 17248952545))) (node (node (lf 8486285992611741450374) (lf 900819985864507408) (lf 909834882774548548) (lf 8486285992611741450374)) (node (lf 114362699792580) (lf 9150566947541339553850) (lf 114362699792580) (lf 114362699792580)) (node (lf 1876163) (lf 936856487451033668) (lf 1876163) (lf 1876163)) (node (lf 3260743) (lf 81371109064724) (lf 3260743) (lf 3260743)))))) (node (node (node (node (node (lf 286725) (lf 3244363) (lf 7305658340891777351716) (lf 286725)) (node (lf 31338833174565) (lf 1135007169977434128) (lf 936856480538820676) (lf 31338833174565)) (node (lf 129207314800843) (lf 7896134315027861192776) (lf 129207314800843) (lf 129207314800843)) (node (lf 1892515) (lf 1004418178778546244) (lf 1892515) (lf 1892515))) (node (node (lf 13624270987) (lf 3539325) (lf 7748569349845961801764) (lf 13624270987)) (node (lf 855780147877691534) (lf 8855211860285916020764) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5436416017) (lf 9150666042126304673878) (lf 5436416017) (lf 5436416017)) (node (lf 16040943791) (lf 7248535640) (lf 16040943791) (lf 16040943791))) (node (node (lf 1761431) (lf 1080971124496269356) (lf 7674728333653995716650) (lf 1761431)) (node (lf 9076653869361651826838) (lf 8855337967672552390696) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990909030104334484) (lf 1004413777510744084) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16980599027) (lf 7453331359479384997900) (lf 16980599027) (lf 16980599027))) (node (node (lf 778267) (lf 1008926174237950042) (lf 891813888537444408) (lf 778267)) (node (lf 1564859) (lf 9298276000423524368428) (lf 1564859) (lf 1564859)) (node (lf 68725718605853) (lf 122606687420454) (lf 68725718605853) (lf 68725718605853)) (node (lf 3285391) (lf 7231925398996240449556) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 3424599) (lf 6789203550022498926628) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 954876376337989648) (lf 909835983628353606) (lf 90068884478223274941366282)) (node (lf 6241738765) (lf 8855419050058031251528) (lf 6241738765) (lf 6241738765)) (node (lf 827429) (lf 1004418178912763974) (lf 827429) (lf 827429))) (node (node (lf 774704907278172292) (lf 102265520603152) (lf 765703203366191142) (lf 774704907278172292)) (node (lf 7583637521) (lf 8265042150715703230492) (lf 7583637521) (lf 7583637521)) (node (lf 131956429430990) (lf 738667311078342668) (lf 131956429430990) (lf 131956429430990)) (node (lf 17181843664) (lf 7453151215494289850380) (lf 17181843664) (lf 17181843664))) (node (node (lf 6107144219) (lf 954870335600754742) (lf 828760195219259442) (lf 6107144219)) (node (lf 136351858475176) (lf 8855419032465845207080) (lf 136351858475176) (lf 136351858475176)) (node (lf 999917328870719638) (lf 860278799299035172) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141304224522429) (lf 7674737324360576057356) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1826959) (lf 900805692213133328) (lf 101162318233656) (lf 1826959)) (node (lf 125908377215173) (lf 8265042160611307880494) (lf 125908377215173) (lf 125908377215173)) (node (lf 121510733455517) (lf 860290894866645042) (lf 121510733455517) (lf 121510733455517)) (node (lf 3490079) (lf 8117396136133673811988) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074117765) (lf 3473761) (lf 7748461263454904713252) (lf 11074117765)) (node (lf 7315234859) (lf 1117010363385823248) (lf 990902975944425546) (lf 7315234859)) (node (lf 61028197556295) (lf 9150548944137946316878) (lf 61028197556295) (lf 61028197556295)) (node (lf 66528037642281) (lf 990902975072010314) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5436088337) (lf 837759151358033948) (lf 7305793449980110340134) (lf 5436088337)) (node (lf 466995) (lf 9150593952646429409308) (lf 466995) (lf 466995)) (node (lf 120410953375891) (lf 909804096918732812) (lf 120410953375891) (lf 120410953375891)) (node (lf 13724936103172049240148) (lf 738667310608580620) (lf 13724936103172049240148) (lf 13724936103172049240148))) (node (node (lf 51131384569869) (lf 1008916278633300040) (lf 8117459203021131530290) (lf 51131384569869)) (node (lf 138001260109979) (lf 8855220876281263800364) (lf 138001260109979) (lf 138001260109979)) (node (lf 12691900407449987498068) (lf 936838888822538276) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 2105567) (lf 990868890010189836) (lf 2105567) (lf 2105567))) (node (node (lf 1351843) (lf 1008898681950502928) (lf 891816087292264508) (lf 1351843)) (node (lf 118211393167559) (lf 8855401021365870575662) (lf 118211393167559) (lf 118211393167559)) (node (lf 778319) (lf 1004411580903374904) (lf 778319) (lf 778319)) (node (lf 3244337) (lf 882786896731209748) (lf 3244337) (lf 3244337)))) (node (node (node (lf 13356032135) (lf 3195245) (lf 882795692824231972) (lf 13356032135)) (node (lf 59927477723149) (lf 7379454319987958022172) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297806) (lf 8265123246295321624660) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16846250155) (lf 114356457824336) (lf 16846250155) (lf 16846250155))) (node (node (lf 1220629) (lf 900827139132686376) (lf 91266445148198) (lf 1220629)) (node (lf 1499191) (lf 7895990182247599030312) (lf 1499191) (lf 1499191)) (node (lf 46734814781461) (lf 1004392886789505044) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121032761) (lf 6936777489418304241676) (lf 8121032761) (lf 8121032761))) (node (node (lf 121506840682637) (lf 1008922871206674467) (lf 846777890921480248) (lf 121506840682637)) (node (lf 499741) (lf 8855364991469339918380) (lf 499741) (lf 499741)) (node (lf 138003407855819) (lf 860285396503117862) (lf 138003407855819) (lf 138003407855819)) (node (lf 8658034801) (lf 8117306064141126238228) (lf 8658034801) (lf 8658034801))) (node (node (lf 1368103) (lf 837765192095219728) (lf 990895279094595644) (lf 1368103)) (node (lf 57730333745223) (lf 9150539923744552026166) (lf 57730333745223) (lf 57730333745223)) (node (lf 1153045214564941984) (lf 103360469073980) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3506497) (lf 936830093333495828) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 286739) (lf 3440975) (lf 747687704002871332) (lf 286739)) (node (lf 57728185999399) (lf 1008908577555300368) (lf 945863679793578052) (lf 57728185999399)) (node (lf 981897982089117834) (lf 9150512912042392404040) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1990851) (lf 990899676537126980) (lf 1990851) (lf 1990851))) (node (node (lf 7453250302387237781643) (lf 3441023) (lf 936838889694953508) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 6862972507520915324956) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62128917192777) (lf 9150593986731289870426) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855513644349823500462) (lf 120953527591004) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 14429642887) (lf 927837191689322542) (lf 7674755355251759988778) (lf 14429642887)) (node (lf 3825655849) (lf 8855364989270316662824) (lf 3825655849) (lf 3825655849)) (node (lf 120960574849172) (lf 945837291984273428) (lf 120960574849172) (lf 120960574849172)) (node (lf 16846315739) (lf 8117414146134136815628) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319063) (lf 1117012567442522202) (lf 909828286778523704) (lf 1319063)) (node (lf 1441222253529727008) (lf 8264961095818015064110) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 8389402717) (lf 1004403883382341674) (lf 8389402717) (lf 8389402717)) (node (lf 3457297) (lf 7748434233061047418900) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1089541) (lf 3211609) (lf 7453286336677250744356) (lf 1089541)) (node (lf 129204361732267) (lf 1080977167783411728) (lf 108858631192646) (lf 129204361732267)) (node (lf 5436383245) (lf 9298167929425630068808) (lf 5436383245) (lf 5436383245)) (node (lf 1892455) (lf 990900776048754758) (lf 1892455) (lf 1892455))) (node (node (lf 5301739535) (lf 113262784528400) (lf 7305739406784581795878) (lf 5301739535)) (node (lf 3959873587) (lf 7822347314543632957468) (lf 3959873587) (lf 3959873587)) (node (lf 50033618231379) (lf 765688908842614796) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896979) (lf 666609717644263436) (lf 7986896979) (lf 7986896979))) (node (node (lf 12550643867) (lf 900827140340645946) (lf 8117414167024857743410) (lf 12550643867)) (node (lf 67623924949035) (lf 9150593959243499175976) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332287348821) (lf 1004400584444756004) (lf 53332287348821) (lf 53332287348821)) (node (lf 1153060609606779068) (lf 7674755338759085572108) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 270365) (lf 1008892084880637968) (lf 7305793462074738245692) (lf 270365)) (node (lf 1026930679425286276) (lf 7822347324439237607470) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 139103322218653) (lf 1004410480989077554) (lf 139103322218653) (lf 139103322218653)) (node (lf 3227941) (lf 7305757411287486660628) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221798021) (lf 3162467) (lf 828752498637864996) (lf 13221798021)) (node (lf 33538124898317) (lf 1117012562409111568) (lf 990906274210873424) (lf 33538124898317)) (node (lf 100949364644900102929465358) (lf 9298140911126400680014) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 108807751488355205487820840) (lf 122609103339594) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 5570207763) (lf 927831143905607708) (lf 882796792335859750) (lf 5570207763)) (node (lf 3422855189) (lf 6420241649148895789096) (lf 3422855189) (lf 3422855189)) (node (lf 8043744303020015894674) (lf 1004418175020449804) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16712130803) (lf 6789149493632830849036) (lf 16712130803) (lf 16712130803))) (node (node (lf 85837127663781805736280076) (lf 1135017068199903304) (lf 936846584934170674) (lf 85837127663781805736280076)) (node (lf 9224227824150620029082) (lf 9150404810258172526636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 51133398278219) (lf 1004418176631062564) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056415) (lf 990868891083964428) (lf 2056415) (lf 2056415))) (node (node (lf 1351717) (lf 783720896249823248) (lf 909830484728037436) (lf 1351717)) (node (lf 127008023109831) (lf 8855419035764380090414) (lf 127008023109831) (lf 127008023109831)) (node (lf 1827023) (lf 122607895248952) (lf 1827023) (lf 1827023)) (node (lf 3424567) (lf 891794095985967124) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1646725) (lf 3482023) (lf 7453376408669798318116) (lf 1646725)) (node (lf 103915460010125) (lf 8855193845887406506012) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465225) (lf 9150593983432754987092) (lf 5436465225) (lf 5436465225)) (node (lf 8389533805) (lf 1004423677276291154) (lf 8389533805) (lf 8389533805))) (node (node (lf 14295408787) (lf 1080956280485314600) (lf 91266713714726) (lf 14295408787)) (node (lf 11437233557518980268054) (lf 9297942731852075089960) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 51133264076821) (lf 1004396185324437524) (lf 51133264076821) (lf 51133264076821)) (node (lf 113643749955258445145505848) (lf 801717706465624076) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 121508719730837) (lf 1117009268907638868) (lf 7305793459875714990136) (lf 121508719730837)) (node (lf 8389107741) (lf 9298113870836938735660) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029675162) (lf 860290894061338662) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056881) (lf 6789149498030877360148) (lf 1056881) (lf 1056881))) (node (node (lf 96218610196615) (lf 963865983540641808) (lf 7674737355146901635140) (lf 96218610196615)) (node (lf 57730333810761) (lf 9150666024534118629430) (lf 57730333810761) (lf 57730333810761)) (node (lf 876645) (lf 122608163848252) (lf 876645) (lf 876645)) (node (lf 3195205) (lf 945837292588253204) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1204357) (lf 3244369) (lf 6567806592340562624548) (lf 1204357)) (node (lf 7046897705) (lf 927851479636181008) (lf 990899676335767620) (lf 7046897705)) (node (lf 5436432453) (lf 9150539933640156676168) (lf 5436432453) (lf 5436432453)) (node (lf 7315726437) (lf 122608700686404) (lf 7315726437) (lf 7315726437))) (node (node (lf 3020136461) (lf 89620666875920) (lf 945846088949710884) (lf 3020136461)) (node (lf 385041) (lf 7896026204447548293148) (lf 385041) (lf 385041)) (node (lf 101553901350691461298454544) (lf 9150666047623862812768) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7584194641) (lf 14966161512) (lf 7584194641) (lf 7584194641))) (node (node (lf 1515671) (lf 981880387217866798) (lf 936842188229836842) (lf 1515671)) (node (lf 466985) (lf 8855392010868080934952) (lf 466985) (lf 466985)) (node (lf 65426915254343) (lf 122605479329812) (lf 65426915254343) (lf 65426915254343)) (node (lf 16846119099) (lf 7453367388276404027404) (lf 16846119099) (lf 16846119099))) (node (node (lf 1269911) (lf 1117015865977405536) (lf 8117504242315940200504) (lf 1269911)) (node (lf 680003) (lf 7379535394676855488558) (lf 680003) (lf 680003)) (node (lf 6241820701) (lf 1004410480452206634) (lf 6241820701) (lf 6241820701)) (node (lf 3375389) (lf 801722104780570644) (lf 3375389) (lf 3375389)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 8117369123332002562084) (lf 2483200005)) (node (lf 6862972516324592599178) (lf 981901273039798288) (lf 936859780147445834) (lf 6862972516324592599178)) (node (lf 7315628101) (lf 7896161339924160348238) (lf 7315628101) (lf 7315628101)) (node (lf 16040911047) (lf 108858899685446) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222795) (lf 117660831105040) (lf 8117396146029278461990) (lf 11745222795)) (node (lf 133603213598867) (lf 8855392004271011168284) (lf 133603213598867) (lf 133603213598867)) (node (lf 102158438002440724053245970) (lf 1004403881369075724) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315731) (lf 6567779557548658819084) (lf 16846315731) (lf 16846315731))) (node (node (lf 12550627467) (lf 1080966176089964602) (lf 7453367409167124955186) (lf 12550627467)) (node (lf 11585104750433446215706) (lf 9298275998224501112872) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 66526963769431) (lf 882810541331480612) (lf 66526963769431) (lf 66526963769431)) (node (lf 1056887) (lf 909804097522712588) (lf 1056887) (lf 1056887))) (node (node (lf 794657) (lf 774711497837576208) (lf 882808886963765308) (lf 794657)) (node (lf 47834058006599) (lf 9150512897748741242926) (lf 47834058006599) (lf 47834058006599)) (node (lf 9298167940976811344028) (lf 990896933328093234) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 3162407) (lf 846758099712180244) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1171591) (lf 3342691) (lf 846766895805202468) (lf 1171591)) (node (lf 3020201997) (lf 1135030259721961488) (lf 115455969394770) (lf 3020201997)) (node (lf 114912858300559) (lf 9150666037728258162766) (lf 114912858300559) (lf 114912858300559)) (node (lf 108807751488355205353373736) (lf 1004418179583852624) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 12013707411) (lf 981874339434151964) (lf 891803991590617126) (lf 12013707411)) (node (lf 3825508373) (lf 7600833269868454576168) (lf 3825508373) (lf 3825508373)) (node (lf 1744981) (lf 990868890211549196) (lf 1744981) (lf 1744981)) (node (lf 16577880279) (lf 747674509863337996) (lf 16577880279) (lf 16577880279))) (node (node (lf 103914386186389) (lf 981897979403911246) (lf 8117513246216660074546) (lf 103914386186389)) (node (lf 499771) (lf 7822320301741961707564) (lf 499771) (lf 499771)) (node (lf 104575551798932480008470554) (lf 990882084351082532) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 2023615) (lf 6789140490831622602772) (lf 2023615) (lf 2023615))) (node (node (lf 125905692598437) (lf 954857684640038928) (lf 936852082492309564) (lf 125905692598437)) (node (lf 8486466154191170060422) (lf 9298167915131978907694) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 106389051217826615441096736) (lf 122607895412792) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3391803) (lf 7748542319452104507412) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1138699) (lf 3252619) (lf 891802893152731172) (lf 1138699)) (node (lf 103365704237196) (lf 6715389547731715719196) (lf 103365704237196) (lf 103365704237196)) (node (lf 53331750412361) (lf 9298276022413756923988) (lf 53331750412361) (lf 53331750412361)) (node (lf 1957999) (lf 122609640243282) (lf 1957999) (lf 1957999))) (node (node (lf 14295408773) (lf 900814494413422636) (lf 7231952432688632627242) (lf 14295408773)) (node (lf 101717107957911) (lf 8855256902879259574312) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241820741) (lf 860290892853379092) (lf 6241820741) (lf 6241820741)) (node (lf 16712122552) (lf 7453313345080875483148) (lf 16712122552) (lf 16712122552))) (node (node (lf 8117414157133615939732) (lf 1008923975214694486) (lf 882806687940509752) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 9150548925446248644652) (lf 139100906021021) (lf 139100906021021)) (node (lf 53332555817045) (lf 1004411579695415334) (lf 53332555817045) (lf 53332555817045)) (node (lf 17249050849) (lf 7674593213570546450452) (lf 17249050849) (lf 17249050849))) (node (node (lf 100617059360903) (lf 1116988373152940048) (lf 891820485607211076) (lf 100617059360903)) (node (lf 13490512069) (lf 8043744288718243676218) (lf 13490512069) (lf 13490512069)) (node (lf 1892581) (lf 909834889686761540) (lf 1892581) (lf 1892581)) (node (lf 3342661) (lf 81371108933652) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1204359) (lf 3277139) (lf 7674611236765148987428) (lf 1204359)) (node (lf 12416524455) (lf 1008916274136809488) (lf 990899677409542212) (lf 12416524455)) (node (lf 6241738821) (lf 8855401035659521736776) (lf 6241738821) (lf 6241738821)) (node (lf 893029) (lf 909835982755938374) (lf 893029) (lf 893029))) (node (node (lf 774704907278172292) (lf 107213926793232) (lf 990882085223497764) (lf 774704907278172292)) (node (lf 368657) (lf 9150422815860589019164) (lf 368657) (lf 368657)) (node (lf 132506252353737) (lf 860268902083624972) (lf 132506252353737) (lf 132506252353737)) (node (lf 17181843694) (lf 6789068428839538032652) (lf 17181843694) (lf 17181843694))) (node (node (lf 1515681) (lf 1080971124630487086) (lf 7231952437086679138354) (lf 1515681)) (node (lf 12416639145) (lf 8855401018067335692328) (lf 12416639145) (lf 12416639145)) (node (lf 135804116164807) (lf 81370840555540) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389500989) (lf 8117450174931155845132) (lf 8389500989) (lf 8389500989))) (node (node (lf 1237135) (lf 774704900767711248) (lf 8117513249515194957880) (lf 1237135)) (node (lf 1728707) (lf 8855274920576303972398) (lf 1728707) (lf 1728707)) (node (lf 123709890978005) (lf 1004423674591936554) (lf 123709890978005) (lf 123709890978005)) (node (lf 3522845) (lf 7453313349478921994260) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1220741) (lf 3318163) (lf 7231952429390097743908) (lf 1220741)) (node (lf 1417261) (lf 1135023662652096528) (lf 990902974870650954) (lf 1417261)) (node (lf 12249052440094292082700) (lf 9150539936938691559502) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 15503777959) (lf 1004418179181199434) (lf 15503777959) (lf 15503777959))) (node (node (lf 13892968591) (lf 131952334995472) (lf 7674692302657953431590) (lf 13892968591)) (node (lf 1089973376418857106) (lf 8855401011470265925660) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 118211795902611) (lf 882782499154460684) (lf 118211795902611) (lf 118211795902611)) (node (lf 8389599317) (lf 7305649320498383061004) (lf 8389599317) (lf 8389599317))) (node (node (lf 1286173) (lf 963880277192015907) (lf 8117450195821876772914) (lf 1286173)) (node (lf 103916399583387) (lf 7600842279266732589100) (lf 103916399583387) (lf 103916399583387)) (node (lf 66526426865737) (lf 1004411579561197604) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093889000144529899614) (lf 936825695286984716) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 303139) (lf 927833887449874448) (lf 7453376421863937851452) (lf 303139)) (node (lf 98531217821735768226848834) (lf 8855392014166615818286) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1826911) (lf 122607492759602) (lf 1826911) (lf 1826911)) (node (lf 3162411) (lf 7305793440084505690132) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11208351879) (lf 3260777) (lf 7305793448880598712356) (lf 11208351879)) (node (lf 7315234829) (lf 6346436651858344083484) (lf 120953527664732) (lf 7315234829)) (node (lf 131405532717255) (lf 8265105231896812109908) (lf 131405532717255) (lf 131405532717255)) (node (lf 7181262891) (lf 990906273606893648) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013756563) (lf 1116982328255512604) (lf 909818391442309158) (lf 12013756563)) (node (lf 499749) (lf 9297933724652820332584) (lf 499749) (lf 499749)) (node (lf 48933972369429) (lf 122604942589964) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577650871) (lf 7231889365801174908940) (lf 16577650871) (lf 16577650871))) (node (node (lf 121508719730843) (lf 1080977173353726030) (lf 7231970454783723536440) (lf 121508719730843)) (node (lf 4094124061) (lf 9150485875051465343020) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139091) (lf 105014367191076) (lf 138003542139091) (lf 138003542139091)) (node (lf 9445859000902036996286) (lf 7453223277486374420500) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1026915284316102818) (lf 1080958476085461008) (lf 945859281747066940) (lf 1026915284316102818)) (node (lf 48933166964805) (lf 9150422830154240180278) (lf 48933166964805) (lf 48933166964805)) (node (lf 141302345474257) (lf 1004411581171810364) (lf 141302345474257) (lf 141302345474257)) (node (lf 3350935) (lf 909808495837659156) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10403029131) (lf 3187075) (lf 909817290588504100) (lf 10403029131)) (node (lf 3154468903) (lf 7822194192156302082076) (lf 3154468903) (lf 3154468903)) (node (lf 53331750412305) (lf 9298140915524447191126) (lf 53331750412305) (lf 53331750412305)) (node (lf 16175194343) (lf 12818645080) (lf 16175194343) (lf 16175194343))) (node (node (lf 5838921751) (lf 1008900885470511148) (lf 7674692304856976687146) (lf 5838921751)) (node (lf 100617327796375) (lf 9150422822457658785832) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510330785941) (lf 1004410478975811604) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389615707) (lf 828739304229896204) (lf 8389615707) (lf 8389615707))) (node (node (lf 270351) (lf 1117010363385823267) (lf 7453376419664914595896) (lf 270351)) (node (lf 138551150198940) (lf 9150593961442522431532) (lf 138551150198940) (lf 138551150198940)) (node (lf 6241869909) (lf 122606687289382) (lf 6241869909) (lf 6241869909)) (node (lf 1157563659344281824) (lf 6936741465019331723284) (lf 1157563659344281824) (lf 1157563659344281824))) (node (node (lf 8486322021408760414342) (lf 954863182198259728) (lf 8117477227315245695044) (lf 8486322021408760414342)) (node (lf 1663051) (lf 9298140900131284402234) (lf 1663051) (lf 1663051)) (node (lf 1876131) (lf 936856481008582724) (lf 1876131) (lf 1876131)) (node (lf 3293511) (lf 6567788577942053109796) (lf 3293511) (lf 3293511)))))) (node (node (node (node (node (lf 548869) (lf 3375437) (lf 7453232293481722200100) (lf 548869)) (node (lf 57727112241189) (lf 900822184887795728) (lf 8117504248913009967172) (lf 57727112241189)) (node (lf 120410416439435) (lf 8043708267617806041160) (lf 120410416439435) (lf 120410416439435)) (node (lf 1990891) (lf 107758515585092) (lf 1990891) (lf 1990891))) (node (node (lf 11476885643) (lf 3359103) (lf 936838888352776228) (lf 11476885643)) (node (lf 1071961176664260774) (lf 9150359765465805717532) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7584096337) (lf 9298239994716249522262) (lf 7584096337) (lf 7584096337)) (node (lf 16040911055) (lf 14966161496) (lf 16040911055) (lf 16040911055))) (node (node (lf 12282159251) (lf 1116987276527599660) (lf 882798992432857130) (lf 12282159251)) (node (lf 9076653868811560468630) (lf 9150485872852442087464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120960574963860) (lf 936830092729516052) (lf 120960574963860) (lf 120960574963860)) (node (lf 16980599019) (lf 7674692288364302270476) (lf 16980599019) (lf 16980599019))) (node (node (lf 778263) (lf 1008926176385433690) (lf 7674755362948341383224) (lf 778263)) (node (lf 1564855) (lf 6863008546213539004462) (lf 1564855) (lf 1564855)) (node (lf 6510321749) (lf 105014501408806) (lf 6510321749) (lf 6510321749)) (node (lf 3318163) (lf 7305712375291212873748) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335443) (lf 3473751) (lf 6936777502612443775012) (lf 1335443)) (node (lf 90068884532266470469812234) (lf 963883575726948368) (lf 936857580050448454) (lf 90068884532266470469812234)) (node (lf 7315480589) (lf 9150566955237920948296) (lf 7315480589) (lf 7315480589)) (node (lf 6778560549) (lf 108864469663814) (lf 6778560549) (lf 6778560549))) (node (node (lf 94568470126724) (lf 109962102112272) (lf 7231925408891845099558) (lf 94568470126724)) (node (lf 925713) (lf 8855337961075482624028) (lf 925713) (lf 925713)) (node (lf 1080987069898670280) (lf 1004392886252634124) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 1990771) (lf 7674512144379207122956) (lf 1990771) (lf 1990771))) (node (node (lf 6107389979) (lf 963877534855512118) (lf 7231970451485188653106) (lf 6107389979)) (node (lf 1531963) (lf 9150566937645734903848) (lf 1531963) (lf 1531963)) (node (lf 1108007568553951382) (lf 1004393987374891044) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140754468946140) (lf 891789697939456012) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 8191210140627507527822) (lf 927827290380009488) (lf 990893080071340088) (lf 8191210140627507527822)) (node (lf 117111478853765) (lf 8855337970971087274030) (lf 117111478853765) (lf 117111478853765)) (node (lf 139103053766813) (lf 1004406082942500914) (lf 139103053766813) (lf 139103053766813)) (node (lf 3522847) (lf 828743702276407316) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 828752497295687716) (lf 13221601413)) (node (lf 33538124898341) (lf 1135024762163740688) (lf 111057923014730) (lf 33538124898341)) (node (lf 43435743043599) (lf 9298122896727891165262) (lf 43435743043599) (lf 43435743043599)) (node (lf 62129453998121) (lf 1004423676739420234) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10035389081661512728588) (lf 878304192388087836) (lf 7453367402570055188518) (lf 10035389081661512728588)) (node (lf 4094058533) (lf 9298167905236374257692) (lf 4094058533) (lf 4094058533)) (node (lf 133605092909203) (lf 1004413776973873164) (lf 133605092909203) (lf 133605092909203)) (node (lf 8121147479) (lf 8117306059743079727116) (lf 8121147479) (lf 8121147479))) (node (node (lf 85835946946058649289785356) (lf 1008916280780783688) (lf 7674755359649806499890) (lf 85835946946058649289785356)) (node (lf 138001260044443) (lf 9150368781461153497132) (lf 138001260044443) (lf 138001260044443)) (node (lf 12691900403601495457864) (lf 1004417077119418404) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 2105535) (lf 76972793987084) (lf 2105535) (lf 2105535))) (node (node (lf 1368227) (lf 1080956277062172688) (lf 891816087560699964) (lf 1368227)) (node (lf 127007486189767) (lf 9150548926545760272430) (lf 127007486189767) (lf 127007486189767)) (node (lf 1843423) (lf 1004413779926663224) (lf 1843423) (lf 1843423)) (node (lf 3424565) (lf 8117450179329202356244) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1384583) (lf 3244397) (lf 8117450188125295378468) (lf 1384583)) (node (lf 103915460059301) (lf 7822176177757792567324) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125265038) (lf 8855419056655101018196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15772246187) (lf 122609506025552) (lf 15772246187) (lf 15772246187))) (node (node (lf 5704491029) (lf 954870334661230632) (lf 91266713583654) (lf 5704491029)) (node (lf 31339772796967) (lf 8264925063722461151272) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933397) (lf 860278798225293332) (lf 5704933397) (lf 5704933397)) (node (lf 8120901689) (lf 7231925394598193938444) (lf 8120901689) (lf 8120901689))) (node (node (lf 121508719763613) (lf 1008922875703066708) (lf 8117414170323392626744) (lf 121508719763613)) (node (lf 1024061) (lf 8265096202707324796972) (lf 1024061) (lf 1024061)) (node (lf 120410684874907) (lf 1004400584578973734) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034785) (lf 738671709728833556) (lf 8658034785) (lf 8658034785))) (node (node (lf 88859811120685952419553314) (lf 900815587817930768) (lf 990895279363031100) (lf 88859811120685952419553314)) (node (lf 48933703852101) (lf 9150548930943806783542) (lf 48933703852101) (lf 48933703852101)) (node (lf 9445746397716005126304) (lf 990896933999181884) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3522881) (lf 936830093601931284) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457359) (lf 8117315080136474017828) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1080966172666970128) (lf 8117513256112264724548) (lf 3825541157)) (node (lf 1053955576127045770) (lf 7896161336625625464904) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1990819) (lf 1004423676336767044) (lf 1990819) (lf 1990819))) (node (node (lf 1155085) (lf 3473791) (lf 945846087607533604) (lf 1155085)) (node (lf 385069) (lf 7895990175650529263644) (lf 385069) (lf 385069)) (node (lf 53331750363153) (lf 9298167939321234718810) (lf 53331750363153) (lf 53331750363153)) (node (lf 1974385) (lf 122610311331932) (lf 1974385) (lf 1974385))) (node (node (lf 14429905047) (lf 954858789453594670) (lf 909820590465564714) (lf 14429905047)) (node (lf 8120639543) (lf 9150512894450206359592) (lf 8120639543) (lf 8120639543)) (node (lf 1761367) (lf 1004418175557320724) (lf 1761367) (lf 1761367)) (node (lf 16846315707) (lf 846753702739410956) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319055) (lf 1135026965952036954) (lf 909828287046959160) (lf 1319055)) (node (lf 565315) (lf 8855256906177794457646) (lf 565315) (lf 565315)) (node (lf 6510321693) (lf 1004406082405629994) (lf 6510321693) (lf 6510321693)) (node (lf 3490065) (lf 801722103438393364) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 7674647265562168016932) (lf 1409392645)) (node (lf 102815948431499) (lf 1117005965339246608) (lf 108858899759174) (lf 102815948431499)) (node (lf 7315628113) (lf 9150666034429723279432) (lf 7315628113) (lf 7315628113)) (node (lf 7047274567) (lf 1004423676470984774) (lf 7047274567) (lf 7047274567))) (node (node (lf 5301723147) (lf 116559171977232) (lf 7453313359374526644262) (lf 5301723147)) (node (lf 102816619585683) (lf 7896134290838605381660) (lf 102816619585683) (lf 102816619585683)) (node (lf 50033618214931) (lf 1004396184787566604) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 666609717912698892) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698127515) (lf 954870335869190202) (lf 846774593460338738) (lf 14698127515)) (node (lf 11584825526706189451290) (lf 9298167911833444024360) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 48934106603593) (lf 860288694903832612) (lf 48934106603593) (lf 48934106603593)) (node (lf 139104999932092) (lf 7748542315054057996300) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 6509830173) (lf 1080949679992307728) (lf 7453367414664683094076) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 7896134300734210031662) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 139103053717661) (lf 891817741525762098) (lf 139103053717661) (lf 139103053717661)) (node (lf 3260709) (lf 7453331363877431509012) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1105927) (lf 3195235) (lf 7231970443788607258660) (lf 1105927)) (node (lf 59927477723179) (lf 1135026961187029008) (lf 990906274479308880) (lf 59927477723179)) (node (lf 100949364644900102929432590) (lf 8855446074954330406990) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 108807456308923179341512744) (lf 111057922941002) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5570453523) (lf 927848736091652124) (lf 882796793409601574) (lf 5570453523)) (node (lf 417829) (lf 6715389554328785485864) (lf 417829) (lf 417829)) (node (lf 8929188018558074372242) (lf 105012756414476) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16712130791) (lf 7231871351402665394188) (lf 16712130791) (lf 16712130791))) (node (node (lf 85837127663780156267462668) (lf 1135017070347386952) (lf 8117504239017405317170) (lf 85837127663780156267462668)) (node (lf 9224227824150619963546) (lf 8855274919476792344620) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 67626206978123) (lf 105014367027236) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056383) (lf 76973062553612) (lf 2056383) (lf 2056383))) (node (node (lf 3020234789) (lf 819749693805658128) (lf 8117477222917199183932) (lf 3020234789)) (node (lf 8486466157489772093634) (lf 9298140893534214635566) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1843297) (lf 1004423675531460664) (lf 1843297) (lf 1843297)) (node (lf 3506487) (lf 8117459186528457113620) (lf 3506487) (lf 3506487)))) (node (node (node (lf 13490266245) (lf 3506545) (lf 7674737337554715590692) (lf 13490266245)) (node (lf 846771849111306380) (lf 9150341751067296202780) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510223439) (lf 9298167936022699835476) (lf 6510223439) (lf 6510223439)) (node (lf 7584194605) (lf 115455701016658) (lf 7584194605) (lf 7584194605))) (node (node (lf 117108525670547) (lf 1116985077504344104) (lf 7231925411090868355114) (lf 117108525670547)) (node (lf 11437512781245968695334) (lf 7379517376979811090472) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 5973385285) (lf 860285395295158292) (lf 5973385285) (lf 5973385285)) (node (lf 17181909238) (lf 801717706734059532) (lf 17181909238) (lf 17181909238))) (node (node (lf 121508719730829) (lf 1135023667417153620) (lf 7453367412465659838520) (lf 121508719730829)) (node (lf 8389107741) (lf 8043744281021662281772) (lf 8389107741) (lf 8389107741)) (node (lf 9224371956933029609626) (lf 882810541465698342) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056865) (lf 6936723450620822208532) (lf 1056865) (lf 1056865))) (node (node (lf 127005338443943) (lf 981880382318559248) (lf 891820484265033796) (lf 127005338443943)) (node (lf 12101532535098593321030) (lf 8855337977568157040698) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 876647) (lf 891820491177246788) (lf 876647) (lf 876647)) (node (lf 3227973) (lf 945837292856688660) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1335429) (lf 3162451) (lf 6789167521225479897124) (lf 1335429)) (node (lf 10920940896786378440740) (lf 954873077803057168) (lf 107759119564868) (lf 10920940896786378440740)) (node (lf 6241787979) (lf 9298113886230101524552) (lf 6241787979) (lf 6241787979)) (node (lf 860261) (lf 107764958199876) (lf 860261) (lf 860261))) (node (node (lf 80999653353768227677749252) (lf 107212852920336) (lf 90166933520420) (lf 80999653353768227677749252)) (node (lf 925743) (lf 9150404801462079504412) (lf 925743) (lf 925743)) (node (lf 123709085573321) (lf 9298240000213807661152) (lf 123709085573321) (lf 123709085573321)) (node (lf 7584161873) (lf 6051198665889813790732) (lf 7584161873) (lf 7584161873))) (node (node (lf 1319061) (lf 1008901984982138926) (lf 93465736839210) (lf 1319061)) (node (lf 991289) (lf 9150539916047970631720) (lf 991289) (lf 991289)) (node (lf 48934106488855) (lf 990873288258060308) (lf 48934106488855) (lf 48934106488855)) (node (lf 9298289549712696230074) (lf 7674728317161321299980) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1269903) (lf 1135030264486920288) (lf 936849884542795832) (lf 1269903)) (node (lf 1614019) (lf 7600896323561772761134) (lf 1614019) (lf 1614019)) (node (lf 68725718556701) (lf 936842187357421610) (lf 68725718556701) (lf 68725718556701)) (node (lf 3391773) (lf 6936804515414115024916) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 801730900605157412) (lf 4630683653)) (node (lf 8633859947400709554314) (lf 1008922871206674448) (lf 936859780415881290) (lf 8633859947400709554314)) (node (lf 6241689613) (lf 8043735292514105196622) (lf 6241689613) (lf 6241689613)) (node (lf 16040911015) (lf 122608834936902) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892706443) (lf 119857706909712) (lf 828753597881057318) (lf 13892706443)) (node (lf 837769598262853778) (lf 9298113862040845713436) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 102158438020455122562727954) (lf 846753702135431180) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315699) (lf 6789140486433576091660) (lf 16846315699) (lf 16846315699))) (node (node (lf 14698111115) (lf 927851485340483656) (lf 7674728338052042227762) (lf 14698111115)) (node (lf 103916399648939) (lf 6715398563727063498796) (lf 103916399648939) (lf 103916399648939)) (node (lf 66526426882121) (lf 882795693293994020) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056879) (lf 909804097791148044) (lf 1056879) (lf 1056879))) (node (node (lf 1319069) (lf 783718697226534928) (lf 8117450201319434911804) (lf 1319069)) (node (lf 56630151028807) (lf 9298086850338686091310) (lf 56630151028807) (lf 56630151028807)) (node (lf 1135030266232520860) (lf 1004423675128807474) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3211559) (lf 8117414150532183326740) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1237127) (lf 3178857) (lf 8117414159328276348964) (lf 1237127)) (node (lf 7315234853) (lf 1117024657037197328) (lf 115455969525842) (lf 7315234853)) (node (lf 131405666967751) (lf 9298239990318203011150) (lf 131405666967751) (lf 131405666967751)) (node (lf 1925227) (lf 114362027802704) (lf 1925227) (lf 1925227))) (node (node (lf 14161191059) (lf 981891931620196380) (lf 891803992664358950) (lf 14161191059)) (node (lf 466981) (lf 8264916056523206393896) (lf 466981) (lf 466981)) (node (lf 51133264076883) (lf 1004423672578670604) (lf 51133264076883) (lf 51133264076883)) (node (lf 16577880247) (lf 747674510937079820) (lf 16577880247) (lf 16577880247))) (node (node (lf 121506572230805) (lf 1008919577168183374) (lf 990889780731117618) (lf 121506572230805)) (node (lf 4094124077) (lf 7896107278036934131756) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 1004423674189283364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 6936714443421567451156) (lf 1958111) (lf 1958111))) (node (node (lf 125905424130181) (lf 963864884028997648) (lf 8117504244514963456060) (lf 125905424130181)) (node (lf 8486466157489704943750) (lf 9150666020136072118318) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 106390194929471084095537184) (lf 882810542942093372) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440955) (lf 909808494495481876) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2885787659) (lf 3424633) (lf 891802893421166628) (lf 2885787659)) (node (lf 846771849111306380) (lf 6862963500321660567580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434569) (lf 8265123247394833252438) (lf 62127843434569) (lf 62127843434569)) (node (lf 7584211023) (lf 120959097602136) (lf 7584211023) (lf 7584211023))) (node (node (lf 954848892909928580) (lf 900827139401121836) (lf 7674674290458467172394) (lf 954848892909928580)) (node (lf 135802102669491) (lf 9150404808059149271080) (lf 135802102669491) (lf 135802102669491)) (node (lf 6241820693) (lf 1004406080929234964) (lf 6241820693) (lf 6241820693)) (node (lf 140754200477880) (lf 7674674273965792755724) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 8117414155484147122316) (lf 1008923977362178134) (lf 8117450199120411656248) (lf 8117414155484147122316)) (node (lf 139100905906333) (lf 8855419034664868462636) (lf 139100905906333) (lf 139100905906333)) (node (lf 6510321755) (lf 1004413778718703654) (lf 6510321755) (lf 6510321755)) (node (lf 17249018097) (lf 747678907909849108) (lf 17249018097) (lf 17249018097))) (node (node (lf 127005875364007) (lf 1135002771930857488) (lf 7674755369545411149892) (lf 127005875364007)) (node (lf 14027399367) (lf 8265105217603160948794) (lf 14027399367) (lf 14027399367)) (node (lf 1925349) (lf 909834883244310596) (lf 1925349) (lf 1925349)) (node (lf 3162439) (lf 990873288862040084) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1335431) (lf 3293523) (lf 765702102512386084) (lf 1335431)) (node (lf 12416524453) (lf 1080973869248479248) (lf 107759388131396) (lf 12416524453)) (node (lf 7315480645) (lf 9150548940839411433544) (lf 7315480645) (lf 7315480645)) (node (lf 7315693637) (lf 1004413780866187334) (lf 7315693637) (lf 7315693637))) (node (node (lf 85771370446980) (lf 95668450738192) (lf 90167202086948) (lf 85771370446980)) (node (lf 925741) (lf 9297996768450533867548) (lf 925741) (lf 925741)) (node (lf 1080987069898670280) (lf 666609717040283660) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175186128) (lf 6936642381429482881036) (lf 16175186128) (lf 16175186128))) (node (node (lf 101165808402580) (lf 1116988376039227438) (lf 7305739413381651562546) (lf 101165808402580)) (node (lf 136901614297257) (lf 9150548923247225389096) (lf 136901614297257) (lf 136901614297257)) (node (lf 135804116164759) (lf 105013293449236) (lf 135804116164759) (lf 135804116164759)) (node (lf 8389369917) (lf 882782499758440460) (lf 8389369917) (lf 8389369917))) (node (node (lf 1564823) (lf 783712100156669968) (lf 945857084065988664) (lf 1564823)) (node (lf 1613893) (lf 9150422825756193669166) (lf 1613893) (lf 1613893)) (node (lf 139103322218715) (lf 105014769811498) (lf 139103322218715) (lf 139103322218715)) (node (lf 3359007) (lf 7674674278363839266836) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1351813) (lf 3375457) (lf 7305739405685070168100) (lf 1351813)) (node (lf 3020251173) (lf 981902372551442448) (lf 111057654448202) (lf 3020251173)) (node (lf 1695823) (lf 8043744299713359953998) (lf 1695823) (lf 1695823)) (node (lf 1108016365720617126) (lf 111063492919370) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 927837190347636870) (lf 131954482479120) (lf 846767995316830246) (lf 927837190347636870)) (node (lf 8929061901273685835922) (lf 9298122869240100470812) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 133605361361107) (lf 1004410478438940684) (lf 133605361361107) (lf 133605361361107)) (node (lf 1024121) (lf 7453223273088327909388) (lf 1024121) (lf 1024121))) (node (node (lf 33537050976269) (lf 963880284506996808) (lf 882803390479368242) (lf 33537050976269)) (node (lf 138001394393259) (lf 7822203208151649861676) (lf 138001394393259) (lf 138001394393259)) (node (lf 66526963769417) (lf 909832139095752740) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105595) (lf 936825695555420172) (lf 2105595) (lf 2105595))) (node (node (lf 319523) (lf 954855485616750608) (lf 7748524327043827548220) (lf 319523)) (node (lf 98531217785703672605851654) (lf 9150539919346505515054) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 794719) (lf 860290895269298232) (lf 794719) (lf 794719)) (node (lf 3195179) (lf 7453367392674450538516) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13355835527) (lf 3309929) (lf 7453367401470543560740) (lf 13355835527)) (node (lf 33538124849165) (lf 6420223628153316507676) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 8855401042256591503444) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943819) (lf 1004423677142073424) (lf 16040943819) (lf 16040943819))) (node (node (lf 14161240211) (lf 1134996726765027356) (lf 936839987864404006) (lf 14161240211)) (node (lf 499733) (lf 7379481348182792060968) (lf 499733) (lf 499733)) (node (lf 51132995625029) (lf 76973062479884) (lf 51132995625029) (lf 51132995625029)) (node (lf 9150697582724241866934) (lf 7674611223571009454092) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 88521223348365) (lf 1135020368882270286) (lf 7305757431078695960632) (lf 88521223348365)) (node (lf 8389107771) (lf 9298059827641410191404) (lf 8389107771) (lf 8389107771)) (node (lf 121510733439131) (lf 90167202013220) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105473) (lf 7674584206371291693076) (lf 2105473) (lf 2105473))) (node (node (lf 8412490009117514285188) (lf 1116987273641295888) (lf 990895278289256508) (lf 8412490009117514285188)) (node (lf 57729259987013) (lf 8855337975369133785142) (lf 57729259987013) (lf 57729259987013)) (node (lf 123709890896033) (lf 936852082962071612) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375425) (lf 7748569341049868779540) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476770955) (lf 3219847) (lf 8117477209723059650596) (lf 11476770955)) (node (lf 96218744414351) (lf 7895981168451274506268) (lf 96218744414351) (lf 96218744414351)) (node (lf 62127843434513) (lf 8855446079352376918102) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194319) (lf 6980100184) (lf 16175194319) (lf 16175194319))) (node (node (lf 1237139) (lf 1008913530458210348) (lf 846770195413827626) (lf 1237139)) (node (lf 7010591510958326464662) (lf 7822320299542938452008) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 117112149942421) (lf 891794096455729172) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389615675) (lf 828739304498331660) (lf 8389615675) (lf 8389615675))) (node (node (lf 778273) (lf 1117010368419266646) (lf 7674737348549831868472) (lf 778273)) (node (lf 1135011022429847708) (lf 9298167914032467279916) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 51133398294557) (lf 990896932522786854) (lf 51133398294557) (lf 51133398294557)) (node (lf 3162371) (lf 765693307493105684) (lf 3162371) (lf 3162371))) (node (node (lf 8486322024707295297670) (lf 1008906378532012048) (lf 909834883848290372) (lf 8486322024707295297670)) (node (lf 6107553867) (lf 9298167921729048674362) (lf 6107553867) (lf 6107553867)) (node (lf 1925351) (lf 1004417079266902084) (lf 1925351) (lf 1925351)) (node (lf 3457353) (lf 6789149506826970382372) (lf 3457353) (lf 3457353)))))))
set_option maxRecDepth 524288 in
private def p37048 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7ee0e381faa63702042075299838e4a6298bd31b24164c5c8fb531ba636108420f8f3ea63748dc21c8f2ca63304942ac5317884e107c78b44658b9a02f4232531581021042989c06507ad4c4638684bf0ad94c3e2d383770e5d4c363318610a6174c2c90584371e7d4c2e21a843b1e2d3b4e87184391da53cee79d924f0872481a984c7e5108f212442353078e06049c19952fb8cf61d72978c5c70b561792975c04b075905e635c80e1057505de0bb818b02f14ba6319805307814b9e34086a083a307448d152ad8076027a37cc70b0eb91bd637c87410de943e60b780a49b971dcc39347bda5761faa0e8c1d123491e06108823f24e507460e88781208e18a497d91748f2317ec2fa83f707a51e060e881cd0c564b9c0e6862b03a24ba48c480811df200c43c887bd0f021ea497893028f2307448c4808b21f2196c0e6862b25d206f403a8227064e4baa0e8c1d10f22372c823519b8422411a6e5c5fd0bf60b841678fa3224600f406a802a8f2307442fe85fb007e469401587910d2608f4064862922ea0e3c8d286130bf617dc21c8ef904da09a48b290f90e3a196c33988630f02205c20f843523124684208854b0ab6466c27186a9096d1e463c88ef90c524c2a3c8c03f01411e1e0db811e8f0b1fc43c2879101d1074600881d1234a1e1c8b28dcb0c5245d401980371df23e8c13681690139372e0e891a50f0e45942fe85f71b96373482380311df24ab487c826b261a08e2956c1d1208e01648598207234a06fc02d91810c5e013c13e92ad25891e1e309804f00b242cc02d91810c5e07443c390f905ba411c314917500663be4984930e8f0f1e1c3dac2dd208d1e1e0e8805700aa00446e58dcd0c5245d401980371df23e8c134809d02a6057c0d341d18f0e0744823930721f21ed477c8269261f0044050530d80ae015400887f7067a069a3dac78700b242cc3da930ba2ea10e48d253078f0e016485987b522ea074482391a500b64604317804f0c264c1c9829309847a196c0df826d22ca1c74349820b04fa19cc0f492a710c54c1e3c3805921661ed48ba91a5002210e40508ef890cf21d4433530588723be297fc15901391fde0b1809c83a3016485981bf003a184c2fe85f9040e074416e82cf22ca448c15e8337047e43e23dac1bf0c2617f42fb8629208e469410381d1047a092c13082cf25fe43e23c3c05b2302013c00e878722ea1ed431490468f6b013c02d91810f521e043da8059216606fc317820703d24c1413e90f88f0f1ec43c387f30f521e043fb862f0722184c2fd85f907be0f041d1850f09aa138c267919aa60b17dc2fe805b230218bc02c90b30f521e043da804f037e081c0f4827b04760b748b2833726070b3c89153018d26193a97fc23922ca0cdc89152fd842249ca97dc41f087246240408ef8a5f305ac97bc043013d4bd608b80d0a5e7107c8c452f1a346184c2fe85fb0bf217d46e58dcd05c249cc7d18201040e0b7402580d521660af415d916500b20bf40fd8339005602d408b81a6a5df1b740878302a5db0fa48d152eb8bf2008c0108629208e0b3c15e9122a5d3092c13190f900fe3be2973d1a525ce109c77c52e78c52411c1708fa31b963734972c07d00f64b8e08b8111034d4b8630685f907614b7e35b871505794b7636e810f0a4d4b6e4358790a5b3011c1d652d78cfe1a8296ac18f031a0a2c3a88304a5a71a0414552d18e1215b2967c07f01394b360c9818d0a4e1d7425d86650c214b2e2e385e8a5930e6c964411982321a9608981a68d3f1a7c3a186a4a593199c045840ea58f1b9487a40d181a603440d352c5848a000a95bd2b70f6911963458464a5870e24345828aa5830e24144526d8b9a1a2c234473182a6057c04c81a701a249b2397c72f0e7e1cc2936c1c7013e00ac0a9815f24d94afe2e68464a57b4a6c0d347fd907a1ff2401c87d10054aee3c087f6a57307140f04005800a000431881e8a56f21f442b52b590fa1ef2001c0050006196c11252b3820a069a958c65b0cb2440a40ec7851039001e003800110b318bc1df47838f0621623fcc7830ff14abe31492a4a55b4aa40f447b790fe1eda955c629243d0a161c48284a5531edc43f87bea5434a8476452a790fa1ed2952c1c503c54a8e3188650a54318a478f529f908a1e36436878c821b0424086802aa53b042c083802aa537040407f802aa53301940fe529781aa0aea94ac7470e8608ac1444af7862e0c2c18a8af6a527095c12a823f1dc14a460e3827f04694a3e84c825d1d89137e51d8a370a6a28ca26bc4df09ae13a48b944dfa2ea137c8cd528d8d2e1a548d5528b825604bc2085289a512463c21c916ea513109c210917aa50f10e48d752858e8e1d140ab8161034d4a0e94182d305964482941d129058a458a940c2dd209149f61f691b8a4e706f40e8491da4e6247493e4ee59dca0b3c75c527385a64a0248ec2c505ae409a45fd273123a0a5445f527da4fa4a0616582dd204949fe14b82a713c949f681d82cf223549ee34a869723d149de34a869722b549d693a927724f330a42448a1ea4ef1204242846d145549d6241848708e23022939c297054e2282938c7470e8a49be02e926d80c2069a935c29724d30a9c4fa5267808e0ec2932c04301ed498e26c84e91fd549869308f49086e4962930c439086a3d1292fc1b50719) (ReplayFast.packedGroup 6 0x22360e3939e91134c2c79d48838b8e4e52440c5c1271121fe213933e90fb1c1c97d43b187360ec243cc38926b921d62e5931290db1974997485987364cb2424c5c1263120f60c892d490230e4442c47f780761fda3f4c7710e551e0630d8780844b070411244038726100a2ecc5bf0bb10ef61c883bc87830e441e041e7837e079a0f4c1bf03d112d61ca84b4877f0e441df43c387220f0a258c395096112ce1ca84b28aab17042aa45598b821562226c5c508991e8e3f487a28fcf1fa43f347db8fd21f6a3e8c7e90fa1062642481888f3721243cd4801909220423c7c8490f1d1f7642488008f671f743d94831907a20c23c4c83d0f11207e41e881e901f21b440747ff90da1ffa3e3c8790f8d209643c882490e7220c4404835910620d23eac8830fa9214644488508eff22243bf4833911220ca410c8891041202644488088fa722243e947c991121f22435c86b10e520be435882e907721d441d481590ea2052402c87510091f1643a87c4905b21fc41647c390fe1f0a426c87d1099003e43e800e902f21f440b473d911e1cf2445c8930e79221e445873c90ab224439e4853911a1cf2428c8870e7917ce42885f2909f213c2f9484d909a17ca3d3c8550be51e9642985f283131e940c447a38f4e06223cfc7a303111dfe3cf8188801f1dfc00753ad809614049d545578b82155a28cc5c30a31146e2e1851a8897171422544498b8a1122227c5c5089d12de1ca84b68baf16fc2eb45d58b7e1752931c4f124c54e5e0da9396a5a3172496845e98b8e17a29b6c5c726d94d8e0e39362a4cf0e5c9335369872e4da29a0c5cb26814d661c29358a6cb0e749b253258c7a4c920f1c1c503c54ce60e29338a67b197499e531f87364c7a990c39b26414ca635c9328a62b0e6c98a52f183724bc23c8c05b0f214b7e0e592dea6370e6c98d52e987224ba2970c04725c14bae1cb92eaa5b30e5c96c53118b924c42969c38925a50a1e1c48286851b0e2414641db838a076a0eec1c503b911a62e68468846b072411a4237839208da1d7c397075d0eb61cb83ac8ad317242b443ab872e0eaa9d5c39707610ea61cb83a888270e6c209440d87361032205c39b08154a5e0e5929688c7173423144618b9a1182233c5cd08cd0c061c38300860b0e1c1824307870e0c1a265c39d09950d461c2835086970e141a54349870a0d220fec1c703f907fe0e381fe8473072411c529181064a4215bc1cb056d0aee0e582ba89a70e7426944cd873a13320fcc1c703f10f561cc83d48a57172c29545298b9614a2293c5cb0a4d0bfe1c382fe86070e1c1815295816a4a5215fc1cb057d0ae60e582b8857b072c15e423b839208ea1ebc39907ad0f4e1cc83d2879f0e641e743d187320f42207c39b081d10461cd841089a30e7426845238b96148a292c5cb0a4917962e385e48ae317242b8456d8b9215b22b5c5c90ad515be2e4856ea5170e6c94545e38b8e178a2f0c5c70bc1179e2e385e6a73b0e649ce539986424e629b0c39d26c14d460e4935083c307140f052dd8b964b720bcc1cb02f14bbe1c392eea75301740fd428983f207f431b8288a74f035c07b47a18f420622993c0d701a24d0499353a5806e0e8a3ddc8790f751f3643c87cca7471a0434e53a1825a05c29cfc05d273607ea9cec0650c7a0f5a9cdc0b9016a00aa1d1c38f07454e661c386d302060c0a9cbc5bf0ede175a9cac5a90bc9483690684db09e613bc7e1520da41a139c2718fc4a41b3fa427c920c899f0e742675393a726433427c8f76a72713cc2778f70a72304149ba538f835a0d64091814aa71b139c907521189f2139c908537f8ece14ec2c5937f271706bc425814b0f3b1fa43ce5389824e1c0c25685568bb716fc2ed53878a7614c458d53858cfa19ec3085383870e040c17f5381825200aa43bc87910ed4dfe2df81af0b16175a9bec7410e921c9a267c6b9099d4dee1ce83970a114de6095809902e14dde3b98728a6eb172c36c83cb0a514dce0dd811e899f038426753718b8e06ec3ba85e4869b0e141a6536f89a2132c0848528a6db06ec2f2536b8cb601dc2f9822510aa1f063ee87c0a6d301341d85367836e06540ba536581ae13429b1c05903f94d862e485cb09954d7e31d86370eb94d76114834aa6b70e7406b84cea6b31c2c1a652fb8ee64bea9abc39d099d4d560818304869f0e141a75353870a1c2c1a753518cce022c11c534f8b5a12a2145c38905154d3630c8650a6970a1c9a4c6890d0a18429a3c5110a8d089e0e08077044d17a624e877b0bd13cce79993471e3a107c7a653479e664d1c20e8f20a68f108c799cf371e6610d478a534597520a5451053438e921cfc37b5341820a149a99fc4250842487299ec1c100f2089a99dc1c504da078a3f9c83d0fe50786314804d03c14ce602281da83c701140f147938fba1e4a38bc5ff0c021c5a94cc63d25314cde073814aa66b1d8c1c6473181321cc402e802aa6674ad43d45331873217342e583d6a65f01e4112532d845608b4208532b8c3a41aa994c0e109a54c9e1cc805f017a0f5a878c1c1038643c2989c3990b9a4c4c6bc532585e64a62159c02b253a0acc1815323a40a10e479c40a7808a029a990c08108194c7e097812b08194c762df85d902921e5e420870591061e5a0efc7070e0a1842053c1c503bd028e0518013014d)) (q (ReplayFast.packedGroup 6 0x547e19186f6aa3b020404f551b8c2a1a4c32a5511aa3654429a6c16b24c908d603f82348d5f0f7c317934c819f1abc06784b4aa370e141c3948705c2339aa8cc385070e0ae415b85f9002a4ae2a8bd5130649545602093aaaa271d1c3aa86eeaa1f1d1c1c387552a1e35941628d690dde0c92a88cd6505820b346b4811b19cd543e1c2838705720adca4385f9002a339c95c82e11a4954361c383892a1701640fc544b8936512aa84c3672669541e37f8850aa0b0d6c07e86cb055a0c2c17893352a071f243ef53f9a7f249caa7fc60107a653faa80c1c9038e0a1aa7fc4c70a5553f63bb869c8d671adc35954fb8d920ab418782eea9f33e7c1709042a8df00ac9cd946ea9ef02440d5814ca9eb06ec08285e50e8214a2a79c1950ae150ae059942aa9e320742f954ef88723f12413d34110431d043a8869c8e6f02b44138821101e20fc227873729b953b609c87150ad953ae3b886f2a9d31de437954e78b5653963bc93bca9c7048c37f8332a9c30dcc9a954df8ede5372938c74324e20a2aa6ec1b3091e176a3ebc7cd0fad1c862cc8720a9b71f54443472186c21c82a6cc215041e427aa6bc10d0a51535612e82571d91534e12e82571d6d534677f82552099533e84f82551e9d0cd637186e72355051609183610dfe0cd20a1c143028a3aaa540c5790b222a02644cc89299e14d461385791865533e55085911841322629f853318f615e4644528fa51e095c12a8f48a99b043c29554cb825205c2a64cf3310fe47f421c9244a98f037c06d81a6a98b13042db540b95f62ccca058a6ca98749047a4842124312b0e2c6858f0aee2b0aa60c4b90a4549869309214a97f0fe4a2c54bd837216ac2f154bba976294c2378a2ea97712242398c50a9730e1409681a6a96f04b41a754b1987a11f451d4c95a96e52c464a54b7a96e124c23f8c50a96f294c23d8a2ea96b1a2c05e8466a8f303f4a3c54b38faa1f82a1ac37528690cd63e98334a96311bc62a54afa95e294c2438a56a6b304b49ac54af8912122c64a54ad8616280aa55c1250afe4cdaa1ec12d287952a634593b5017a0a2c42c81ed03de0f5423454a781fa1b2c0c487cf05e1529605c81f50515528e07680f50055528601d809ca93f12e42935493a92604cc15b549d81025132a4dc4a328f71a2ca3d5499850a0674183549382f2524c15c549781e605d2a4ac7d902952b162c685991589524e35b856ca9230a14118929ca91f0abc9cd548d901e2112a45c2ff0dae0af2a44c2ad260d520e07e9482a90f035415b5485821e14a2a41c5c30d960ab417887d11115520605680ab176921ce3b08872a8ff4e6c145547d873a0e6c2b5547b817a0a2aa3cc6cb05e151de232935127694dbe033806b25364dbc0155401a80220323d1c7a3102551d609981a6a8e71cfc3a1856f032e4afaa38c7410e86519a3ecc79b0fb11c8609186ff0e420532a37c22b258151b60cb856ea8d71e0c427546983d60a1c142875128c9519e0f5828b28cb0674182546384524ed605e93b4a8c31dec350545f825203ac0ba545d807a4dac015545b9f6a13e48da545980820eaaa21c22f2885515e41a8840a8ab17dc98a5453829a51463cd87e4a89f01fca26c03b0141512e3bd92caa89306dc0b854478ee64b9aa22c74b27cd510e157802aa8830164015543f908e17629e3c775278d50f61149352a813048ca04543b825204ac0155439820a14a2a04c361281150de41a880aa86b04b49a940ef825203bc0ba54338e821d2439654318ee61a72a17c6d50eb950b61ff942b8cf21132359c6b30eb950a60db8174a84f1944a12c7830f55508e9458468a8431f9442385daa81f04b4a07541f8cca08eaa0ec713069d506e25c856d0e92149aa0cc77b2745505e11493e7032e4d4a9f5c1ab28260d849f554158ee64e8aa09c5910ec21762a08c2290e7e1d0c1a7819727cd503e11493e7281b1d2c1a7540b8246502637f8334a80f15c40bc834ca567172c95947ff8ffe2112a02c0f101d600aaa01c06b25355006412851aa7ff12e49a048658f0621929fec04707554fee142828b0d0a08e29fcc7b30fe94fde2cf85e4a7eb1c0c1ff8558a7e74a7418253f18e2a15c29f7c5710ade12e42dd53e5a7ca14aa9f6c533076a1b2c07e851aa7d7048c2c881af10821c14048814ca7d3040c181470f8e1e04c415a8350a7cf08a496053e582f20d42442c8330f291c86390879d11094f8e1318edea7c302a40d353df847609ca9eec3c70c214f6e02c81fa90e721cc2ec53d983724b2a9ebc12f0add4f560c1867708994f4e31e83d4a7a306dc0798172a79f04e438a856ea79b0f1423153cb866a088c96053c98f1e1f929e3c5ad27794f1698485d8a787040c08f53c1810202929dfc14d0f2e17629dec1b90bc94eee9b58072a77320243c553b78d024b029dac68b25814ece02093b180b601ca9d7c26d26711e663c68798a73f20743f853958dfa155a439c72110e621029c4c7f30f491f063e087a6a6df03b408f536b80aa015c0d3535d831221529aac3c50a514d2e37e8848a67f00fc0ed532f8d020a1a996c7db10954c9e3e98332a63b038435c82bca63300fc95c53138022007407b52cd83924b3297dc389264d1cc60218730a5ab07049b54f3b873a4dba159c38705650a260e3828891270e1c9aa489187124d2a447c1af2639) (q (ReplayFast.packedGroup 6 0x4ca46d6830702362fa41738dc2880318c40df86e30c2e0e4c2a68e052afe560420086a70bf2213c3c186510402081c2a741c39c121b8c27586170726172c2e485cd273a37cc31783e5088a14542a68e05073a4ca4abf95811b5a100435385f90386213c3c1865104020b3c2a7d3191a7114560d085cb0ea61724634898d0a064ca4ac08601023601c41819362888f15442a7935c888b171c2e585bd0b9217346068c2b184e307c22384450ba617442a8854f0a2e14549ae4e2b886e56aa628c5cb0b9a35f49ce8e2a956336249ce8e368803171c2e6840118a215ec0798ab0ab03172c2e49580ab5b172c2e485cd18f60ffc62255ab9c8e109c74755a99a32109468255a78f06192a99ec3292679569606a82bcaa5f0fac73d4e95843e4c62726c03f254938ce2e485cd264138560298633077d337666e8e4d1d2a38cc20f8e149d17086cab44e8180b64cc2738c74d0e8a171c2e485b10b6605bc3944e339d0238cc7384e819d2a33747268e8109f6108c7454e818b92172c26693611cc717e4a974e339d02398c2888e332b47172c2e6805b07ea0f42ad0c3f919cd567e27f957e99bb3374738959d8b9617242e6840d08160084acac60709a533762e485cd2b2a4c8466e4bcf852e2f3aacdc35106f956662e385c90b61565e2e485cd0116199c20955959d2a398c74085111c6656441fa84391c2955d62e585cd2ae902c62e485cd081a102c00985f7275502be05780b1001d564e2e585c92af556462e585c90b9a0f3c1e885ff0036104aac3c33706f1398e73187570e8a564434e9586ab23171c2e6868f094956260d081930a02047a731d5891cc5563e2a1958d905a1fb2ac5c7570e8a1a72ac4c5c70b961734ac48a4108de289aac4c4890b8e172c2e684731881561e2e385cb0b9a31fc621846f094a398aac2c3770e59536e38194db2911560e2e585c90d4e1aa4666958181ae134aabfc5cb0b9255f606b84ccaaf70e74994557999864e7465555778b9617341ec83df2ae6330aabac3d92ae7016c1e855718e2a04e41a7556f838e071411053d380ca4f4aab6c49908cd55ae3bb86f68df31dcc37c5569863a0c12ab3c3eb0c325596375820d0ca1558e02981e88fab1f5419955618ea21a6aaafc4b500160f02aaec6e30a81556e3848568aab318040fe55578d8a19b432555538bfe07eaaa4c667082154f630a953d2a33509493954cd8be219ca6e9c5b1025e16ea6dfc12f0ae1089e32d8251044d357617981fc9a931c2c3944d3f85e60aea69ac66d182534ae08285249a530224045834e9a4b1b74a664d1f8bee17d422883d30036103a685c20324e533d62ad93649947207c3d282cf194533be01080a099d7364413e8ca899c71dfc3ef4cb384d608d2651c2e119dd207e3d28d2b103e34bc08d82d119c532762ad840c903f0b1469547a59a16554c64e8ca31a4a352469a8385070e0e2415b9487057203240108ce30d4e181c11d8d291aba196c40f838f195206fc3d286311ab1207e272881f096e152c20f93151a7d3276aa48387070a0ae42fc8cb305b2327499d82d319e932ce1c28387056e0ae42fc86070712008411d8d1f2a9232a43a787590e8e32cc64e8ceb26761ca467a8d1b0d3a1c7413e869317b132ce1c28387057217e4a8c8cb3267636fa659c21f196536fe16f821f1b7d347eaa48d1f2aae0b646e95557843e5462aaad2a703d1554e311861d1c2d342e31295491a160b8468d555180360282aa7c021056d55261c28387290d342e1c28387290e552469282e11a16553c26c8d10aa9f00e41c2838707120adc15c80210c0e08ec675954f07461fd43d98780aa9f0fac688554d8c0e0ae2aa5c0150042027aaa4c385070e521c1708cf8aa8f11441fb84a2aa87098c939553d8c5e1a44a9e55398c5e54e2a9ec3e30c9d54e61f195338d2e193aa86c62f0c9d36be0b5809e995332a4a868daeaa2f1ff43d247c18cba1f0499e550d843654326d7d5331b5e545c30d86191a69545e70886271ab136bea998daf19512b3614a8acc9b770e1ca8b4dafaa8655246d78d59059e36e26d7cdaf2a8e35726d7d5432a460e1c1c482cf007236bc6dd83df00b207e410095392a79552669a82cf1b51551e3ac87470eaa0e24a86821d0d3a34bc37886930dca2f5c14a8a56aa8b00ec040816f013d54e6100862f2a71550e1c2838707120ae415b8601003a07faaa0c07f047554fe0b78270aa7b095c939553b8cce022c11d55398f561e0c980553399520e1c1c495330bea01640ff546ba8d61942a9bd4250c9d54d632d884caa67339c6548387071254cc03881f8aa670164654553180e20eb2a97c015275554b627d85e4aa5717fc2075529896a549e40e87faaa4b185c328885d10d61b142c685811919548e1c383892a2318f403281feaa1f0fd41d44d878036027a6bfc451259135be31783bc9adb156c98a4d6980b60f526b2c6930ce534961c28387057f038435c82be99cf01041d64235870a0e2411a4ca99952339ca888d252a1e0b646b44ca99b0e0e1c1c294871aca35b46bf83852a223494a87874f0e8e0df41bc872703aa09b46548439275a35baa90c8630ce535fe1c38385290e35943a787471afe35b40b6872706f535fe6bf8d869ad3087c6b44d7f870e0e14a438d652a1e544469281d51ada4cec0b68ca9087635fa6b6c2cb1ad9) (ReplayFast.packedGroup 6 0x172c2e68dc5273a35aa600c5cb0b9a55e25f4c21d26c52f3e08d839292fb172c2e68c68920701fc11b47a78b961734ab945f1842233721c9c3931a45174e17982b88ba3186c10895328727003c65085c90b9a1e9c66e85d10e3e33940de890312fa33742e9861b0726213c3c185f11a12337438f8ce50c36174c2e385cd1a2a1294371868f0c9517c648185d312fa0e4c42787830d2217c43254ab18b92173404084129207196432d8d052b2e33b22e8c90319fa174468a47a7a642341238fc4011a46100438f8ab119f91c7e20085cd0e3e17249908d0519ba1d143a986291a2a1bbc371933b0f4d2ac620085cd0e3e1724990841f1a0925f62e585c90d521aac687957b19e11e9e691874d0e8a17242e68cf70e521c7462c83ff19251006200871f02d61d343a285c70b9216dc394826d01451e8e42b864a8e3f10040078cdd0e8a1d4c6508ce10c2a1e8c66195830f4e1bbc66986e30d261c7a3d3ccdd0f46330c6748ccd0e8a172c3a986ef19a61b8c28884db18c11e8e6708cdd0b9a172c9ce8cab12fa18546748ccd072a560c3d187a710e22ac436286e319a52ac62e385c90e321c742da816d197125f6318861519d233341ca84d50a0232fc66995770dc6560c3d388570f8321c4aab47a78c6206fc30a884d0d4e19646579597198d1e8e26d8cd28f131964426471f8c5e33a466683950b9613542808cbf19a655dc288864b12fa215c95d881707762132353c1c10c2a54d2200c74d0e8a1c9c20042e78c6209f417381e68803100400786a70f461c6c38f8ce10f1237b23d1ccd71d1e1c746f4878984da05a41c146a78802003c66e87570e9a1d140cd869d0f461e243538cd71d1e09b413486931bd20d3c1aa8c008f131d5c0d285c919221a4c670826925822f3a353c23d0b9617243d3869319c22ac413682691c6637b46d08e510f1207041c9839d2652567cac08dbd1c361a9c19486190f811e9e2e38be88f471d5c3a2869d19ba1d4c3d186f10f4e1a4c6ea86e5053e2e123d3c7a70b8e17246488be98aee325a3d3ce8f1b9e1a4c3728c9a8f47012410f81da8f1339442a68e7488033464691800f194217242e69321084634120e1c5771925003e2008d15001e10046728be9038633743c4959719da196c0e08615192a1e9c27d85d11a1e0e543d18d618402078264ac0b10f4f10e467e478988763462200cbe9001e070c20087890876355a3c4c7a7087234e2200ccdd17d218540e195970b92173464a878919d235846b28df91b2a100470281c104a2196c1ca884f25aa1fe413d840d0816006c2ff93311be60f9428892e91ae6086c0fd46698cd2192a6ffc16d0b6d37e621c8be89acb10e467486a91c091e2664a87889ac310e47044c958162140466e8d610ea61d14377874d0a021c9c3148cdd0eae1a74ad085c70b9a325472f871b0d26326a6b0c6e3087639ea680c6c118e52fa600781c319ba348c6b0959d1cea2fa430c8d651c352fa666e81c31a46003c6b0959d1cea565c6d08be9156217242e6840b0cae359470d80331a021fac27183a29a0307046804d658b92173420585f719ba2fa455887450b8e1d4c05893ad09aa3a3c0f08e870dde1aa410086e32a49350e01080f69563172c2e686310c5e2ac2680c395181b1aa44264be987b2564471b83e51d0d240eaba83df1a011e9e28080b0812f54dc939400f99ba4bf43d587830422186c0e187570e8a171c2e6869d001e174c69186930866193c68483d9093d003e3ab87450d3a337404b800e8f1310e421d8e0e801f565c0e6808f04e64bf43d48255006206f42e585c90b9a5674206840b00ea006c32b85ff26621e243498b7316ee2d94481843b1cda003c71747898f66186c0de8e751c6e0e5431786a90f4d025e3ab87450d3a337404b85010eae1d1434e85c70b921734206840b003617fc99884a50eae1d1434e85c70b9a0fec93a8e67087237fa04bd2fd0f5a219c3d8878904aa00c430d85c70b92173420685b30b62102c03a813d0e32195c04b80c3094a359473341c399ba070c5f48d430c3600c497e8c0d1bf21d343a287292b3137e62e385c92b4d30363d887f309aa14046068df9084e386a9b4c7b325fb00c430d825525f930361d183eb181938ae31493689a87070c5f48d431ca2358402484211c361404ad44d4397d251ac2138d43009238acad4c6292755569e0b685b2aabf569c3f6546b83862fa428084271c5710e46fc4e1f8b8e17342524dcd8c3649ca674c4fd2afd31ee32e884c98d318c43178c279a4e4e7469e4c0d9c1210847214be99a0a2fa42108cfc97d32fa41fc85c70b9a12825f4c41b1a111e8e2e98d150d521b8ca3545f18dc634520e1c1c32b51174e2e585cd0c6218bc674939d1a0117461f295a31a011456554857b1855070ead581c3084a14522a7c6e50dc6373228accdd0a9e14543718e428a9f1d143a986ee8a2b567c71e84e119ba390cacf8e3d0a2a153c2a883e52b46387a2a8c5c70b92309c6158c150af603cc554454f8b8e172c2e483f31c3e144463d8577190114562188e3a895f1e8c22643bb8be217bcaaf400f895e0eec00744018b961734318862f1ae64e746f941c3ab5633743a285cb0ea617343778e2b1bf2382427586e3038635cc28a854d080238141ec83e52b0237cc30083ce8a2b35cc0d085cb0ea61724634898d0a06)))) (q (q (ReplayFast.packedGroup 6 0x4d405253f5a67e4fd434994cf0416535412d82452002503c80c54d5a9aa1d2c3a1872929c71c745c154d58e861d4437790550dc62e02a67c74b0e861ca4a6753f5a67e535482d874b0e86082c809940f204609049fa54d5a67e416ca6a946b0482513c81154d58e961d0c39494d49a531d2c2298d29081d535699f948d20b5533e56c8671166552c61ef8f02a94f114c98d548d86ce2b72a42c05b07a54fd639493f4a8eb1d2c3a1872928df0d9c5c1546ba8d6096c12c8ecaa8d73ae412e905aa87b115c3c8540f8bee17d4a07542d8092076a9fac5f70bea01646ae93f50546504e5c1835b169d503e14081fb003608da9fac74b06960d341408087046d4f2e09480e28e63071c39853c1aa0251ba9b0c5c3294d3cee9b08f3a8567183415942e784160b9a39bc4790e6d4ca6a6a94ce8aa315ec2a852d58062550a221c61908851be61c286f8a4e318c4ab3525f817249c28dbc0b32859373e1b8940e824f049c9fa41f184a2373a085c10b03e1434e08195689ceb19fcab64e7186c2538a72dc373287939560d794129c871dd4441486d838221b26c2c76f24bd1006072840080a301446c24e3da22609f48704e378c5e18c48694e2588e602b4704c1b1266a4f240634e0586f60e0c09683509bf3011c9e04df38c524cea6e7c0770cb608926e2c55b082136f60248db182da03da6d0c0d101ed365605b84629b131b74a424d818d920bc26bec3711af708a4ab84d7980fe01ec9604d778bb252342274d75804200540b2809e9ae704bc2b64d6b8372178a6b3c7510e961aec9c24d65832a06340b94d63803a0424a7f4d279a4e358c23c8491189d358e6938a2b08ee2942693c48f091a11d45164d238c6a0f4a68ac05f034d34262408485090629420f8c1f106090b1e6848f8f058e3d8a684c2db059240ca67ec4f509f23fda676c63103d1331e17082cf1f1532ae16782e11f0d31a616782e11f25303635982bc980b301421a841f239d30168db8423235d2c46333808b0b4e1042551c6830c2125f60448563082124f603f823890ab1d0c3a587268f271dc437747018b9251d2374c121032e4f2a2a8c1250aa11ab60d7814a8aa306bc0a64515853e0a9c4ed444585c20b44696444387be4e921ddcb110a6a2c4a0c4c071183d032e61d8c6b08fa28e2057c21b00e501466be897d07ca14540288d73088a172c2e485cd001e0e4c655959f1c6635ec6bb8511180a0ffc60c40518a2a25f41f282c30e8a1d4c30c8aa300a21c7c1c98d27037a02bc6bd957f19d213546c086ef198e1542057c3910a2213641d187eb2576205c1dd8c0c80a32a8c30c851512fa0f941c882c30b8e172c2de85cd18d20e8c3f587f50fe24aec40b8793105e33f40658ced1af6144425a84b3127a301460d83c10d5a1c04057805107ca03a49a386e9024a06bc0c4877f10aa20fc22185d899db172c2e4839d265233b2065c5cb0b9203340658d7b2af6359a67ec97d07ca14542e385cb0b9233f460c8577183533f62b9897d01ca0e7c2888d7b0a1a33f2682c58515752a8e01b80390e3e349a28acaa31ae614546bb841f1b1133f62e585c9073a4ca4abf8d6705a20e4a676c2d11acd2a8e28a8d7712fa1d143a98cfd195633b46c086ef198e2a8c7384ced8a2a33b46bb4cfd9b1214542138d76954713ec67e95ac8a2b25f41c882c32b2e358c0e08e331956003c63485151b12185432d8aa3016213ec6bd80cd0a221aa464ad4f109692a8e6c48e33195610e46b945159b0214546b98e33086e32aa28acd811c6632ac2188c94888b25f41f28c6901ca1d142e385cb0326066c3a985c91a0a36042228d771c6632ac0b9814115422a9455185350dde1452682c97d07ca1d142e587530dde331c60a8c1f09f633f62888d7a888b25f46c083e50e8a1d4c37186ef088933b61fc84171af1331e3718d7c995f016410e8c0185e635743008c00994308a4a704c9587f235e2648c471161531a66348c7b89f213cc7044c69992213542fc9361008202c41d583f918f613746344c9189aa0ea41fc80b109e631ee7218e5b08323a1a634ce3d1caa106473a4c278b9617346134c5986ea1caa628c0d501ed300615c8337051125f64be86050c0617fc16187450b961d4c2e6861718d231649ce95a300b61e9c62886ef1ae60f641fb86e309de35e463d8c9501ca1c7c6008d27059e324264ac5cb0b920e4c284932905a2324263dc5c70b9a52c46364c01871e003c38f83931802349c01e80d5156206f401c802b1aee0e8c03f87eb18f6358a634c5cb0b921aa43558c692652324262ccc951a7a0b846ba897d0c020e4c16782d7192231641799296992b35d44be85f504364c624bece8112fa324464a8c59194234f416c871e994325f46488c9505ae31625e7c03b00fe027a4bece811aea01640d08753055625f462c830303fa086c1608d3c92fb0b445e742c38c5a18c43178e8112fa0e4c6508c910586046c62c4ca18c5a18c43178c95198e316264ace81194125f6318862f0c5a35d464a897d04364c642fc82d905be0b4462c8ced1921325616682d51922325462c42c385820b0c6574ced8eae06946ba8ddd05e60aec15c801d066e4b040ff4c918b9617346484cc785ae0b64657c71f12f932866ba8c95843a01646ae4c938b32324a648cdb1273a359a634c5cb0b9a35ec9ce8e2498b3) (ReplayFast.packedGroup 6 0x574e10d95c70076574aafdc31315e957e60e883350dc6097477e55f7842a082480855f5853a57ce1858a00ab8f0a7cae3528da51a46643499196abe32c342378b2aabdf01840fe55eb86162bd2aeac115034d5746ae895d4abbb014c67655999eb60b448155077abc602943c7959900e241daa1ed5dd20d541dea1e94e32bd641dc99495c92bdb0f9494755c9853e5722af5c7590eae00ec08e81150946116c97f81a6ab33578c052878f00e25662af4c0810141579e14e8a56abbf4c741835599843a17d4a7195912b8e572434595992652577c1f1948520ed56669fd868b29c61d643ab87430076566408a81a725960a0c93a95ccabcb41ac7658421210541de75e825d20ed578e3c795c5853e5712af0d52520d610b476555dfa11a097476055dd848a406aaedc4bd0055576609c8350a0cf419c841906b083a4272810d021213d575e03281fa85f3018417c501fa132091480f55d5a046090c7655021848a4082ae9c0a12b5302d4ad455d184ba091475955cf945a11bc52855cda11a091480e55cb853a11b4516556d8e961d0cab64d018d7e34029fdc19727f60a12a48c3390579523ea47819d2921523e3ac87570ea2069ca478306ab930a7450f55c7853a0a3c4f955c5853a0a6c4e355c38972140aae0c6ff290556ee349920aaaef039c092937ea87f55dca1f55afa4921a4c9254cfd99fa3f22abbc6970d2a3feaa1fcfe70d263f923c7c0a5287e56bcadd958300e22d6c1a995832b7e2e043b486750442277414a81b1168a1a2c0f58b65169611e4189904d071a1f943c788012aed56fe3a187510ded56eead780a52b7e0d4c1918b8100e21da418486750ea22d6c08a806713ba0a540d88b45071a1a2c3f28b651a46200405684790a5256ec22755bfab5e560aaded09704164032addc3b516e556e6162902e820f041c15e4b4d862e0c2c5a652a9a55207a23dcc7b90ffa4ba2adbc2a713ad0be617c81fcab2356dc34a9590ab6f427c34b908cab5f50fcad755b5836a508297fc07d25fd56bea208071289e1a2cad79581213e1a5c846943d20ee0f9484c55b3894656c60dd92caab5f1a5434984a321155646349908aab030a9c4e847ff8ffe176aabad2bb07814fee19e808727f5555e19e8238a87f55d4ac895570c5202941a9874b0e861d44a7186f117020c5c3b491790d7e56045c18b7b0e4e06d46c285730fca10aca1f55818e961d0cac05575a9c6555cac89574ab571f9c1c655758ea21d0c37886292a860c5c8bc95752b5556b68bc95ab88723bf2ad4c07f0509569e0b7850cab33063c0b192cf0509146e1da851aab23555c3a187510d26538c3788b81062e1b8c0e8558395b20a844ee55818d821afc5b4956d170555fe0da853f284155de05680c7084e1132aabc7430ea2555ca7186f1235655dcabcc317170155dea7187510e861bc48d583172a8555d63a887430de2550c3a587430d821afcab3957529a9559e15389d4aaaf559ca7187510e861bc4aab8b80aaeb1c9c2d780a2a6134e5c9848d84a8431dbca108d84aadb16a43935567a9c6559aab4c68b0949559e3a887430de2550caabc3350dca0742aa1c2a713bd2db65b686bf16d5538e10f933ea89f0a5c15389cca7eb05bc051507fa98e134a0ebc7430ea21bba052c0a503ae41fc9fa825b0e861d443789169053e513a9fac0a503ae41fc9fa540f83d6434a9fac7430e961d4439486f127ea19b4a6a507f8e961d0c394940f04b6538ca07871d2a851bb636486eca0cf41fc833842320bd41fe20f843520fd550e12d874b0e8654d639494d5854e2782a07d40f20b1523623e8b64a8830a9c15189b4a81f1d2c3a18729043e503c12e825b26723c3aa07c6290bee503ca4682a328dd503e8dc940f15b2107c14891d1168a1a2c98d84391e1d503e151866d15b9075e05291e903ae0b4c8d541d7814a075c10f909e83af02948f483630e961d0c39480a523d251bc8f482a3291902960eb80a5281e1d2c3a18729288151d61408220a89f0a7418b8a56a8831a4c14e867114b1503e34987430e961d4439486f127eb2e0c357c6bf1701075e35780a527ea0d8c3a887430de217ec2fc874b22d61b9410a940f03ae0b1416c91311f760354ad282bb021600ac09a834f04620a7ca09c28f17ad503e14f8b308d5f029435793f5a0b60e2c82646af8e861d4431486f127ea0804a2794750d2e5354a07943d052e0e2c85c917b230a014c67692a710ae54dc357540f8e861d2c3948b51052e0d9ca9a53f58ea21d0c378874b0e524fd4a09940f28822b6c1c59537866a4692a9ac36516922a2414094b6a9ab0b4c8cc4b5186ce0d545a8544fa2d61b945c0829706162d1c5a681eb1125510610582152171503e3a585fb281e0d3c09a8131007e5102a09d41305462b741ad8ad0a7eb45ac372821515b502969fa80a529aa096c122953528d6513c80c5535843e4fd2a99cf05083e3c02a6ac693043e535275fcebf20be109c75d4ebf8872107c75f5525885610cc75d54ffa0c210e476040a5814a4fd410f905b28d618ac120804729e2408a694c4211e2102969fa821f20b617e42fb874b0e8618ac394804129fe51bc34b908d297e02946948ecb2106109484e850105be3da2a7fd05b05960b7c81c95a51ed12e1636186c1170902963a580a529e301fc05054cf81b20aea052c34f296e)) (q (ReplayFast.packedGroup 6 0x2dc629f853716e158e67bc82031ecd56f623c80ad2801488eade82112445573628c9479095653be15586baa447080c8724b4789764d0259ecff529de3aaa44ec89d11361842539c4bb0a45274e14e828f2c3258c44e6c1bb0bd102964e9828f053a2734052867f0d0217d43a187512c1a58644f481bb0bd258e4b1889f5290a0d8c360943913d627b4ab692f10a6e0ed41c191c093a7029434087512c1a27345a1963913b206ec2f4869f0cfe17dc2fa8743290a50e44e949d993be0a545a349d38376179459d95cd25e21674051840b14e6274c4eb89d90a6e0ed41ff922294e70a5459e8b4114e614dc1da80911e4d573659d94bf2c76274c4eb95cd13a958ee14a8b3d167e2d04ae6c53d07420ed48f74b3b96760a544e84b439686276a88bd1172b9958e6191956aac17024478d53c5836a1dbc2c693c52a3f0c54a844acd8e861d44a8f49cd814a1a04b058201159a2732b1bc0712c2158d605f81a6ac67173c33f9610ac17173c052867f2c165842b18c29d13cd58be29f836aac17029434080712c1558b634f80710cfe173c2505581836a0d94ac0562b820a5214294562993a611d44e8562788763c6aae5c5292b96148ab12c083046d588e61986c1182d489e924920507be489ab0ec127286f50dc8db511784ae587280fd117203d588623680b3280303f4a00561f87fe4722b0ed115047e42321b5c36b2b6950061da86cb2801445e11f8257222d586e3729248aba35744845820321c15746108820b20114a4e94995d0ac330a3c4f856178b4e4f5ab0ac29516912d0e14a8b42ac27274c23789daac23128434f53b9a53e17623e4d3b9018d0bb63e482ecac1f008400e80be85db1f4c176827d06615836566960b139b0a6c14889ccac172b344da828f136d2b36150829d159958260878306ac0f1294663538ba7161762b00c4932c0158160f58220ac0752344ee560188f6274aafcc76716614e06afc9380998f331c7af95ff85a240baafec05b08c557e616882e1206d1ee63dc9562abdb062c2b655e78e8656caa00d401089d578e2c8836d261157762d7872aa89f571ca2755cb821213427e6cfc51f9a0f7c7f955818b1e5602accc76f2b034f146c255558ed6176a9c0cc691ecd4cce3819482995732acacc52bd8b3e15ba944c3652b69442eae3944f0c8102962fe80a4a1ef14fc5a2c4752b6921be1a081a690db03740d34863a5123bfc779841f1de91fde1b29308878718cc1e147dd84fa21b23c5c13902621342052d01700e202921dbc47316c907a642b92a72ac5029605290170f160edc34595c70d1607a4320c9dd052a2d121dbc0a5202e1e2c0f481cd0bee17d434683b704ae4a4c12a82811db217dc2fa868d04f608043099329290a3cacaee92a710ae57b4a8643f1821e0c121dbc4a3014a405c3c583f103d227745ad8b6508f217d410081cd0c261d0c3a894850c8208843ee92d50f521eac95a92a70f060edc71b864d023a0454965852916f62dcc29f83b5244d1f767928f3d07ca3ce2320c5f5290a17dc346827b0402184c14081eb043a2d2c3ee92d50f521eac95a92a70f0607c41db90f70c82442a3eec7430ea23cf477b86f10dca2e021f8c1e913ba2d6c5b2847909460fc2320c3130c5e19321f8c5f524a2521491583e524950ee67a786971e7d0ede2fb85f50d1a521413d922903e2444c140956321c107a60f495c70d1601c412a8257039a17d4ae494851e5657b499441e980e20edc34985f5289e1a2ca4288632b022d4c13d82010c260fc41dc92d50f524a9c25190e103d248a21dcc693289e1a2c43183b887e31a4ca27868b10c609ec100828125790ee62518f3c876f17d4a27868b290a218cac08b5304f608041db839f07e208742518f3f24a2438c91592fd0c820ee434cd5550f510fc6a27868b10c656043a186750ea21bc4aa187650c860cd434c83f10fba21ba1dbc5f5289e1a2ca4288632b02128c3fb41e987720edc0f447f78fee49441ef922aa57b128c79e911325aa4ccc0f84b53854e274a434c48f0ece57d2431c47716a611fc4e8478ba02e01c43c547f7a4161a5c90f400390c621a495a87b3000649ca3c5c78b2b8e1a2c25185fb014a405c3c592bd2b8e094c12b823f00ce4e0434595c92b961fda95ec29f0f151fde01d87590eae476c88a807f05061fdc95e478b811e19d43a895e313ba2d6c14a81b1168a1a2c5b280ad08f2031c3c58809089e0ecc1da943916e5578e80b8751289e1a2caf1940f0946579a9c0c03b00fa4e04a5055f5836614fc2ed929fa53e031aab1c6332ac5579e3a18751251a1bdc5a655e3a89e1a2c2519581289e1a2c23b87510646019c08a95431a4614a432195b70a6e4922ae9c801089d12460b7885488ef124423b89d2ab070a9c4e75491a48e3d3c210921ea91f0374a485475835a0db499a5441a4b63d1c21c921682f720d43f04151a98e13420a7c14f02f605429bfc03524e541de23592caa043039c9bf5017ab8a5104ac1483d89fa4d323c7c3d301720a12083d5d700ca1a2c69140a58f1e405c05290772bc6041cae894752b8d041e3a887430de2086c01f95c727f6041cae9829f2041041e2fd85f90ea220f4182948f020e0c02ae9c29f2be94086afc95e6a02f1e3c83b95e32ba6571c3a1875104420a0481090170dee407c375829f2bcd405e8268245202d) (q (ReplayFast.packedGroup 6 0x361e0088d86974f0a545d35643ac8611bc2408938acc70f7ca8656619ec600c47555181a302468c1ef917490db1d643ab80d910d956163a587430b5a5612b2ec22f011956b6ad691aa8edb1db41c647ff810e591a1f7c7ff07dd070e0e1965cacbf1da41c6565d958a32620e1cac50385596e82982cf2251596678591cd084246d2b2bc0290579595631a83d6aca7476c34991d8aca310847e5564fac9e15c2b20c66d10e540e67b482d12071510ea2196412c8d3e561678f94ac9f15bc26085baac9b1d2c135834d2c8d592e8d28693234559260308852ab5f56bc34b869524b5591e330823aac83008415e54d78c6a0f3a993cf9705a2446a7e9cfd31fce107c7e04bfb8e961d0c394417d8d9205f2159c10b05652fd6b2094d6953f0d541b28367153d2a660e481c504e52a5654c8a9517ea14d449f4a99953226525fac53f15292f7618b8be0955f1da43b68c2e953325fc299894a952b25dc29b8946829b06b454a814d28a64d843ca8733264e2f7254ac12502462fea093c76917ea2a5454c8aaf024e2ae25fad453024a048c5fa564392b211b44a35451835a0d945519451028d514e0d6836528a62a8ab1fc1ad2a092a761b28355153958f61b2835515192a6e1b28355153558c656482972c530d941b38a9295930d941b38ac890a71d643a587570e86214ab0ac65f081d576e1b288caaba716443fb41278d92049a33ec5150cfa574c34095c4aba719f4b0655ab8eb21d5cac1c07d00f6069a8afc0dd06720ada6b3c05f07a52d16156947893d32cb42998b1e8cfb01c433e8515053e0a7452b87512b8e503c500868b2b921b241898769145a19d44f48363148614dc236817c905314dc0bed4012a6a05f4ad5882893d31d44a1c89d38c6a5212429d35f03fd19f628a80a50ea219fc340867d0cf62d142e781bb0bd243cc4e995b7079e214c18e810325120c0c14e828f2bb627a44f68611076a0ac41b1831722be574c1bd4853ab6e1a042e789d30cf619f433f8675053a0a3cac1876913c6576c4f4889f13da1b2430885c50a6e03f4a9a95cd1052214c3e882f10556359cae989f70dfa1af44f784bf13d5574e34081bb0e86220c36089ea968b1a0433f851521e60a3cae980712c6214fc14e89e906c60c5c5a255db853a2282ae9c29d13e1560e14e831313c5534e15e8306a9a30e74a4cc3970a0523fe47f8508a92b0e74aed50fb832e0d42879c28f053a27d23ebc7d7065d434e14e8a5096e3095c12a8eae9683011496749d78e0200aa4e7c9cf04b6090487d49cfa1e609148b548f3848a406244ed4d329a11ed62b988548c8307240e381cb2931154e3a8810f0aa634941cc9349038e072c18345538d0a1a243a8839d11fe4d240e383068a2b145456695828a2b14544ec85150aa606ec479874311061afca4a455391e602943a886410cf619f4ac1889d16e2273c33f85150ea22d0c59d8b410aa60c7486983172b6a086c3da45538a2a154c4eb4b41891e58a24e7c67d0cfe1d445a381052c8214a49c2801f07a5227603895828aa722742a989ce93af275c14a8b4096e3574c29f8b71168e23f2ae9cb5911ee23d429a8611168e2d5aadbc1bb0bd219f433f963c954706b41b2838c8c832a8c28a864091e7145447989d8939f2cdc14a89ceab071454b0648f38d821454ab348878a76162c3fbc3170fed1a3630086070d19049e2e281270e06221a44ec67d0cf61454052889d11e60a5447848f38cfa19ec28a80a5113a4e1414a88f2aacf2cfc14a89d4a92b58544f0544f86ca0d5453b52d1832a4b4299ac12306ba4cda944c1c703960c02738d31d25b9221e41a888699c739c41b0812329292a8e3478515289d24161e28a72901f1a1c5514553836a203a28ac68b0d0214545b285c5014a240448293492c7e1d0c3a889dd015a154ca078b4b03622d1c5b980fd159a2e04189928916f606ec2f2888325e216745c18a8516ee0db499a812519c54a264ee81b12c06203e3b783130a6a559c2ed45538d0214544ee963f16d24a2456685528e7b574c3f245538d161a0428a8b65015a02944808905269258fc3a587430cea1d445c0940f03762d2c965831303621da4364846b0e7a2dcc29880fd2b9a154c3f1950917051cf60dd92cb08d617149a0943909860ecc5bb844f1026203c3f3873d071a1bf41a9872917052036542836d17051e7e23c94008aa71b1c2e2874b0cea5734406879f10a61134090855307fa4af45bb52898a2a0294b1f8acd0d0227745bd81b30d16580c5b48b65015a240448293490cea1d445c087670a76176c421883f1012113c1d9940f28722d2c5b983132b9934a68e98d2923753fbe7f784d91f95145628a874303764b2c34586812512128aa9ac0fd0a354c168d2930522e94a26038963e96a70c2c94445158a2a58fc56695352c7e1a14344868b014a1d44aa18b532c86503cac196470a6a56dab23c47b054e06d418989d72aaa559eae68842aa6b54d43428689014a1d44aa196430a762d1cab35645ac821842a9ad63f0d0a1a2405287512a86590ca078b472b06559c189868b16a611ec3a587432b6a1af41a99534ac870a9c44e5641873a0e6429148ff83960e7435c861091fb23f447f8610ac7f1a0480b563d8ea258aaae6c6cb01fa1d2c3a888250f9a5732b1dc2d12065466e8cd91a296eb2dc45be853316e9) (ReplayFast.packedGroup 6 0x1d9c3a8831715461f8c3ef87cd0fa627bc0a6831d02064fa4155832f04462816745827293df1b24156948929f60bc4a3c832f01f259c413e949f13dd28064d6962c93ff1afc93549ad8e8619f43a583730e5121feb4189ae8f9706cc3e5486da4fe283a422cf33299221fc21d8437240120a62d093bc8fab11ac34f47cb8122163c9df478d8b46215233dca2f052a2ed2246d68514b50ace3ea87ca829b2a3c50041278cfa1d5c3a893330cfe049c04d8099036e053418e81032ade042c43680bf0bf652e4159414d824e19f4999814d04da1e34429414da66619fc09381b7091a17a4adb874b0cf619f498d915d2b0a026433a882904d252dc0a68845134f0a5435f8bab151a14dc5e448458d7e284a0a6c14d149a2edc5018a5b1422291437e8763290520a60db885304e2211409696468f1b06dc04c81591089049e0938103091a06eca10448da66606a633f9636824f19f43c6867d024e06ec999848d17a6062c0d4867b0d3e529c33f8829171a1b24187964d0ed21d2c33a82952c520e345d98bd50fbe171442886ff0dfa2e6ca038bca905319f409381bb266612345e981a92cd227fc5db965f0ed21b24a8387de824f19f43c68743135a4ccc34f964b0bca15cc33e802500fa01fcaa596570cfe2734adb867b294e11ac047874b04e20d3c0ea82b7270a049c3a587430e5220a24d0c5370a622e823cfc79f17522f1c2978bbe90530a5433a814d0ed20c5c54594531546048c3f18b87172a2e6429b95cc829b0a540d8968517222e7ca828bc6824f1d0c2f285730e9619d45db8a0511064af40a68769134e049c36389a3134217143b48829055a536c8958a1b0a7a28d24d1c36506aa268a0a6c9b1145e27d45018a9d1422291405982ad029928165db89b32c7e27e635f8a0493432684b3789f890531b243b48a0b1052281a4d3c9a7141259be0919452940b1da45028a31148e288c3648828ac7f26c452d8a03142258fc52249ada66619f4b26848d135a2f4c14a86bf17a926b633e9333091a2f4c4d689ff176e1da43648aa30fbe541c3c6c26d0f19541e33a867f14561714428867b0d3e529ca838a552c9b5a1c3c6c78d10a5541e3a586752a0e1bf45068a492ae204e42b8807f2c9945762d093d6949f45748b5841f22c1284e3b48a051462284c52786c90b8a0d54a6d4b8d852a2e325e9cbd314a55086ad5964a989f11cc6275333891a599cb1993c7091a1d0cb3381bb2c66220c93587592c9601ac03e807b2b564acc081967326662a3c18782a72cde14c4a10566f83761d0c9658071174e0eac2518457022a4602999c1bb0e86220c93593330d8228e2b25c06b013d4cce9358769037619f43ac874b0cea020403f807d00f656ac95e94e12566040c5db9332ac6758b4153926b0d7e5552b16d26b0d7e59eab0dc16f277957d62d4872cabbb0a9ca105555852a2f62a10c29517794f86371919696a7586c8c9487794720a5c4f548458cfe1d643ab8067022a58d23c6c03b023a0454ad5809e8ddb06d42ed448dac5a58cc3b3808f0cfa1d643ab88bf0dda55bc246878d013602640db929b091201c40338ba7005657d409493e08f1b12342449633062e123443b8b53036658cc3b385db108a1e3442587e7011e031c0558aa3152121de2e7887696a701c424685cf2c662e9c32184a924911236376956f117e19f4246809b013206dc94d8067280a047a246c5cf10ee123418b963290f7107c91a448dac6621ec2468843135d1236246968c90f706d4b1987670bb6212c3f3966b2c961bb6b1985cf06120c743768a8f10ee21ec24486bf0d820a9c0d9874b0e860a54a108bbd17b20d4caee487b89120a9c14a8b5315211bb637685cf1a125a32421c58f0fed1bb6b1985cf108621dc3a183090e961bb40da94210d820d4c1b38a392bba2962376c7670dda21ec42381b52aa91bb618e8a0106121bb2421d6330b9e210c43bc0712cdd210e0da831d14020c243b385db1096210c3f3966a9087210c43b86ed8dda190cb46c0712cd95a2e3a5874304da1ca2429c22100b2214a547c2a7151d21b63a8810b27d202fc436802aad0f1d2cb4356898442019c0ff563380e258cab43c26d26ed21964328672ab031dbcac05633ac6649aab42c29517b51e663cc80c6ad070a5c4cf5649944211b4517529f81c213422ead29f0ba956f614a94ad86162e425dbc31729592e4e0819648951b2e4c5db8bab2b7a2f221e1c053078528065468a00ad031d846bb567f8d7e1b0451e5621944227d45018a2f2c4229124d9c36706ca26caae0c019004a027a3cfc29529022e445d48bb50f3e2f1a485c29512152a4e14b88bc951f0a545c74a8d852e278a545ca8b151a2a4cae08a8eacfb0d54507567b93ee0a5c52c5679892e56c25d3c2a7174d59dea1c845725954cce14b927f13c627b499989eeacdb59b450f5673acea59c6b3989ecaccf59c4b335675852a59d2b38c2a72ce159d61538bc4accf599c5285673852e290a5e9c29517a559be935966f054e59c429f8ba6ace30a545e8566facde294429f8a1eacdf599c29f966d852e279a935d66d24d60a545eb566da4d6295ab35caa3135d58a6b3482952c5159a61b289acaccf0a5c4f849058ea22414407564d82f25932b32d2052496107c9185657802e008c04f42b38ea20acc181965727092e965d282951439))))) (q (q (q (ReplayFast.packedGroup 6 0x4b563bc85e4a59b03c407583892736069c0959404a4235404015939b00b20a2a67ed21119f94af64e482a716614a7e101820f216d48a60e3828ca403005c00f807280bf017c1e84bf186aa2fc283bd077234f0a9c14e8b68a2c357244e882a716b542d652b829d170141de51c829f13a91b1e297896c8a371b1c29b851a818f06c406393c90719359e3008d66a04301cc02a805b08cd406658b86431629403e02583aa9e6f198c2054f338b5e1cba738ce7125dd3bde0878d8925ba2e1caef4edb8e7e1d243774eb38e961cfc34e4e5582060c1a6c0c1bb0ef24b2a6b1c7770d45324e02080729923085410590aa85030a045094c1fa2e20fac8cb4a8d8c4e2a32539c6d514e5220e0dd8882981f1b546b14c038c424b525f0c7092c2d0fc636e83f0970f18f4aeb4aef86ea4d624fcc1912599111e2e08446895f171425749b3970e27e4615852d183d18de577831b17c1041e31b8106936326c44d94be186222f8222bc4571a452f6e98b8bb3976610ac21984191e292f565ea8bdb085610cc7794bdb9dee10e48b84bd5a33245ec2168efe975f1a2c1cd8baf2c29175e3b385d6979710648b74bc9841208548724bb9841a084c8074b91a16a469c10390489117093c44549f9970e14ec4fc4b879822305429a8c0e84a309445c88f3f04924232127c24f170d2ed632f840a97672ecc20d842d24012ece79084151e6d2ebe0119348849f099412782611d652e1e5c38eb904963b6a5c3c263170d2ea6582848716052e7e5cf91ed07ca48225cfc3eb07ba48a25cdd1e107d246d25ccc3dd07d60f9c9144a1380b2284a5cbc6a91f652e56af8848719212e461289114971b0c4418d8bea9717082c8594b8989f638aa577cb0706262bba128c25104964f8a128cec104a24072567cadb06262b3a5c3c25104ca40625a3c43308323cc258dcaf306262cb2580c6490c8e31c254ec4f309d6136c7f54a8f9f32138c7d04a8d8c3e186484f4a358c361884313921e942718dc0fd4a0589f2139c8b94a018a6e14f44b049ff95f60d6453649f98a62306a4f4d5fb166126ce5838b030a6a2c024d8c9e90a6e14fc58d49ad935a486426d9212935b13bc2719254934f1ae494f49a3a52614524d0cc2f06262f7a445cf112202092482d48538eb21d5c409d4c709991f6e7f584e31f8d1ab6092857b0d591f5636482ee828f1e6c0a347d181c214223cfc229025a0dc41a7473d84520dcc13846bb8b06324a33dc0d70d75123672a932d281106a61aa8c02830b527c2db417d8266593a093c1bb0e861d44b3b410b824e19f43a881850376042c445867d01f2042c0c289cd2b6e12340be81bb0cfe1d0c14a81b1062e1e7cac288832c7a597c3f188250f9a06a433d86c1177119ee14a89a10d8e0a543608ba12a6a2e2a0d4cbaf17122d145cb417d976e06ec33f867d0e8619d433d95851106268c39e817d0d8228ca0bec1a90faa05f436080b3142e50044fe473d8d82289233dc1bb0e8641dc33d41a98a6e14c450b410b830a06ec07c867f024e19f43ac87570ea21cf418e810327d2042c0d48025017e069c1a0833904e91cf639e80f90cfe0614adb89cd135a12343cfc675134d1cf624689ad030a03e45db81bb0e8641dc4e695b70cf71d0c33d92f12cfd19ee33a867f136627e20bec76913c627b40be89e6891b03e40c289cd2b6e06ec33f87430cea19ec246948108e60a5439e8bdb11061e7a39ec295036256f45e38ba92a120ed439e448d81f206144e695b7037619fc3a18675144229142468883147614bcb10448d81f219fc33d89f501660614adb8a45139a28845018bb7091a1d8cb2483b50e8619d42279401102614bc3f38a3b15464bc44d8478d968e59120d4c2b1153206a2176c7df0fa62a34176435f8b1a17620d4ca35140a4e120c2c1a901f31d0c07c867d0f1a56140dd8883030a049c3e887db04e6074c1af81bb0eb21d5c3a192cb023e01c46d0845b09450d7e33e80f90376049c3e881850fb6087c13941858cfa03e43c681bb117e049c54c835f002606141598743259617942cf8186830b19f407c878d10a606149358103029a0c3c09387d12b0a54ec1538a9b04ce087c778916b10db109c8b048538206045442947d1935a1e3693589ff03090d7e45f9402856706540ce808d2535061e32f84530815061607c81bb024e19f433a8751140221b43c695852cf60d7c37f888b24d61da45db814d055a1f440c38185056636023c6c743140203e40dd81270f1a220c43b887f8d8249aa3c6c86d24d61da433e86752cf60df437f82750fb604140819673176e520c0a640f98e8649ac33e874b10fe27fc07c83770e5103e6935887f142627fcb338751052a0a9c18b8a9b173a2a446c281230fc61f7c81087cd0fa62ef407c814d063a4fa415593070f1a2f32502c1d504e503e615694791b025224b3a80f9293e2f32445c103140a1f6e3ac87570cc208ec3ff8083034d1f46364830f055a222c3e887db1b022a360c08332942719f45098a8b86e62fea526c74b0e5128d61588a99066e510c0e98278942749ac43f89ff8d7e27be153955490ff1d0cb3381270cfa1d643a58757140227fcb3d887f036e0ddc396827904ea16bc588866104761ffc715808326f2069c0818113176e218a43fc67d024e49ac43689ef10fd28262d1872693df0d74091902110ee) (ReplayFast.packedGroup 6 0x16fc62485c318ee19fca5386c1191956362428a48aa1f065c2b8546d8e1215c29f8c46108c61d2ca36539f82724fc2622c5c50b863112735ce4b082a384a519ca330916317a714c70d0e22184263fca41091631fa622cc35188a1af46234d4b8c464e7a60dc5c30b7e306c2428a409983291c35e8a448ffb156c6e286070995100e201842b0d22185c24a8cc11c5210646a5842f1cd6543c3178d6f0ffa217c32586e308665ad4703550f9be238741d8c4fb00820ec2735c6171cf25abc7164d4b998238a4201842b2a1e10bc6a58e6a9c530f8c1f68e289983100c2158cc12a1e56342178e6aaa1f170c2df8e071c060fb437184db2a1e1502ac6ccc1092a352c6f2c3d919cd352e20184950832352c72093ad1a260b7c2198de519a205bcaaec0472a39352e24a8d4b09e6136c9d68d0c9a971b8c20186910c2e1254aae882b105e205c42e84b10caa08049d68d0d05c207846a54e6b9cf239ac1f684db2b19330620186912d6e0fb420c86e30856185c24a842f086633046fb8e0d197a156c6b686072d525a7c4178cfb10ba0b8432a8d3704025a6e02292b89983100c219842f0d225adc1f68617092a5a6c66a84fb19820ea2b4dc4952d355ade201842b092a381c21784331cf25ad666884fb24cd5ace1ec83acad5713ac706569b87ea4b62b4bc0bb00555a363bc85e0ab1b39e4735955d2a1f5a342584c3d8dc630f232ecd1709e639e22a4c4eb09ee344a201ce850a923a342019697092a170c2df86e309d6150441592bb1ade38d41fa8ce68a93100cb4b84950b8616fc9d68d211d0a1b8c279854110564aec40b8d6f2d56543c71a44039c3210b4b4b8e190806138c2588819105a1524742440388061054727440388520ff473986171d1a5a6c2ad86072d3e348401b958d1d0901e62e285c100f2197420156a58b8a17042e185bf18ee0f146245697892a0f641f483ed19ce381a24ad697092a5a9474983ed1d095a9631496b31ab60f64a2c842f1d121404b5256b38c5201041f683d907563544b59850105c2344ab59c3ed085e39e2b51c777299135563bc94c8892b184c2fb96970c525a8c24a96b50d22011c235869f1aaa5acc2df842f083239e47208081262a35b404f85a51cd216840b58c6b09ce344ab59c2112d65355634880470b7e354421784191aaa350404093151ada027c2d28d4b0b42136c63556b58c52184c6af869704223a14b59c6e30a921954b58c82f10b9152637185c30b7e1522aaec5c30b7e557224ac629092a357c2198ca4892b184c24a96b300825ac2b59ccdf09aa5acc40b84b1199613ec2178cd4ad6713542e185bf1056557466856b199be1a441d58cc187ea330466896af8c5e35bc37187a3a5761e8ab55c4d509f612c473956a39d265a8c2198cdaad475a5c3148d5b1d265aacb5156ad8b4235aab55c42f1d1205acb52c2e11a395a8eb4b80471d26027c04084191c955a5eb5196a51c3210cc65e84191bee0204b4b862b008a027a24ac5c50b7e1a5c97e80c309295aa62e185bf0dc6150426a84f309b633ec67a8e02ad4b5a8c706842f1c315a8eb51842908563a32ac6c5c30b7e13bc371958d07455a8e216968f0c265a8cb52939f006e10ac20a8d211c9e5a9e0b59698ad4b15cc2fb842b082a5a6aac6d58d0a815a8e2158cdead4313bc27a8e78ad3f13f49b2569d89fa33d29cfc4e307464e7c258569b9d1a337c7278d6d1ce512c62e085c30d5212c2b4cc03b2a395a3eb478e19086610bc20c8cbd1c1a37dc04092ad2d2f05ac0b78cfb05be3762b4ac08100555a4e26d8e06ad2301fc015568f87ce10ac74244b38b8616fc26e854309665a3640b882aad0f35bc2a49685905e1feab3fc629075959de03d8081257d59d626a94589adf17142e18d6e896717042e180cd096559c606b802aacdf063429248158da24d0224ac495102a1eb2b36c55f09a2133436a94389a17189c68552af809a4abab34c77926d9593e3b585d8ac9b1c7430e8672ac974c64b24c5f527b556660da9598815f00fc02c80aeac8f0e1c369875caa93022caa4563f80ca58fab22c1bb0bc51bc636886f099df00546775623802e008c050526fa4de07fa793d62305c20b3c7c24eeb9e363c9c1ef8f469d8f3b1c1678eeaac7f18f41e9563da7020f94655562d90ba192a5afcb5f0d7e2d72b14c6d90a51588e7ac82d12051573634092d32b9a0a1aa04c6b305711f6609194090fb253dab10d6230d861afc60a5617ac2e25bc3608998ac2f1b0c35f896c9ff33fe47e5841d1fb957ee96495d7081d1aee35d8a86abe30494a7b55df8d6a1ac43ae55dd90fa08e2aebc0b52581573605a8238ab931a04adecd79289956160b792aca9671c2c1a84331a9660cc2505ca4706b6282a367c6cf0d9a1842aaac68129f954d618293830dae569277bc6dd1ded541e1908892a9b716a42f054c98da21bbaa53c6d129130f149aa819d08cd520e1918220a9031b4ca075461893619fca3054438e921e4aa10c40708d1501e3b88726a8070f14a5a540187ee4ec29f1ce9705a23ad29e4cca91a9e081c73e53bf8da214a2264c4c90ae14d6614b8ae9052a271a999d26b0a7a21deaee8876a033406457f43cf879e535c996c6390eb90c3e10f81e0829b0c3c0a64bf186ce2fc25d3cba72cd94c5e31483ae852f0a9c14b89b6a60f4f4c145868b29ad)) (q (ReplayFast.packedGroup 6 0x259c1fc8e0e893f562c4ac8e331c8e171c2e68e8f0832127c72f488592ce383c44282c30c9e215c43092bb0f6649cc00080351a32568cacf8e2f1cda0f042888e7a92cf189c01c8959110a17242e68cdd0be20b0c93987ab0f0654bc327868f1c3e259c9908e4692cf105472f495999ae0b84007490589de39ea442c2571d1d220635586a91b6e564c7364823890e593a2f6cf532062033427384b78d5212da03bc077104617b42f592a90449208e93986990f5217bc95a82248d331a64939480f970e02f4b1f4735825e06e42d081748e6715fca5588851101155e36885228a331cd439984ad0a32155c41a882288131dd4204465d807a03da2f0c03b176516f609b89588ae300ecb4a44c388d60fea25fc085081d12ee09781b702e512563a093408813167c2f044038e121cb21d3c6d126a9068e4e2848b165505fe0bf846b2b6211ac25d817f03461d0420183a70ef617142048c3b08bb122c51244098b8a05fc3bc8775074e1dec22e848b0811117662b86bd18a9102651886bd145d100e2ce949f031a178a1d3c1a302fe12ec24a846b07920e9c97583a90b3a12e428343a788d6068c1e4817f09760e9c2ce95c287931d0c3a09488874f12540bf877b09761dd4235840303461d0c1d3968f1d2634d460b43a789aa102423083c5075215c20d1c17f0b86068c1d387790ef632142458a44874f11acad8817e834705fc25d84950b8a170c23583a707921af40d185e12596167c0c78c4708124afa0d1c3c902fe170c3bd87750345102632e887c879311ac0bf84bb0b8a170c1e48c350b3a17843bd8c430916289a1e4c3a702fe12ec24a846b079216744aa94d10bc235ac2f194730ef6062c0c784052622119c2e18409090a122c60e897927b910262e18a47148626ac33685991d190f260bf846b0b8656c43bd8a32874f1b840bf84bb0b8611ac3a185e10b3e1674622867f1466068e37086bd1982122c643417f82fe100c1d3857082ff0e9c204845d097612542e185bf08d6068c25f8399078a0f241e3897518ba38a42818509120a15cc2d185a501ca320c55d817f080e16fc2e18975294505fe2e185bf12ea05fc9cf92bf17ee1d4440794ef19c512fe0d184090976170c2df846b1452317425f84071b2912fe235845d08120e9c2df85c31452142425f8e7518fd12fe2e185bf12ea25dc05d94a283470e9c20484bb092a16f42e185bf08d60e744b384c312ea317426084bf101e118423384070ace156c0c781a328ba14324b3c39d074e102422e84bb080612542e185bf078a0f1c4ba8c5d097e18442028e6a874f102422e84bb092a170c2df846b072e29cc5d18967078a0f244ba8c5d098212fc1d3802b101e101c05b92be92cf0e5c2e185bf098625d462e84c1097e0e9c27d880f27e2119c20396968987130c25c8967180d2e8e539840908ba100c23583d90b8a170c2df83f5296a39fc7188e6f096220643fc882d077a4ba42a0862d1b061b9c9ed821d1ba129ce24a840314e639fc2798d1c94e713544c24a498e86118232ec4d52756012c2a4865d0ab6292427984e71cd1292668984db1a19261602593aa92b304cc01549458a92197243ec87d09de13ac26d8e0d0ab6380a43ece0709c613d4734855b1cf1102622e84bb080612542048e1308563a4a2b8c9851cfd10262e285bf12b2255c2e18c4107ea01049d584b914e6530429287490db206540868611081215c222ec5bf0b8a117460484951491117625d84950b7a16fc235845d073a306c25c84c317462514608880f180e14741e68e290c22101495f81a30eba287443e848b185121f62de85bf10fa1ddc61686bd1855301e407846108ce10140ce96290c212ec6b558e069747306c22e84bb097212541d4968e88bb117460d4a4999ce5a3a22ec4bb08d628a452487510e961174a798526949304142358a29079a0e6425d84950b7e149c3a486d5120a4afc2028611002e0eb4b478944920b065c22f8570897717142e085c30b7e11ac25d890518ee312451496a52b1a308a514c5250a4606743a88466920b24145d185c10b8628a451f84851831241625d934108d61d04ad844bb897624145248a291747170c2e0877b18f2122c51f4a298b8617042e29679187d12ee2358905149217142e08c8b078a12ec61b8a290d863132514c46b120a27e63ba95b092ab1dd4a6d44bb8b8a29242358495120a2e8c64583c50b82301c514818f0976255428e839d0916312c3bd9385052a27e49db8bb0980f17141e285c10bd2301a645c5c50b8206ec2f492cb0e821d0c294819d08ce301e51482a718952e8e5d192cb0e864e4430085ff0b8a17042e18c3f09a60f1c010841108c12e8e2e285c10b8606340c79375187e0f1c3438466949324142e08a490ef6322a524c905149211ac24a85c12596322c0c88ba3294e19fc95f8467090a16f4aef839d0b82170c45b8a3f0a3a0f34986875c974717142e08c07143619fc95f9549052a4ed45d154a78b8a17042428a289917529c6458c24a94f12142418a4a949311ac0c792cb0ef6170452484831917122c50d4a498b8230942428a4a930b13bc70949058b7e17044828c230b7e1704ac649058b7e17044c285c51892170c63b839d092a11acb5294a718ca2414233819d26aa29243a0848b0d36322aa53c5bf0b8211aca538c8b09162922a53c5c50b82) (q (ReplayFast.packedGroup 6 0x82c34986310c2a10e4219800d226e109c89a87a90f564ad43c18cbb0c9e43bc6bf8d0d2265355e3e08d11007e01cc0068439214e109c89a843b227a33d402780551aae43bc33392c912fa360e961953b046e099c1a64d57841632ec13e87bf0f6e33b26a7c27d15d134463e08615084e10e40069135086644dc3498d11015e40a2688d2fd0422344269ac1a71a3f04741814d198822213caa94d1199ae44cc31787ab0f06193c686c3e5227533d633185610821335e228963e909f55249da840c8f8310e4006913e8cd3021422a840c8bdb158479b400d887617b4006866928b23e4c28091588cd3003466b85ed087651643e086690a020f948ab47c18c2a3e4427d8f8f1f1a0f9400546698c2a403c28084ff22ae002c8aa400d99ae17b4219842708760f641fc914f1f16451c9d685010c2617e48a88cf522964534005c5110c5e0e4437184db0d521f04006800b07821fec95d87f910d6215c42786690d89335e2f68433084e10ec68683f9086610ec21385ed19ae34366868d110cae453c67c8f8a9a233e1c67c91449a1b45247c48cf98a02403a32bcd1f08a20eb400880132a560f4a2f6c5ed07f217b4219865719af0fd48a145ed884e10cc2f680130cae039444283ad1a2232ac68f8cc68caf335c26a84330cae13ec1708cf9110a343468c83f9229534661ec80cd0f820fe48a647c18d5218bc30e85110dc612d440c88170f061f02686c3f922a133e630e8cd70cae13ec1c885ed09aa109c8189033205a03343548511011612d480a881d0382196c2f9862f206d32569b488608caf10ec2198d0d0c520b8481a45ed8bda17dc32b8cd709aa10cc213843b1a1a13ec67c9147229a452c67383f50cce0e54066861d0d5245448a190f1192933e62f68ceb8bee568264ac5110c5e32522f6c433084e10ec2f68ceb2b4233e2686d5a1229d33ae06685ed19ae135421984271a1a56841ec9147229a0fd4208840f22a2450c2a5843f0c5e144467584b69a1b339c2f6c629084e10ec2f682e11a1a40c22f6ccd7074a18a40728433084e12ac170902d205e10442078d1f0a9610fc2f64d1185c240b22f6d037206640ac81885ed07ca18bc2888ceb99d62062686d0351b8a40b267cd14f228e37148a54cd781ca335a675c7f90779335e7158433297e331a667c55b09a1330616782dd05c23e0a642c6d32a0d19ce009803b007e4f7a32cc2a304970a9c4e541f1883a108c90c4003871206443a38759195233046f18e830cb207c46a78621190a333c6598d990496335c73b85e51cfa4f2434e827d0d26000c5e8858d0ce5335e6428ccf1982378c0b78cea990b3a0c0f88d4f19520e141c4820318061ea495a8cbb19ae36620f8ce831982378c64282bf195237cc95781e104ce333c1008d9904fa07c43df87b72ac6389c219888507e6395a32cc3850712196c32c8d992a7638fa675c3851982378c1be8e830c3a0de411e8719195232cc1368d991a9e196c101827d000619cc3498e7c99af54ec2138e3e9983330416f8d1099830e141c39487059636ca642cc851d0532ee13e81f099170e141be4c8784fa0892642cc850872107c21a8ccf1c7e5a9c73b4c85887234441cf87a505a236ca63fc2ad223531362e5942e865f048c1974c4b8a1a37142844c49807a59c239cc57707fe1764a2b855886671ce419947cb89121f2a0a8c0bd2bbe0542622c6d30ded2a3e2ae84ca940b28145474c41886210bc7904c1b885a3b4a60ccc19085a10e49284c19a43e10cc90442479d96091c7704c1188562202604c325023d301e0b6827897ef189c30d9178974751649d583f50bf2572a5a4c42d087242325a3d323086610ac78d4b3fa4a2106c9234b37966e2d1c91884271e712cde9258f4908364902558c5f507a929ce0e4922894674b7494c4a299b122e1c1f849ab87121dec340875c92eb1ddc18f86f692cf50ec0b84905a70a1a723e1c38707120ab459b42bf857e1e946d4896719d6385c1c287590e8e0e1c1c48e110d3a1a4c5ce82ad171d0afe65482bf0416384215fc9671b22385c67581f10f7e1edc65495631bde25d46fa87c3057e08f43ac87471c221a743498905055125d62138e1692cf385c1c283892a7637d44b382bf04d2023c70b8ca307120e14a9d8df50846382c0b58bce857f385c1c282bf26a208d46fa8967884e32ea15fce17070a0e1c1c48d9119d6091459c8b37057e521c4ba42bf92ce375c1c38389166e0e1459c8cf9057e25d61568da8857f1d3c1c28747070e0e2415f8e0106f60de427387270b5e2cfa4b3c389070a2ce43a7874706a60d6c3948b4892b318c432749058186551c6fd4881873e222421684291e991d3601e8da102ae4b8a24fc49f1fea48642729254893f3fbc27884dd2425029e3a68cdd110211ac24f8d570eae06943a285c70b9a1a8c34b80a704360a2cae396032ccd029e4828e8f11021d3424f8d57014e17dc55884191c8d1d364408cdd0d2e1d5c3a2846b0d46127c6ab84010e9a064c0cd890504d209b46f4834f02ea2a6a482ce8f110210cc66b4885809a59fa440ce5f110a383c66e952f1cbe24144428e0f093e355c38f803719ba0b0c30c838f07461fac44089591c8e565c6ce86a71d1d256620f8e8e920b22144828e0e910b127c6ab85f18c52568224fccdd0c3617c424f83d9110a256434b8e5e92b3) (ReplayFast.packedGroup 6 0x333e03a83d9199e383e0458bda999f1a4c30a86310c9e215c95a8ccf0866321c76e4ccf8cb610cc76e4c9187ee0fd402d83992192400c0e28419218e15c470744e9852e1a4c30a84b707ea0f6412b84e924e61eac3c186550c9e18c437190cc89d30e6402d83d907ea0fdc25b829709d200ec34986150d3e333c86486311922193c015885700fe4ad4882827d2589333e01a839900b60f641fa83f7096e0a5c274803b0d260afc34f8ccf00a23dc464892e50055333e34983f70d3e0fd41ec86310ba2215c9538005083209f45d78c9180e223b25d7c03b00b60e642b8802b00fe440a274c2570c2a13a497e92731d9e3c5c01686310ba2215c9538005083209f478a8c911db913a634986150f561e0c32786311c1e432214bc3f707ea30641fa8297146a12dc1fb83d900b60e6401d8e27005607242748baf00720e8c3fa87b324e608fc12b9118975f072434f9209243e38a434a93b5117a21ee239895a89d3072434f84e9050e0a143a1818f259621ec904921f0d2a22f4244899090f7183c2fe8baf10f513a63078e2910f613a421584ef249113a626a925b09b213a492b8ccf24b938a60e4869f2412433c90f91070d2a09f448d4e27810221ec9048d9d9c22487a43dc87b1c221054923487b90f649426a7c0a525490a5e02d83991b3a071401f802b052e4e6c14592c3050a1d0cb2a822b299219f214bcd4f096e01c414b4e15a7360a2c142822b0a29382eadf867c983330647058f4e9a9f0e6402d81c5007e00ac1fb869f096e0fd46a780711c2a382e60c8e0b1e79385603f95a901022ba471e8e11885638526a7c69f24a201c487689c701863d3c03f95a91a9e4462705cc1908563c7a6cec3f707ea41a4845842b213d12de1fb83f5096e57446f1842b0bdd32460e4808b0055306e0b792ce8bdf17bc1058211202517be84f820321d912de1fa8e0b07ee08041ec933f263208f43098c91096e08541058c1b21c642c486f869302361b8c7ba803707461fb43f7878310ce192c2f7964d217a4ebc7694c1b896e082c10a8c9104020fdc6ce90b902363dec16f90c3275e306c76c4d9d8856324225bcc9107ee12dc876842b21c112de64882012632184c99f83f51c160fdc1ec8209096e49448cb811b1fca00dc1d187eb256a367416f91d89b3b4ebc1338f3d1976444a25bc209192212dc215811b1b3912de6488201263217dc30983f51c1607141ec805b073210ac7fd803707461fac40b842d082a10a47a7924724ba02042b88dc50822032492b854b096d324610083f507ee3244104820b22f2046c7e48e111c2f0b7c8dc4e15883247fa708d3af18323c7a648c3f507ee432486790d11922046c7b8820105be42ec9d78e0f88663b3a705c2012632382c70790cf2726046c6484e0f8412082c8bc921709e6046c7e44e0b89de383c104820b03a2046c7054e0fa726439410a811b2165382e2778e0189f23fca1e5c399050e4ed414282890ea259541e5939a9bf70a4415089ea9beb16ec2db8df38ab614226f7d4c50b7537a60be85b69bc7378c801820b20d1378e1088203219d375e6eb82110406436a6ebd0810416401a144c607051137461058ec89b6f0a8c14882a113e536ce6bc80a0898f10ac8d243cb87320f2c0848527098e18426d6cda91ffe082c8254da984224a7a6ced1ab041642e26ccc6e320953656340810a93730c4c4dc4d91a492256486f4af386262bca6c1c27900fe09c26abc2691205347e3a095609a23085410790969a1b06bc2bd85d8993b0e240dd92b30bc6158c044884e9467040caf747fb8a2a1a723e0c6dd2c111efe1fc80728c9b156c4d34289845a2242006c00d087219341ec8433226e44ec89f861507ee44cc144800b22710a2621c800d227e1934219913707ee44cc317913b05120f6415f8dad087644f421391350ab619a4a6386e30f7e02244be840d0c0e10fc26884d309aa143c1de87fb105e151a3dfc00d0872109c89a843b227a36b415f8289086644dc2ad8669034e4b8c08a8f8505b244723dbca3327390a260068439086644dc0c7864d057e109c89a913f0c2a1a4c3db90a70f82126496493b7051232749ce95111a1a4bba144d2c900b2063c0c687bf051134369db831d2a211f060068439227e1edc85386930c2a10ec89e8433226e177c3268427226a1f0464e845109493276100913f07b244cca86821b10c24da481447b7801a10e489d86930c2a19341ec8433226e10ec89e8427226a082c318864f10ae4ad495d8cbb21de022c6bf87b722651f0689d85df031a0afc02c83f7226612943e0855b227214942888a4305422c723e0c18f031a552414493b50f7f07ec31d8d1e8f6f4ba470a8511087e327489c464d801a10e42139135086644dc3e0864d00361efc89d808b21de004c30a811d00e644743db81e7214d1efe2138439001a44d43268089010a0afc6d681a72276022c00d87c10c2a10cc89b81030f7e429c3db82888f7f1f040068439084e44d43268089010a0afc6d681a7022a447404581e721dd1ede10087b719ae087410d9133223a40a41f286eb284e4bf23dbc6310c5e429c66b91328c9b003421c8d11214e109c89a843b227a33d43e08433226e343497e90291aae087c88e81e721de199c964897d08aa360a0f3c20b0d2618c430a8cbb04fa1efc3db878303ce0c4c3264d0d8f82)))) (q (q (ReplayFast.packedGroup 6 0x2e1c9da808b08be371470783f7042e0fd470a821122f2465c21591aa9c2b413481e842b2085383e37a83f70d3e0c643fa4dc580b618f499895230dea333c10b83f70d3e0e646e29591251a01b401582d525ea50fa6e2cb31163a28cc29a853116562c54a5193729b23564494682d5287d33b63bc93d889cb419484784e51ec5333e0e3802700092a365c384b726b128d651a8a8d265532ee01c8cba992b325434b95ba99774fe41d14c95a4121a5490f47bb8dca425a263c6e524b50a5e8c984c722e9085e038829726321bd402d85f526624cfc0e283f70d3e0e643fa8ac9042e12dc0029359138e03fc64887ba959356bc373928c842f0e6402d81c5263217d49988b871466324437a87f5267e07341fb82170f772b2418b87bb03a1085e2fa8a33170e079410b89c68feb1fd495e4ac986a62a6ca088d49159132460db92cd023d1eee3719169232e4ebc0618efc842f016c2fa933107321da418c81d10f76045c96682168f770c643b4811f036e085eb3587e30f761b8c10b47f585460a8452b47b1831e047a1dcd0b5053e550a14bc21f267e1fd4136811b07ee0a5c3f982df287d0a5e3fa826d00b600fc10f811b077218f499887b104d24ed43db811d07120e640e281152b0600ac1fa83f7264a4e7425e80df06921a7c5d78859052e0a84b3e4baf94720a8458a4859a8b613cc2778faa87972a6c5988a6d164a2c54abb8b2a87731fd4134805b007e087c3d881c507960a1c2fa83b88feb016c01f821f022a04743d881c507ee0fd41cc87f5045600ac42c8bdb168f51ec964488185164b0c3a893412ca921661c4863d04fe4cc4a6387010f6e2164232473395362c744e38a6d15f62c9458a81b10e651fd602d87b1276a087c98c85f507ae4cc42fb803f022a04740e283f707ea1fd414383b98e860ee23fad3b507321edc5ed87f50056131420947f5871202d404481a68fe749ecb2947b1843e2e1c25b83f70d3e4d623c0cb330d7e2cc2274c53b0a5a2c7a1dcc005004e008400a83f70d3e12dc02d839926b24a6c14393b50ea20f5c3778527064a03843e04297843e4c642fb933f07ee1a7c0138021002a0fd402d839906ca29b4a1d829706ce2cca14bd30f08220d545ed8afb04d25382121c4eb1f8d089613394e280eb13e42778ff4800b01d41dc842b052e0ee434b8b47048601d430c84b707b2016c1cc84e9202618c4327885710be4a9c3f9842d1d960894811827d000a105421483a32106427426c8571010242543058dc489d30a5c1dc8697168e01d430c84b707b200e427487f50fda1ecc3c192fd0f02193c3188ed9044a42921dccb4704860a5c03a8619096e0fdc1ec87b1211a438c01c86311102193cab2928d19221fd43d992fd24e62ebc1dc4c918c320e8c278811b1fcd22061fb908d007218641ec885f10c21fcc3d9888124e62ebe11291168f63186425b83f707ea0f6434987b1201218c43278857256a4a9c004901d044a53fa3d8c61904ae00e493987b10fe613a25a3c243052e01d430c84b707ee0f64ad78b472496421c6c88257007254625a3c3f72b5e090c14b80750c3212dc1ec842b2132439c01c86310c9e32444308f490f66089480f92728487090c03a842b052e0fdc5d78b470dc6437a5a3cbaf052e090c34980750c3212dc1ec86310c9e215c95a92a700121b8c1fb83f5168d2ebe14b82430d2601d430c84b707ee0fd41ec865510ae4ad49538baf21be00245a3d111044a2d1a004c24500112ebe03a829704861a4c25b861907b21954277885f0fe6215c95382430732016c0e2803f00560a5c03a8619096e0fdc1ec84390746107c5d78ed31e5a0014045827d1dbd2ebe1cc805b038a00fc015857100fe4364886827d0009090e1cc805b038a00fc015829700ea186425b83f707b2090c871924b0c621b8c328885710be4a9c3f9888100fe445413e800509d1220630c8f3f006613a627783a285cf087c37a42438732016c0e28075048610b476c8571082a4372121c2970d2e0e6402d81c5007e00ac03a83f70d3e12dc1fa842d048615c403f95a90d2e1054887827d09d1090e30c83d90c62193c42f87f310ae4a9c7a48bdb1102022c0428ee1050a09f45748005043e0e8c77f84d509b20b9c7a1864d1ddd01d614b83f707ea0f6402d839900ea43449058631048644240e482251e4232445d7906a992332542e84243852e0fd403a90d10c620fdc90584b707b209f4121906b146a174411f885710c24a9c3d9800524e5090e1fa807521a209f414b83f724161a5c34f84b700b60e640e2803f0056324479080c3048638544f94c918732016c0e2803f00560fdc34f95a909d301c45744075852e0fdc34f83f500b60e6434984e900ea08f412e8245192250f476e81c5007e538c01586f5258e56a4a094c9187ee0fd402d83990392089475d8baf807e383c01542258392016c1cc803b2d2101d627483f707ea08940e4807520c22ebc643c41920bd089625b82970d2613a4648861507b218c43278857256a4a9c00483f500ea406a004c27d0cb633b40048224975f0fd41fb906100b60e642b8952480eb0a5c25b86930c2a0f642748c910c62193c42b92b507ee0fd402d8399038a00fc0158075197615c403f92b1199e10646438bae999f47dc3ee910499771a4c30a83d90c62193c42b92b5199e3c5c65d8e0f2209) (q (ReplayFast.packedGroup 6 0x47c2939325202e4f9c5d48465193a04ec42285dd0b5636a264ec12f0abe17943ba8e2e9753114464e43efa02e4f9c5d483ef102a4c749cc4ba99a122ea21f7d01727ce0fbc719cb2b054e27121f7c7f51c660a9c4dd81b507dd38ce5828afb062e0d54abf4e319f760b8482d4e2f9e4e2a7c1be8ee5084210dc8e74e2985ba0b7c1658f529c4f00fc9d84e09a8f6348c1454185830a16ea3c6ce270546001470493d325321b74339963f276a18f40e3805b00e6405c5d78041045a18ac3c64e27800a38249e99299021e1b7429386732c7e4ed440781c707121e9c02d83991c4e069c0438c49023e0c8436087f49c4f047480b93e904524c7270ac411108938263398389000a1e9c02d947b1a460a2c0cb818f277600ec02087211bc6128c7044dc5a0b2082c8004673800a2e1c02d80731b8a19ca704c42d2ba1371601f80411bc600ec39084390bdd19ce002867326b21ddc34b869c8ce719cc6d6caeb052a2722339c6732c1936a6aef84d08ce7016c0028073007e00ec6d48dad1b8a19cc13c835306e617847048e0f9376266c29f95d29c1306d43b384890b1a176442587e7062e0e3256fc29515bd19ce02d800500e600fc020803b0ce609cc6e8d53b108919ce02d800500e636b46d493590d2e19cc34e85ff0e821dcc6b485b727fe16ea6e2cd6b138936b6002935924020e640dd877b199e24162fa8601120936a602d800500e600fc01d827906ee367635f85e09b231dec9de4d6b852a2b9a667d44b290932ee2478c878a7e0c5cada45e18bc2272a634c37127412cc618286dd8c721b746b44ac9a5c605ca546c1352cb90fbe3b586430a7e0fba4efc1af0af64e2a4ebce9108723362471c53f0c920fba43ac6390da235a2437c00307d60afa3dbcda92bee36b2390c72104063742390ced704223ac2380c58d0b0e2c6234bc67f13a5178614a8aec8aa7226414a88e2896f560cb1a43d78c4e32ea17ec48b08e226f217cd47b07e259541eb828b0c725192140cf63059e3e3a10bc2a114b103e64e4829b13bd025e17e886e80df1b4ca754005951a154c07c821707ee0fd41ec8281012e1a5c25b820100de08742f08ac9000a306401082f8896f0fd41fb8097042e56441408a8d01f20f6408d8ac9287e12dc99282cd24ed178610e947b090e122c2388a2a812f03e408d8096876f0edc4ee42f9813e05ac6b540c593ba52345bd4097812e08041fb869f202e016c04b84b70c7a4cc407c820105f24c9414085530712333c10b83f707ea0e64062846517b617843db811d2b0600ac04f94c704fe09c40b79067042231a2062c4b70402333c10b805b073203149ce87b7259209cc2b884c52641031625b863d01f2080417c85530712333c02d8399017a4ed4115954900da04744eb409785022a342a980f907ee1a7c04b821d138e2b6406280c3091211cc38081a3161a10bc34580bd08ca4ed49f3954904462bec20496ad166629b44ff87d88e03271c244847303462c3434580bd08ca4ed49f3954915f61024b568b3314da1d8c390409785022a342a983f5042e28d41fb83d9000a008404b87810e0241ac20a90828e0310ac643409780421e045ed954b0e02025c2158419085e3efc8fe816f05b646ba04bc097082a32ec92084f11fb9025e86880971f951c063808d9c8f0351ecb0a87808e0310ac65d925b09e23fea140c0710501025e3188035012d0a0654680f9042e0fdc1fa83d902360a0425b8ac91b890a0607c8d91022a04740108b310aa60e2410b83f70d3e079431e8875202e09cc116827f05021c04a6387b708224afa6e2cdc51c122cc4546855301f20c2410b83f70d3e0fd41d984b728f6271c56c8b0d04f202b41a981b12cbe1f94400844b07fa2f6a704c3f70d3e1fd26e2c0f902362cc45468309042e0fdc34f83f507b20c846c09017253209e425b835315922cac98595989b232cc42a98ccf042e0fdc34f805b073201b40159017045609ca598c55301f2333c02d83990076047408a8b31005656ac6bc4b31842e03e408d8cef16624c941fb8cc6966303e408d808f151a154c184821707ee1a7c1fa83d9096e51ec56489c7161a02b46c88afb16620c843fa83550ed2031a6c8c2290e7a09c459983531c112cc61fb869f161a02b4047830915f60c946c08b2b06aa1dbc0634ac9946a5644ad78c95287e13c465d4a8d80e20fdc34f95c48aa703e42a984b707ee1a7c038935893d326bc14a8a9091031f04399c0e125b9154e10e8b8681f301c407c43cb883e461a07cc3f7042e03e41e283cb0f6e4a6497780e10d722e1c34f83f500b60e6498e9017045209cc01d93c10c56154a1e5c0f90dea0fdc34f83f500b612dc00283f102121fd49ac83cb11024d040c78741023e4b2c076873313d22ebc595853b052d1cce57b928c87970e6402d8ccf07ee1a7c25b82170dea03e400293590b96042464890170042312425e84c5023e4dcc0c78285045236441e540f98dea0fdc34f805b0e66595434580f915191cce3998b31042e088425b83f70d3e4d64a3d8781a5920a1a399cb31000a008400a8217044212dc37a8ccf07ee1a7c02d83992536405c3fa935905160a1c0cb818f034a08a408f8c91189203b4564878128da1cca598c3f7273a2cc42328071170d2cc637a821707ee1a7c1fa80711b8a56bc14b8d11062e2cc26e2d39d00e2) (ReplayFast.packedGroup 6 0x14447c3492d89aa00a41cb8019073a36c4906419b83361d72180c6d30601242e087823d0bf60064952410f8736043c047839715ad1e660968348821f043c2fd80190f324ae247bc21517151e660878025072e006410f87991e3645d4050826d12591e663cc8071021e086c10f88f711522b544858b7095ab086c10f85fb26762b5477c4b7195aa45923ccc10f043e0e5c1cc8eeb23020e2c3cc88bfa3820f7c8f04799821e17ec99d43dba44e0f6c1f4922c8b0f053c0d587988afb274445f41f183e247ea087c397073638bc7078b71021e0dfe90a923d083e4962087c625072e0e7408785770b0e391c4b1410f8c4a043c1bf857d277a1de46d7896d0d7e25ba2bec9970b02261a087c019004a02843128397073a4f1c1bb89870afa043c723c0f30a09175624481b30ba92dc67078e2f02d62dc41cb839b1c8e0b6c7e28fd7083e3fd2723ce0f1c5e05bc1cb839b1c7f46d48e6841f23c538f637c88be9c5f009400c809f1c1f0e5c1cd8ad7a9862b5c8fd84271e3536be1cb839d0b56140a69ac3210575348e01480191b612dc61cd907d072e419420f909895e7009400c8dae95af107c56b492d872e0e2c8da4077806201da485c90b2bb60d9c1aa894f1cb624b256bc4391e6125d6369897495ab0c2c18b8923190a252a569c62724e52b463a48728959f06cc9dc466587320e6c3324a5d81e64dea4e8c399073619fc24d8460936b167c40742fb85f607f2434c41f2465203e1cd839d2ab51f163e285970b2225a23e2c8d10b1223623d6c22904dd1e9e04793b88e7302449dc47378b42189237cc68b0df11c0e1da93ed0a661cda37cc399073602f423446e987320e746954673873a14e429e852f132a20544bb46658cfe1182312c12f28f90dfe2c9857d131d0d1e08788d086070e5c1cd8844821f043c0978963025a24bc0cb8121060625a4458876f036a1c0c1a3895108fa1ce21a3c399073611a4345867f12220a644b54303860622c21a1c2a712d50c0e1538d9112d50be605e926c821f1cbc4b783670e5e043c4b481b925aa585a087c72f12de51f44b18397073615e460291e6820f0b74819409786424f0a002c673020e555408780050ce60be433281070d2e0d1c1f78c0907121e9c02d8073007600fc04b818f023a06ec0db92d325320d0c977875d0ee60c0c312837f28d5189619b946a8607088c5698adb136a2b5c52e8add0a7e123c1b6848d20aa0cdc56842f98c721b74a4282a9a53251ea04bc05b000a01cc00986650ce6041c34b834707de0e243d38625012e1be4aee4097936a1e9c34b805b00e600f401d8c0915ba025ca0c8ad6812f2b6c56983470a7e537c04b8197101e02f456a82a906120be4567409790961f9c41f87d3020a0e2496992b325321ba4568809729720c0c52e830928e91ba61ad86ff0dd1189608380050d2e19cc1c487a707de1eb4a3d83430eba1dcc60480bd289619941a3805b00e6004c312803f008200ec082810f053a27144e587c50cce1e323e2c2392972383a3d6c665000a1e9c33981070d2e0fbc02d862507a658fc2ff95cd0df250643d6829d137a26ec4e289cb08ea58ba3d6c05b000a01cc01e867318120414163c309023d043e33280050ce6041c34b83ef0f4e016c087947b1c120f4c0548197031e01cc2ff8639007600f4ae686f928320b1c18482f90c6e2b3c12a862515e621a44dc42c7858e2b4c56e8adb15aa0aa456b42c784a61894163829d1389189614e89c8858f0a744de90f713750aa629f90f72bc60d4c0b88a5c821f00140878625055200b49d8410f87de1994087831715b5043e002867318124a6418481070d2e0e243d386dd07de0d0c3ae8773068e54040878e2f00b60e64129825504ae0b1c7888c9106fd0b1e18492ef066e3c42154c107000a19cc3d392990dba0fbc1a189ab1c5e1994347827b13a2046c99282a904ae09545b882cd1ddd0aa608d81cd15a62b5c56d92730a7e1eb43e282a9091e0b1cabf49d1820e0014717869f19ae4ecc4314665800a19cc083869707de0e243d383b31a464a6471786dd06861d744d5875f0eee34d40e682110cc9238e0db94b88ccb0a8434f932901f211ac4e888e313b50d0e94c86dd0d2e0d1c33283429a6b00140838d231c5e016c34f8073015e335c020878d9d7e57921a1c697068e30241c487a706850d1e997880f25810d0e4079299021e1e3411c8343068e34d2717c03b27612ea61508a3687df0fbc00286731a46203c08386970f1a4f9cb1f805b00e602bc01d803d008209e44228d1908a212eca23837c91c706d447143ef8ce6041c0028d23101e4a6436e963f0d2e4f9c604838900b601cc057803b04f22ea435092bf288e1dec71792b30ac60fba717c10f036e06125d4c0af00b601cc01d8279101e302494c810f0dba1a5c9f3963f07121e9c24d93a30ee62ea40ae81849a47041c002867328f632769d1877b2c2130269e9947b2ae51e3600993b086631bfc1984107800a19cc71383890f4e016c083947b1c1255cc1e98d23032e063c0ce86010c720a1c9dd8015007a405c11482bd0f821e343778c088f1b30243bc84a724ea331a083c0051c4e1e340834ba9821e34d498e852687df0054009815d0275041e02d800500e6010401e803b002a004c9e99299021e1b74339963f020e203c71383890f4e0ecc1f781bb2566))) (q (ReplayFast.packedGroup 6 0x130e1f583dd23890dbe261879d0aa216a405985fb00321ba41b792b912fe144e19186f489871e742a886e912c2130c2be851311a515f649f839707320e6c39b857d12e627441d0895307fe47ac1f291fe89871ba4261479d8aa21ba44bb40b38aa202ca356c3ed23e515461cb8399073a1ab42a88679084e1e7478c46ad87320e74356860308423d0c2888f2a8f3b1444789477f92be19b44ae4679872e0e641cd839d0cf1154621c841f0aa11ab61cb8399073a484c28891f48bd325442d588ce8b67052c4658939278e27443d6894e8b63235c2d587a08aa30e641cd839d1e46144479740b38dd202ca0a5c93b0b56232a059c39707360e740a58961016625dc2a888d30e6e06e44b9857d13a217a44a9893f07fe0e8426d91f88afb4f1c4c08397073a1be22a8c14b12c2144e45a80910a25130e4e6897b054e22d220dd679092e2922059c14b12c202cc15585730a7614e44bf893f2732249c20d88d306ca12be28b895300e222d4474847d0622566220dc14b12c214ec4bf80b305564e64493839b073a106c9cf82ad1261106e2e7841b0b6616c220dc961072e0e740b6920c86df1afc4c0414b82960dbc4c083530ae6106c4bb85ab0b3a234c4b984c3024a254c1ff934b106e1e74a7b88b4883702cc0a5836f036a26041a98397073a36c44b982c505a21424a84816d0fca234c3cd86ac86df0d4c2b9839707360e742d785a90b461424469897712e603940d7812517661dbc9c5414b829625fc20d89810b520dbc3b389768837052c35f897e86df106c46985a906de25da0a5c41b11a602cc2b9814b130216a42d1897712e612bc2a8414b8556052c9cc892682970db41cd839d055a0c2c4989475273e1f944b9879b05a2052a20dc0b30ae616cc2d585a5130225dc4b9839b06ce145c4a9846f07fe56641609050816724b437480b30836234c52e85b30afa0d9c4c046f98efe25ea2bec961104621cc39b897307fe254c37c857c90470e5c1cd839d104521ce4b085b3130215cc306802907360e744bb85b1036a145c9cf8dbf12a61bec2378873057a003428945b3872e0e6c1ce85af17c225844b985b30a2e254c1ff8823a39613648d745b38c1a4f1c4bb853b12fe1dc4014835512622b545774555932e14b44b7441b925a02cc2aa839b073a106c41185b309aa14b42d88997273e0d6c49945b3904624b420d85b306ce25ba2d9c92d0166155420d8a5d0b65208e49680b30aaa106c2d985af104619cc2968947111f01c445d82a111d5208e4b485331276182603888b10542239a224c1b512d6208c243883f101220cc304888f12a24f54224488f8df221da304c3ff12a21be44888299116116ce46c852d11a20d9c47085a311ae0d5430488c707fe1c2c46793771c7915562d98555278e234429781bb119617a444b82a711b515562d9839707360e742aa88e112de1cdc2978531131e253c4cc84ad0ef259e44af83ff23f23cbc21c86028f5b0e5c1ce852f0efe25223d0c9630a5e250a3bfc66d1359180e1cc839b073a180a2d9c5ab0b5216ca301d23b0a2248922d9c8e10aab0d9c20d436f916a168c4b981250ae60e5c1cd87cb01221224447836985b61e32059c6e9125a0e6c059860306d225842d4859d130225cc1b784c312a60ffc78280911169130e37c89d1122622d414c897a86d304f41b284d500520e5c00c8369098603dc7d54513872e0e7427784db1e31130e0148019073a13543bf40b38dd224b405984c30b66106e2aa841b0a251dfe1b484d901ee3eca2d9c13d07360e743bf83590b6624ba3bfc13d07360e7429683590b6624ca261c13d0ae60e6c1ce896112ee19cc49f84c306b224c42d9d39f0b65130e3b783970732145c4a983690efe25cc09284c313bd1dfe0d7839b073a4e7c498812308de4e2a1b4c397073a137427891b281671ba42b9839b073a02cc301897712e606bc9cf85a3126226041b48ce28c0724b41cc839d0c06144c3bf851105ba3af23bfc2dd1d85180e1b286028cf347e428891ea8c130e6c1ce86090a220b7483d460987320e6c16e906c8c07155420dc421072e0e641ce91b30a2246b2059c6e9125a02cc4bb83650a26024445d40b381661ba420d855192a6145e45a86f9052a244a20dc92d0166106c1b285130a2e024445645178df20244450441b852a0d9420d80a90ede06bc092857307320e6c1b4938b08d6118c456451387320e7478185111e11106e28985550ede06bc09285c10f421dfc382883f0aa2106c686451387320e742898517237d152e1b6876f035e04949c5836981ca4dea059c54b027a1ba449685730b6e12bc4bb83ff0aaa049430685fb0c12180c0d6836906b223f4499870b26ee264c23880b30f5a24622aac39907360e748de8511239512be23781250ede06bc1cb839d0a1203941b2938a889315642aa873b0a221122059c3ff236e19e4059880b095e20d428985549a470ffc9a5492d8dd224b256ac2bb136b0c84622492d925a36bc4da896d12c2348c3068029072e0e6c3c682e105ae2b5469a8862936b24b46d789611a460e5c1cd86e1140214d449d89692c2e1c949e389b52cf223444b188b112a21e3404883ff05c23a926d7cdaf02364dea0a5c1ad024a052a6d8c39b073a4e7c2d2837c9b5f0e5c1cd8b8b90c60b5c3c64b7187320e74818851120552b561cc839d1f1a) (q (ReplayFast.packedGroup 6 0x1a2c539455187ee14a22a5c403039254042a59657038a15422a5c743277a07140e4854b0aa34a4c54c85148a9707140e4953f2c45100e20188f1053a227a285c8f320b5100e2018503acae2a62201c5030806245c28585731b21100e28585730a06152c2c68577124224543b984028a97142c1bb858d1241142e281833306a60ddc490889f0a161afc48f86c30eee243ca7389172b3211ac23e92d71219145e82b82cf2259142e0e383170616247c64289088a07246c153889e866707140e4827085e30ccc178441b8272106a276c6850519135e0208ba2895f06e42d58172895b27244e0853513890fbe1fa83ef110a08821ddd3870775127e6168aa50b0a308a23ad3d308971b7444944498c62186c1038650888700dc3c283a28837072c0e4871506a10e7645188c3114a5414459439b835e163c2448738873336dc9ac434386ce0d9455b40b3975e0a9c15189be8053188c1d140258eee1bba00cc029004a0064059823d01420d0a1cbc74b0e550dbe385837326ed0d1e60291d3237610748f3434392164a3a186c619088618bc9c443038cfe1a72152c7751105073e6ca869c829716bc285410f86ce0c5c6c240b3821e00a637480b3072e0e742818019029600a415280b3060659a44b481cf061a265a0e7c2a501660c0cb348969029623640148019101e261c2bf81ce861b1f140e74303861a02cc1cb839d0a060c0c29882a5068616ca186c14b00520064186896d01ee127a152c30301660e5c1ce852d0a6a0a94281896c854b0c0c296814b01660e5c1ce82a50a062342152c3470af60c34181852d0a6624ec03888e70296183401485fb003203dc95c839906de0aec19086d32ad622c4152896a873302cc1cc839d073614447f582cd21210e6e7e782cd20e50dbe0598399073a45542889144868f06bc181852d0b9e02cc1cb839b073a140c4b1939f101e15a4497855526860c84a828924860702cc1cb839d0606140c4b0430d873a02cca4c430381660c0c4bb81bb0bca4b543ba897f0d7a2602181c4d50296234c01480190b16073e07b80b3072e0e74186414b81660e5c1ce86250836052ca7281cf12e625844bb857506060c369318fc709ba483a181c14b083602cca7281cf06de01c44bb862512e625842ba8303124e23a4186811b01660e5c1ce919d09b245da181c07111d20c84369956b054625ea0e7c0b329ca106c312813d039e112c0598397073a14b42978987128e12b403888eb06060c8418a84d723390c0e47580b3073a24a4186830302364672181c397073a046c26b41cf816653940db8625072e0e7404b81cf0a5a498c4c384ad1f8613b490741cf8166539420d813d0c1a00a42fd801912d20d1c4928533127601c4473830306ea0ddc49782bd257223ec15681cf16e10c0e20d80b329ca25a4299893b0c4a258c2aa84490ec215e4059839707320fec458846b093206cc4a880ad0f4e0c0a224c41b016618944b194e512d215542bc84488297106c0a585b30f4211d424f834392d222c44e68342893f0e5c1ce920c88eb106c3d080b308ea14c44ca93712c2d11d609e844b868e05a4181441b81660e5c1ce8e46829725fc0598397073a1e744b08a0112ee24fc9b889cd0df22602059c14b083602cc22589470ce625a425785168897112c0a586e908362a5423a852d0a6624ec2a5849f08d61994b21454b90460c544ba88e4893f15cc3b781b50bb2212c3f395992a12576c2d7894e88971ba420d8475089614cc4a482a71151112e0a5899308960a8c475444b8296106c4c984a902961ba420d8a950646251c23a80b3004a0064241844b013e22b42a8444b87320e748bf85112321106e01280b30032027c257860902961ba423a852d111d052e20d89cd0166106c4e886e908ea009400c8af3013e04f439b85b10896052c2a5893888971ba423a852f08361dec4e880b3011e009400c809f027a16ac39b93d90b6217a4458846b07fe02b41da81b10f92112a20dc0250166006404f841b093e1ba423a80b3072e0e740b585ab0afa483449d441b8b6a1ba423a80b3004a0e5c00c839907360e7404f813d02d616ac9e3920d12d625bc336860307fe106c2f445b5893e1ba423a80b3004a006404f85ab0e6e263429889628b6715f44a58531127515f629b86c6893f02cc0128019093e16ac04f449f8166009400c809f0dd211d424f80b3027a05ac39b85b10afa14bc2a585b28afb25ac15388b0893f1ba423a80b3004a006404f816b0e6e4f1c6768497093e25ac03882a311cd127e1cb839d093e1dfc2a5898f0cda262a2a5c39b073a12b41ff867909e23f5228bd5c1016511d6059808f0ae622844bb876f08ea1e744bf8317095e234c35f94530afa2602257c16b26f511d64508977016615cc306802908ea145c15d8927095e0d541b2893115de234a28bc771136911d64bb85730c1a00a41cd839d13020d9c28b8953095e249c9cc82bd273e25cc45688d30b6a225c2a58475127d22b60b58165012d12be28b8953095e0c2c49f84752b3122860598397073a57040b585ab241a258244bc07111d20a8445a4873836e05c441bc195023d208e18589228f5b1dc46a447a18a5a14d44b6479d92c214ec4bf436f92c219cc49f40b3816617ec00c92b90a2602cc2fd801925720dbc2e786e900e22a522bec1250b4625ca2a8c30b1251) (ReplayFast.packedGroup 6 0x161c687480b8a7e14d4610480784163372281c50318711bf62e385cb07762c5a352c53718b91a8629a8c748c1f00ecaa880728c17006c03945e9859e34c22c3c2e11a99105e2228ce5059e33c2058c4170b921734058840a882f562c70f84168afb2cbc35f8b2c8ab30044aa84417882e10bc2118e3a882f394420b8e66816317dc2ff85c90b9a5674990840d0ab2004c00d83ad01624cc41ec857d0876330c666861d19ba002c669457d8ae6338400780e50a0d15662ac8e1b087632fa2acc435086e338221ec12507fe10f440388091066113439d855882a31a2c2e6838902a115ee44f88ca8aeb40e41708f948aab3abc1708eca8aa7021c08e95d48a0711f423f8c6a88df1634acc444f852a0a84573441b970e36221cec0b7017622820bdc179273d005e00b82e904f6106a00bc5e9002e05ec03882e9073a0a54460439d86660d4c2bd88a7073a22e42408c86873b005ca3085e885db3adc1678ee284a30b847c0417b8cfe358c24c817a813b06dc9e880f3106d008e2088468802f0274011801710f6027400b8251013a005c2398485139a24da128c4730912255a04ec8ab004622f400b846f08da22e44e688a6804715d400b401f8972149200bc44f0a06005c17482950aaa0ccc17488b911360a441b883771132229446186ff003e228c1ce86bf1181007e199835305d20c2c15682ed1b09005e2f488ed003e07142fe80230c16072400b8503013a094424e840f075a4a4c4d194fd11ea241c4228ad70b5214f447c42518ef607140e482510a2a1a8220dc2910aa5007e476801e87030f74794417b838a071ca419200803f072c0e285fd0046182c00b857d198e12742079657075a21140e281cb0afa331c24e96570666007c2dc841b15320e0200fc1cb038a331c2ef8573003e18141e98cab002e17f41d68f270c1e009c284859d0956134c0e581c5020a047c184938107be25044a6817b119115f63bd85c7004e007c302801701ee06ec4e6965707a617942b9859d09fa225469582e90156007c30283d301ca008c13d80bf06660d4c35288cd0afa161a352c33306a60ba445b91b72c3a202c38288350d4a57c446f46a587fe072c0e486fd0f92156435f88c5024223741c283510d4a4d0a45bc1cb038a250446a897101220ed477482cf1d79225617488951156230c45b94370f9123b622785e915321decb0d8332889f07140e496232526113a031c0631a2923ae459817291d3022c333823691cf0a5457248e5857a2472470c2d1204d236e05d802a91b3121cac048d786a2069c13f93a88657169419548d38136026408646558972527c2d192d082f704949ca817b28e90ef631783ed0c96215c42f92bb10620ef423785408ca716742f2818d293d17ae32a85eb0ca518d631a932c91a30c54ac0401980323242467c0191209232e00c947e8513006414448c7803231222b8c0190ae116f600c85bc917700644b348b580324842459c01928751b3e00c86ce9163006496648af80324fca159c019056522b600c93c091530064a0248a18032528a44fc0192691225e00c945c912300649b7488d80322232447c01911211cc600c873083bf00640ef488380324a72427c0192535043600c810c805700640154611803218421e4c497079259e2178c7e30fbe1f343e982f090474b244278bb52bad203e3a092ca90033b341038efc833706640cd45fb8bf217ea3e4c5811a451f161b994168f7f01043df47a788d630423d0c70914111e7601c8d0a8f0b00e456946ed8ede1bb23bfc6b5151d1ce610d964a8e6f171c4d544c98266132237cc6cd0f25195e1f986568dd3013498b417f82fe341a365c17f1bf91b1e0bf8e608d7b05fc72e468582fe365a33cc17f1a8919ce0bf8cc88ccb05fc732464182fe38e2312c17f1ca518360bf8e208c1305fc72c4603803209ec174939a8bf7180447f433385d20a3c19945e985d20a5454982e88b6745040068ee68b0b167c9b8457b852a0ba22bcc31d05fd155614782e88a970d541858c7e86670ccc227c2e9052a226a223c77b2b61100e3bd92f0873b072c0e38301863e0c021abc17f1bbd0cb609785a527a10cae09781b7292d0bae08293be85d30ba420185550a9617a425242e988060bac1748585065611f42f488bc85d30bac201832d0396071c0e49501265e0a143a886750e9622f40548197033a19041a8876b05d20a7c44d42e9836a229445185bf06ae0ba422788c3073a0c2cacc85790b12111a227c1b506ee225418582ad024656649b0858b0af622cc223c8af293e22da174c1cb038e072489490fd05d242f21abc1c503920d4c138432d85d616cc201832d054e0c9c0e281c9065617a4476844706a609c41ab4447815a06cc0e381c92a020a143a886750e96065c0ce86411256111c184956e888f1dbc6c295990fca15cc400844f089a0ecc1fe85290ade25e44c486cb01fa111a196c403054e072c0e381c92a024cbc142874b21f624d2195c555038e0724997895a85d7152c20185e913220a9c45c42e986560cb417482eb26b917a60e381c9265d16ce20181c703924cbc2d945b5a9660de22d9c2a3054222f22d8c1230f9516162a584030aaa16c42c288b88b63152c2018555092611fc4ab458588f622aa2bfd0b92356081c826435792020d5c49a457d91560244466457588e2122c4554555817a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46ea4a3cf0f1e020fac785493b92761b9437391e092871d1c3ac869c8987130c8dc83e5235924b64968f0e928308fc11e893f80e24cfa49dd1690dc6459249cc21f047d091687f824523d124de9648bda926b56fca7e42fb8c760bea12dc7731c161a7212cc93504b6096477f49359de209748b542538ee21ca211fc253112e08fa499c01d1169142e0cb829b831e05d212bc29d053612b2120c16502b6069a11fc23f0482142a12ac2d91ebd094ea35823f84a6095c11f910104aa225c7884931836e4aca497c2e11f2d24b6a588f009257213c3a9492988d21292120c24104b6408a493c21d27b5249608e81150df9248e08e8115034d2486038960c8aa7020c2a9428f853a0a3c4f341ff8eee4d0c4ba840103fd247e37e80a0923b22cc0d3491b81aa00aa48cc0552bf9245e48b8ecb0c2a3b2248bc61b0c423d3a3c3c84f0f0d24562de856c922749acb398537174d244614889f0921f09cc19e8278921b0434292490bad0a1502484c82f0a81241e01088ca920b022404285c89203279c14889ba91ff0b7417082cf1f5e0ce47c448fd85c23ec247dcfe105c2421a47cc5c7057523d698e93cf2af523ce28880cd0d5254a42c348f1834a141a476c2c30e4e322a471c2e10501238675b904902823d52166c2cd05aa448a379cb7516ba2d5c29a8b58826304d4098802a8d9b1bcc36682ba917b010c08881170dfa22f404f81530889237e5cf922691bb0e1c08181a691af0c7ca3448d5864623363bc8c4491930e240db92b300d622ca462ccc111c23d5a388c4050e22543c23448c3846204d4a0692c091830cdc98e48bd802e1bf402188a9013d22e63ba93f6916f0b0c0318456916306ec455c105023d0186030805d034d229e0cb931f25161a0c23348a581c21ae469f48a38c2e4a8a44dc23d255d2266314804d2d65225e01d823d29e122561f591e290f7188c9d24813861636123edc7db09c213d47e14807817a39d23c4c087034d003e00788d680c7003c0314635801e18d22a9c00f0aa51d760079408896f003c25b475b801e2b223abc00f1b511d4e00788e28033003c00c474d801e1d323a2c00f10251cc60078c0c8e3f003c45846fd801e560a359c00f2bbd0f3e00783ce8d47003c93745e9801e4eea2e6c00f2c8d172e0078da08b93003c97145c7801e1aca2a7c00f297113a600794c68957003c44b4445801e4daa20bc00f25f51006007935e8727003c398430d801e4b9208cc00f0231034600780d08587003c3ae41a7801e069a0c9c193162d06f60db8d65023d069600795df20fd06861b69598831314cc63040b18f561e0ca8640a784d24ce2028c6a90d4d003e0c480a70162003c3ab81a5043e089474a8051258259220c4c1bd031206f40f281a50eae0a2c05380b1001e1d142e385cb0ea6087c1128cdd0dde068434e820b04fa2ba45758ae715ca1a4c29a8e86837b003c18780a68343003c05384010bd21d142e587530b92366c6c5957b043e142466e86ef04161bf20c4c0a7080231ec1c940a7801e046c1c980a70eae1d140c4846b0d4601c42e385cd24e906262e385cd00e2562c25382c2814f11143a287530dde06f40d287570516062418680e5014e171c2e581a1136214241fc86a307310c361708d5285870b846a341bd8162003c3ad81a5195d062622280b1001e1d6c0d28201100e014402c8c00816302c40c48d3305c213a2058c18905ba0b7c672811b001d029e05880a7095633a420b41898e3e0b7c1618cb9037a363c0e08188837b01140078757034a09a495293390bee08641458d5683131c7c16f81bd0b92172c0078401031255ec38f82df1bc2139c354839519ba087c0f093191bb617d41868e811bb90b0e007871f05be087c0f08ddb087237b20dec65b1bd906262f48da705be33c2007c189001e370416e82df10f5003e0c485e91b46337444a800f037a34c499d8cb50f1236346ea81890c2e0b0c2e485cb0bd2368cabd8dc90d520e5435388570872370c02681e1075a08041ec854f0ca11e26133833706f506f600781890b9202c405385c705c237fc679400f8312337430b82c30b92172c2f48da32af6372435483950b9a1c646ea889b1b86138c44c8d31037a0b840078cb50a9e4c843628dc70f1221c244cc1891136370c6ea88952676226244dc1891baa1c6444a8cdd0c2e0b0c2e485cb0bd2368cabd8dc90d520e5444d82e11a624abc11e82671b1a1a4c353865b2a41226e05880a7275a33ca44ac1890bd2368c05880a7112a34c431582e1008233cc06a816d113522566ea85f70c52370c2e485cd0816225244cc4391969225620f8dc690f71c7c69845e985a217a2067c3e5019d17a61c981890802046c2f444e999ee062408d8dc08343171c2e586fd0776064e2748b2c83130c240d081890802064a0c4c315114602c405382d705a634cc0b68899184e33a46a6887b01aa0c243a285cb0ea6225437985110dce197458f85011a720f740c4487b858a21ea44cc899061206840c9c193023d228e16b82d919c9226644c88949137140407b4899858a0b5c66e86eb01ca003c05880a719d20c243a981a103ca0c146a68ca71a5a136c0b580d524ca0aecac486011a723a041f592711a7a5ac49a3489585ae354a43dc2d71a59033e28885872a4e033a41ad5950825161e28892e8882f17242e584172af6) (ReplayFast.packedGroup 6 0xa262fb828886c316641b045fb8c0e17ea447c017111d26360248a6092a726b44c6471184d2254a341c6830e21230e05a88c28f3b0fd49d9470d814a1e72264c70d09912a862ad84fb0bee104401085f909a127f600b802a88030794200400b8c2e002a3ecc0df2cd90d861b087d88a2b029428a43cb93fa10ac1e549fda31e10548cc424393fa13cc1214a99836e4de43c349fda42a13dc7e249cf93fa273a54ac083010e1722547cdfb151d2a4e284850d0b4a134a12ac25529f12a3e4df829515c5240615089008c17004c3054a7385ba0b2c81a4a6b84e6297411d4a61ab4a17e495c49fd93fa10a4217917a94bb09cc19b8278949b08448cb4a138b7616dc2af8508915f4a244574a098ab655ea500c30b17b927f68cc9171086a46524f3c2672b350d46117835093bf0dcc11d49d1883e462a4e7d1a922ee10ac8ca49b581ba069a4d6c20919511a963528c6c931b263465449ab8b322aea4d1c2b7181e0ae24ccd63d0501241e4838c2c932f2a8429a8aa8932b043429349938ee6075c34e4991810e08ea174c2e9271a1f6a0c4c5390a7e06224c7c6d129d50e6e1cd82c2919f1ddc467472d8ee61cb24c6c2031a5d262e6c4832493130224206433b86761cc220dc41b13122d6429e8b7c931314e429d8b5c930f1c2c9bb498186ce0d94544497f92fe40ec800820d20b125fe4bf8213040a4302478c8dd291e4e0a2dac5b507051006654840088372d545b5853f16cd018e31a8062870f0e1c478841b0f8125fe854820722d115ae2de856a91070654046888292f715dc2c78a6887c316341f04979899e483246fc2bb1c091ab6591858314d50f862cc8a6a87b7237c1f083db23de0f8c90b43e197320f843564975806e3a5a4b7c3e725d920064008eb691171a04509469b870a069a189c773149a1a6a12fca6f06262982068c0d109d21422126c4191e69091e4458247049a097c81147b19e7e423412f91da84c33b041308f068e6702242de84128db7213c01580d1023d1b3e2078bda8cfb54cc21392868adf3eec168913083bb07740ed85f70026103a24fcac3093d095616b82548a3b06743d8436b807601ca14ec0872aad097605e9307095252d212dc51d0585095e0408468847f107492041ff8e664bba052c1ff014a08f4b0641ff814a08f44ba8257007608fca78901f03fe097211fc0a512ea08f411f86db04ae250c01d821f126a19f434e877b04361d04449873f21e6097400b825b0d3e019c23592ff01464fd467780a1117a22140b195a70ae201ec959856f0e8a0a741b542e78d9e1bba12bc97504ae0974147cacd29f909764ba86db014a08f433e869d0ef60a3c879853f12dd07fe191822100b207fa12bc0a5251e087c173825704ba43ca4bbd1a307d245d20ffc2212ad61d540ff425d898e09741dd4975814a571a47cc0d911f11c5638a95d88db7029411e892086d71b6c1b54973a5de4f4a4b8c6b326ad25be14e961887771b947a3406380c60f520c9c3bb032525a603081f892af1c8c4ab42579df209748d240a584ae25a49db80b5014a08f4a26933f252510f61c482872582017421e496d80ba07f2499c01b1265225e81282d11ea9095e4b4889727461dec3bb8741014a08f499f80052872095c947496bab6a2c0a4b4c0a52b89259e3b885cc92c7040c13f830692b700141fd443d880207f2174c4f90fb509662c1843c83df038c01540a5814a50540528259265e07ac0f793b700ba067413d82e9047e08f45f4801907050966052941504b124ce00889328737313436c86108307060c1cd436b947a28dc4ad836a84b308f411f837b070601ac12c947b00e2327405248e3a7023c9c1f582818502238cb1d496187023c4c1f28f1e92bf41841f6906887030fac1c0495d92ba41741f2906892bb0fac1ee907492b728ec18989fc920f1afc615429f947a1afc51d40a5847a0a7c052803f0436353c14345ad944a11ec51b44c7866a131a052c29f120e16b410d80a48b5b16b4483823d053e09ec174823f06f608c401f8067109e00622d6c5ad053d254e02294f0920f0a7c2d6823d16821bd41dc831712a516b6112823e814b08f411f837526a24abca3d80a5008a21145ed85ad0949029613d82e9254a17dc05289070471255e39282c292a7254412e953692a33be43718efc929f59447ee494d9d423abc20f8ea4929713dc27c9176929313d47d2494189f213dc90a49398c6a0f4a36dca050dca33f236bc6db0dae184214fc29f0dea0c8c14f492d890e24e2257c66305850a7e11e83b9125a4ca414f889d0dd64a3a14fc92d047a0ee411f821d27f601c48b0928f0a7e14f414f907702360a94257838292731224ae7492d847a19f4ade429f853e434a495c7790bcd226e03a9218912b05e4695475b836e1d6a12cc27b05d209fc118892a848b425c83283df20e108fe122823f047a4cfa122c89b048a08fc10f825905a6225244dc23f1282226c34f93a30ef6086c481d47b0941226e4818245047a08fc957889b128200fc10d92a528f617d4a42894922c20f7c496825d23d1240e122893905a60962122c23f047a078c2fb80a51296240c49c89cf129a0b4c12286e521e52536a7e910a929708f411f81e3014a01146d94949a38e0974781489ba37609747804895847e2504147889b1129251e04180be912b251c12e91e9112a)) (q (ReplayFast.packedGroup 6 0x85c5994dbf9fe2139c9294a2b802e0fcc51584a49b6707b4456492987e624a26d8c0d71219353625483da917f353419244c3898622fc8da4dafa41a21da516c48308da12145164c978a1202ca52ccc97090e122452c4da991b6119a6d3c2e11f55368e1438398989b31348304da18456366a22bc05b07ee115a647d2b30dfa22cc95646459826191460a49d3800a274ca3d810a941b1e3ca8849ef86460e62447c9ef2cf51e3e9da878e8e1f223c3878d9a8f1f2834b1f85f50f1d117622e8a3908e630ea453c583191d05ee0bd82b88537119c453829a968f2d1ca9d4d9b8c060a126cbd2790916121c50e4d8f8122297a6c6cd8d05be0b448954d8d9f1e0b2c7da4a9381a22a4a6c5c013257135ee53780911391096e359825a9acf1de41734b49969259626a9cd5305420a8c50f4d63a76a552417c4d5d8132355e04d802a9aa726ec1538b049a9f4f4c96e951094c70d545314d4d8dae34ba506d3b52c7e223c6b38284925b24b45064d49832e063c0b8467b942e0a9c6094345850e223c14287510e96180c06a867a85eb180c960419b85ea0bdc1a2819b034d351e1c28a9e9a8b416437190549457236c2344a0d941a28ac23895ce992f29542458c9691b702dc46d455d91fa56942ae43978e860e5a356c97b0d5934be72a8324990314f42978c8099cb25f46724bb39a22149a264c4c9056d15765d9965a82c305840ab81a684b75a7c2ae825b1a5d34f637190ce9a731b8c6f54d35a90e4a5c35b94b6868b069c1a28c609a670ae4462468d856e1d7415c895d08b61a32698c01d1ab934be359935a8b2b16542c98a7097ff4b7c6b94bf386ce0d545f94bfd86aa2ff23c5c36706aa2ffa35ac81525ba0c921a5d571134e0d2c1a486b50f151a9635289b28a2f29cc28b4d2d8e7e1792691c9a71af64c7268ac6e31d9126ae4d5895e820f345416581069a2b44ac16790549a231d243a8875507351a6e34d82ba8d4b06243524c6392f22312350cc630d4231ba47ec8fd05ba0b7c7af4d0f884210e49234d0b8cc64c6a581c16502b612da181c3030d3d12365818af9161212345324be5862e0c2c5f24a97885610648d7425f952e097a181c30309412a5e18d8311152d341e79a841f1e3d33f624c92d699ef06ec3bd85e499e70b641628f8299e3077c3944be786162f9a5f5c30b062e2faa59dc0a5167533a636b88928f13020c3c4473181aa1cc2672c455034d338e8d891c9083e476a12bc07b04ad252e27c8eaa9293252c4a48f9899c302142084883833a220a66ec603034d2b7e56f8cdd086e10e48d44cdd9dfe10d477d4cd389324b22666c2cb05be3e024e8ccd3199a10d44e8463f8e9218fa669d17b235210748c74ccf898235ca666d177084645ba664c6fd013d2b7e8bd917708763bca480c90115bd2f2e35984ca89bf137c5e58a410a62294a574c68115d1330e162902899834474167903c997f1ba41394adf95be26ea575c29515d532e634088ca996b0c5418b8b06979714ec2968a4487970f2c8bd8bcb22e132be67c85e4994f1b8c8c64c9d8a020ea24d4c4690945025604a8093135132464ae82ba98f731ec8904af186162bc2645c1051b1258a40fe49b993722722182c6d70609228e95b88a2990b1a2c05e828c9213186430f91aa8fe31fc4371890898ff0b748b14c7b859e410a31dd3d30a474b7494c85230a4a18ecaf74c7581ba0d3a497c92f207531864ae82bc98af3ac409f8f5098a7159c2834c4f88763c1a620c4f312992e6e277824295570d9c1b28aaa8c6b18d41ea4a3197360f9c93e49ab87d6422a47ec8fd20a5222698e88c48f4f22243d389aa941b122c62749b594aa0d6c50649ab988248742198f1c88bb11c422e47b189b613cc7b0447b936a11ec52a847f18a511ee23d8493146109964d58c8284c716f44c44261a11e139c7b1424f8f620984131826520a5091e1278246989b0b3c89b4c4985ea0ce40d34b4989de136c8d948c59c52231238bd5e1169118d638b8634956f065455b4c4582ce05740d3455f8a1a157c2844c2b82c605640d349b594b2325c23e8c5692bb03644da47dba02e4b4cb0642e985d213dc3ed424592ba0912613c33902ba0df24a7c20321ad25364a6894f084e10e47df4c238c36509c9394ba384e62e8c13c4c1b9eba0b448164c11814a08441eb44af895e102a607c60708153036a4782bd068209d2602c5090a1a312c2ad95948d37037406c869b0571157e2af84d2980312bc2084b49a0c22d24760465f9be61432257c65f095d2f762ad84cc8347068c2448487138d2ed610a820f21152ece16582dd205d11262248baf8c3654625d1c22906f9293652690428fa303543e84b9f94ba0af25ccd181170f2e1c8bc83dd23052e1e1f283eb22d92bce01c8af296fb163c5554b759b8a084410190c096e31144a9594848ddf1de43774b6b8bde378c21c872096bb1de425242a9855252d25abcf45027e3fc25aad35724192d06700921692eb00cc4ba4af3806200d47504aef9a22466a574d4a511592b5636b88ae92f313544bc4ad3acc200bc7624acd8c32557c1d14ac9a19a082c90b4ab7831a05c2554c10329a509264e68cce80170f940054077849201da45dc33311751c7e0db871e94c30d8ca27498186c626024a0c4f3128126b61358c1a91f3067c47c48cbaa02232a3fdc0a50ff5) (q (ReplayFast.packedGroup 6 0x382c42587e712ea2a1454489bd021e2a1a4dec51529f926ee4ba81f7150925d6153899c8ed72a0c244899c846f08dc2da47658eca1dacafc476596561d94596486995e625d2421c2731b0608bc1be43fd87fa498241fd20b23ee108c90344ad886a21a21fecc812c4e48621e7c3cf138220840029438879f1a7c4a18eb30a1e37fc4e483fd0ef6273424d869d13760f3c4de8e0f076a14dcab689bf074251648f743fd9bfe2724287869f08d627142568def13961dcc34e93a30cfe26dc37689bd107e2024a1583fd07fe270c5f08843133537be6ff8dee9c1f272c6f7c6bf1391320621b84351e912f9e28a82f52c19194e2ce84b90ca617943a495ec93670b0c17b875c81b74d5c9ad80db023d1a962978be683131a944d981891901372601892728fbb32a46cf87dd1c912d5e10e947a95f3005400e807294cb015405f44bd95f229944dd83611611120e0cb84bc89034bdc97c93bc829306ac048814888ef120424141439d3e0b8475c41418282050c5ab41419f6a3c2c0a091de88db11dc2368b649b4f3f94170908a95632ac41d648ff91fe41425accda7209d120e5ad848716b11206240848316f5363627d93aa99bb496c66e8f4695271434120810d152534a6630830693cf279c1c1463f97f618fa688c8a9023d343e31582e69a0f1c2c682c7750e511f66a7a87d91a553376213923e960348e420c92568c8b40645808644992332442c58589151132465bf859715053226044840e8a5734442954c839812358a311c6230c2e187490f4341868225725f6c30b062e2fb211fc435047d31d6a6c91ab0422413252aca551a0e2c0e687842723fd0a369e9828d190a535a33ec67d1a512b2e5638f1f1e9e10d47a54ac7958e487c21b925c958f10ec21c921a94ab4aac6878f4e906b037c04485671069294e42788a1023d127e24f8b908db355cca4286d926811b1630b86c4945f17e41d64a1394ba55345354a1185a240da362c6e30d89282e3a78728936b3244b128c7493173f44170907492430a045178cc6893f426c10290e88387127c0e18c890a6e320c6828c76897b067407188da86df19a44c492b2801f046c34f836f001e07de3b987fa801f14241b78dff097a003c677898b09a617e40f18ac6801f143424e84bd0b6e37fc284836f002e262cabd8921036e37fc759882100e234bc034806d022a0c940fb8dc91166003c1bd498b80e20fdc4c5492186de248225ec50d0a120dbc24e85a512420e2466e436f897a37fc284836f263a1dcc410869d1b2a222c69745b3a24e0b447d544bd9bfe14342b985090932127423583091d66250c2d9808f1416026404d815b02de0594509868127461e7c92f88ad0ebe4c7425e84e9015236344da80c72b32295435f8a52936b1e2c5678355136a2842509c50d002e213c0348b02941716cc2868a0b0d0235e49564a0b893a284c0388d87128637fc24c83250206047425b45b3904237fc2868509093213541ec8017141604f42d281b718d24c74038806900da0c9469788b311ba19a458d82731d2a1ce457480c90c26253422182d10b65282e6ff85090a1a15cc24e846b061216dc6fa8def09722b5c03883251c1e253416f8a0b05422b2c70d829113e9386e35f853514a9383e0368ae89c171d842ed4cdd823a04540368a131bde33726ffc821004933c62b3840c8c7f1ca431f8cf09bfb047408a8ded807633226f0c06d005537260db8dec9ad73fec21c8eac9a673dec21c8e98999f10d420f8fd89933008425e8994912b362444a49d9814a27625dac1eb28f52e3606288fc820f041c94b8d9696e30dec6994b51814a559a4b6d3b712da0a1a563c11d011e328c6fe4ac3859e4472526cbb51499060e0c187ca9583067400c4a0bab3235ac25645d589b23d820f7c8b303dd0f861f085d514e1229e4538ac3158e160456049b5936a14d45054acb852227b2562cac51596163c64c45d58b1e2cba055c0ab0ba90e4e0758392952b2a544504b1b84fe251a273d1dd09ce3ed24edcdc905a63782004c20b0011229e2c788a692370fdc5b8433b8e7e0cea124c1bb0491233e1b18b508cc3169466745ad8c0a233a144c0170511140e3308dfe8397072c48d400f870a003a19dc74b0675131e5c68b1a89270c2426340cb8196124c2d6447fa9aa2e0a062c0c52c02276c23f8b628927124c2814c75857631d415c49d581222752702c515050e442a700c9db054e2dea6ffc2832c4937f608a806d123d37eead2929702061d4a1f8c1eb07e137ce301889f913e4b020fad4a503ea1d444574ded80d222ea1c9c1e519520e4a6f0c2d720ad24be49782d705a60b647ab492f925e0b7416f8f549bbf532c6eec06d1bb701a40154d118e82344263fcc7f05a60b5c8294b5396a61b9c9f04c7f98fe410a6eac2290695372694091669b8f1294496825499e733cc993488391060bfa653cca72311096e27e825a9b8b040c9b9495d92ba0ada6cbcd9705ba0b7c7b148a78b32229a6e1c09f00fa01ec08c43c7878e1a1c2304dc1825602326cbcfb505c24152649d2bf08c61a1c1ea4c5580b2324a621d1d50dc64762494c9290951295e01080e309821042517c3ed270111c6238848b08e63152238ca5708e228ba513ca27091611cc6214a27948611c45134d099a1200bc01a8ec09a133d7c0188ea68cb334246cb42178cb2) (ReplayFast.packedGroup 6 0x9342179243046a353c7ed4235808e14040b582349a9f11ac1268419085e490c678c2e121020b7c8e887dd84da4fd2126c7dd086609323eec7dd1e7932661998dee991f1864b3144ad885612b2606c01519310c360cc830c974f0fdc6474a8581fe2a12434c39f10d12c6e05b942086a304d41a8474f811233c202ec05d16350cee3a7833a913f07f430081c70bea227c0fc40dd81ba30325d2c0171be52bc62458473181524060478ace909321245d28901174e0a3c5d381cf1201261e2ce936c909321249a2898715e22eae35f8a2295e3173c39d8ba6930f173c5d382950d7e1cec5d5484992020a3c5d34809861627ea39dc7730605113633f84a0829302b409283ff02921e544048833089a1cec4244707a6ee1dcc4c3870715e1351e07987869a7309e44c04a2f80820fe4517869a9a0b15f429a86bf164130a60828dec96ab012c27f93a6885310ac21484152489277e1b3836514e125de29385250c720f4a475c76d1b0a30a2343c1b711d5189e313908b0c324182313c61b0c4e4822302c03b064601ca28bc4d516a90f1e13c89df04e50ebe23283af0d3e442a1d7c68708c2001434f8687257e02dc23083cd078e11941d78513043e046c2ff89130c020a046cb8a6b0a2e00ec1b8809e875f11941e38687257e118431e83cd016e144c0ce818f0c0a17fc2fa8221060a074c44883af12262e9c935814d12ee2d4a657c4f31b7d26f64de931889a335b42ad86070cd213446ba84e8991f1144a424c21983a19b46104c85802e010402d8ab108b204140dd8c8e985b52f4b56945527552df642b92bb000d2a9627d8826950700e430d80a504223734a12966292a7020400b803b15065a62476c27b1a9d22f60528ada8993240401f80af15f2132240fc901099332e46a9417b82f205ec9cf84c88fbb109c91a41cf8ef6073a3c2c7850b321634552478596fa30b228bc31d05711206a86903e851b065c0c7817280bf4f4c642805f051908d6aa580f68387066445e40438332010c6e14199811e0e241c2874f1286066428b81c3103e254c11a8d050006544c9358a9f1a7108d60c885170e8e05ac2f241c38386073428b8747032217940b580a31b0612020e1c08f03321e9411a800303320afc27781910e8e145c2f2823d03320afc0e681c30f0a1ea495a8cb307ae0facb5387dc8a2f145c4a1819f0eaa0e2439580030a4e544c41ed6672ce614d4935472b81ae20f228bc51702d21d3c3ac87470eaa23b228bc72b195e066404787a50a2d1cae1c489430e8e1d3c39596670b1a223a657c08f03321e944a1874f0e8e0e244a9872b2cce223c2c68db50596379a4a9c08f03321e9413682348387046c4a9419992860e241cc80710e8e0644657951300860eac001819f0e9e1d643a381990eaa13fc28085270e4e15b40798d4711da070c6f34ddf8eb21d1c1c485b58d3a0e6211ac235033205a42da4ce98102246a308d3cf283e4f5a0f9c61103e633a26edc895099d34d6141827292db06dc00b806d00d2045462288ea8bab005c0ce80b9016a2a146f045ad836e005c6ef44d9836e005c0ba817700fa04a401d8dda869b175416a82c11f0a13647c642e7836e005c1b88c6926f2026c42742b58dea0c8c15a8dff202d0ad615a812d06e23b6c1a642b5836e315c0968385088a0c8c00b85ad0c0e17e415a82e70eee405c1b88c6926f2355a2d6c323036e315c04b8d3506e20cdc28a960d202e16b44b64b63ac2611cc2448b629a6b06dc62b809705760c8c09681711db6075c677879f29fa0e6268ac5770b022cba62bc11b0de912ae00b84aa976704b469a83488a071184281846287372ecc0cf839a8b8f3454762444998ae40020cdc5c70335081e0188207089137be09893529b4b0a8c5284d99a88a21e269fc19d0076247a698d48507b534a65108a190a6a287259dc0a51676276429f8b42829b0534935487b89f221ea2e8c3e90ba12ebe0528baf0ba1333e1fc8cf8992301641b540b18c3602c49bf4c8182364fa25dcc55b2a912e463b990168f830c94692931d0f811d5e60080210ead234e293833311a62ada272c5d509c92d6646d93cc94171cbc0b0928514150c4e1bb8f331c560c4c13c4af1a74608ea568cbfb28610c4e1bb8f33297e0ddc397816b1e6638ac18993c717f64ff49878a7d0bee4c545438a89925a23f2543c3f508c12a1607593ca9507213c120429b85364c6a540c74115a129fe18a8af094fb026c9d54a7ba082107c8264a7985ba2d6249ec0990f0d0a7649e829c94ef3fe46678fc708463efa53ac03b0bd10a7614e817293134c844c4817294c300f408f49c3800a0be224fcb911772127a4dfc6e71b31066e0cd869a937b17e42fa8d311a7d26ee0bb81410b9917564dd84f10ba926ee83184dd1eb125d60bc94ed292501461ca80508a9f153c69445e38bc617943bd84a28db31b64695476b8942100c25145cd8ed629f42e68a8312ea2a144cec77b0ff51dae4ce876b054e2a123b5c9bd150e07dc544876b062e1fec3a0877b150626044dd959914fe4ffc540476b88d6111c3b549bb8a6a26ea2e6c5cf0ed626740d985cf137614ec2968539150e29fc53c82eb020a0e9c1d98a7b015a17345448c912d0219dcb518a848b9b205436885150ee2510c2e682c302f229d41c28a7714c20de41568da4937726740d989bb1512)))) (q (q (ReplayFast.packedGroup 6 0x23c105821104020704113844903c20c9c09f8d331ee10c9e85d84392185070610582150402046c3db90b92166132437a86e30fea1a7c1fc81c0844f0c9c028808f041608540528201044e107485c84c90d2601a421b85cd085a35b221bc1b7117510b613a869f09320fe49648862883b000c100808f00a2089c00281e1267e09d42a984c907f616b41c88ad10932003c4e692c90b7621121c8c2a1054626ba113c0a504f2089a193c08f007e01045b542278b9a35243ed4051811e082c1088215040200140288fff0bde488c802811b0d2618541f2862f1ea210e46f1804109e61b8c325885f10624d1c168900b1ffa1ae40708b9f11822f9a028c20b042a014485c8d61038310e485540518402082c00282251d2a0784309841d038210b445190cd218a1a4c32d8d3d072218bc1f2864b10ae4ad44268051044e1aac8658327263a429a216ce950bee082c0018115023a10e42168421086e438c86e90eb095b25f467284bf12451076850843921490d3e00187410e921d441a7873083d312b491b841d249d030ea5a88e90a0500267dc81e91f563eec00495a1297e17dc0618fad1f6a151c27d800b1f65151e0f48fab1f763edc21d84231d3e3ebcaae832b2629030e004800303d23eac32b8faf07f256842fa8d69297e3eec21384231d3e1b647db40099f763ec434881e91f5601047da83ed0012016c3ce83f5156208041d5850f09aa1b8c2f596b10a8d00267d88fb507da3eec34880091eae18847d6862f01861b8c32540c38c5e0e447dd81e91f56215c0618f7d0d4e10642178faf1f6e0ec45cb40c390ae4aec0048f57042218bc1f680091eae3eec5d784190eb2001a004cfb900123ec4026c1e90be23eaa004c1e91f5618a498c81e91f56226410f8f970b6a3dbc105846b0d3e3eec349861503d23eac314804d0666256442b92b5254e002420c8f7d1f5e022c3338ad503d23eac95782691d3e030caf945b583d23eac10d81e083d33eec3aa81e900b23eec2da821b0ba23a7c20f87a50dee3eba2e8c4391f7516d67ab8fb903d23eec3498a831f5a18f45d3874683d33dbc7dd8fb90c6207a47d685b51eae1c3420f87a90f563ebc95a92a70f0600242e88f7d1afe3ec22dacfbb1f721a4c7b7820b0c3e1e947be85b512b221be42b87bba56a4a9c00447a59f7610e43888e9e83d33eec349820b07be014c0f48c8f04fa215c7be92bb1022107c3acc43f25923eba3aac42b1f611d1e20f8fae8def5a6c2fa85f717fe07ea2dac5b51f7107a60f48c8e8b6b0fac7da444d84521c3a04ac09513aa17321f7ca3d0cda28e21a4c2290692065c6cc4389937e1eec82343859b86427a164c003008e332215fc06700d604c20cfcd83255a09e20ccc6812ad1064622684a880071d643a383890b6a06440cf8389064601c4001884912864cca0c8c19f03321d1c0c887550712377c1918071000621244a1926b122614fc9a0952d2ccd067e16481990f4a1d1c15f8ca903ca067c3aa86f707de14a41c247a5a55e06621c2c003033218a43ac874703220e24ad0869d259620f2164cca903ca1d643a38389044216d20cccddf071206640388848833321bc0cc42bf843e36ea0ccc2bf13ae0e1404781990f4a346c1648db8870b0e146f547c380ce01ac0154385857e0e1404789d6870b0294654838507121e9466c8db9033232cc6518d9f04da09f43e18b389adb0a844d74d5991b6118a667d69b04e9228e112921f2212087c08d8fcb000a47d490c83e50dc6333c868820b04fa228cab14ccf843e26f41689140995f0f3c4e34bffa76a4c6a549c4a1001e1292268c1650102156c6b684d10cd2181c5494b898cb6219cb264aff8e3a486250bcaff0542285a27bc4f7195d2c0e0598cb9151d1d5e2ad81870ead2a9602d83f500e52a8618582ad05c5261649980728ca318bc3288c2310ae0004aba46518c5e0f94328433b95423d0419d8ec9073e4a844c28e2b09aa22141ec93ad1d5a3d1c06686a903c20fd47948511096a20643fc858704363b5a4c2c33b130a3b22550c33b1d922e244c2cf4b085e17c479e43b195420ec219dc33b05c23ab219dc33b00963cf42178f4b0a02378219dccd9049a0b8475682cf05ae0b747768efd1e1e261428084ff067617e4ad0433b81aa0ceca47856d0cd204624c2c657059e3bb444a80d5009626146f08c51099e17e45ff86691bf50936581841f084e370c78f824d1ab22a941708ccf1d59378616782dd1dda3c3c0b68c509b872c0c20f8235154a070c6dac2e11f9108d655282e10469361604f8d83014508d65528d59046a361416e8fb89b0b346cac2807d00f6248c16b8fa69aeb13eca5f4d599606108c2138f4b03862c0c2118ff705c22a965528b030846107c90d8419249a17c484d4aa59606109c20f8aa520d23c7c6ac81c31f913566581841f084e3c7c3ee8e1699e316bc2d389a6954b2c0c20c8aa5049a422c20c8629275a3f9416f87dd23b12a96581842719e217c4a5f85011ece356416f90592b0a01f403d892305b2412a36cc3f909f634ac36c8457190a116455289289a9f0b7c8f04cf18be23b22581cd4f246a33c479a8b031aea361416b918c9b0b33c479a8b031a9e48d408d85f11fb60b848404cf19b0a47fc21a9243038633c47ed4d859b0a070c7ed4d859a9e48d41708d758be242026a7ce1108d6) (q (ReplayFast.packedGroup 6 0x34fa418c00314e9153e001854e903f000c4d9419b8006066a408c00318910d0600183408fdf000c4ae436f80060dba3edc00313691ede0018a948f4b000c664425b8006096a0b0c00302c11a36001868c8ebb000c672475b80062f2a120c003048118d600186348eb3000c4b84755800631823a6c0031801034600180d08e8f000c6224745800630aa257c003095d018e00180628db7000c36d47318006255a390c00312711c3600189688e0f000c49840618006018237ec003116d069600181a48aa7000c2a946f780061d7225bc003096d1b4e001875a8d73000c3a646b380061d12355c0030df91a9e00186b28d47000c35145e9800617a22e5c0030b9518f600192b28b93000c2e444e9800613a2222c0030889046600181188587000c16141a78006069a311c35d001117be0018789047517460098d428b0f0c84369956b0b0d16d601e8c508b23000c0db86fd086d161e80b9481221515ee19088cc8a8f0a844f0450f800637f2281c01300420d0a1c7c013071d12b61b8822904e2112610c81d503a61132216c1eb28d208ac45740ef837216ac9bc80ef1aae05da20ec003036e24721d2d4590c550e3e0108da0870306ec44843439b66232a19bc103003106862c881a0864f1dec4c3423982060c7408f4227809a080462a420b800601041fc95a1297e182c2f485f7082225f462942099d2a17e499f803f15f226146cd875103ae08a45548324837f1a7c496413f800600fc00b81b700a2070c08888a90f1209d2066d5b11259014600b8a98809b000c100804d00a2046c08e804f037e03346f18ac9007e3a5427985f9027e082454782d105be003c89f91b9291e17a2104c03f023632e4997802115f2029c1128707001e16b41a191b8827f013c1008051019a2b24026811b037e13cc6f1803f023a000c059839905a20b7c284913f23724c740bc80e10c063122066c051061e013408d93810006013410080510236013c0df830f244604fc020820b019a04740028017112a0b7c5ba86b9263a05e40708ddb2af615eca478c4909f64f3c222808511b602fa066c20309e608040028209212603343548511096a20643fc8de50b0d04fe028830f009a046c02781bf027e082e1709010827f0804028830f2446013408d804f037e13cc08a811d027e089c1059380844f000c09f804100a2045408e891f027e0134028830f0236013c0df826b0859082e00185f90082082c138948f088a0c9c2f4420b8006247a09fc20300a20c3c1008227027e09cc281413f8006013402882010236013c0df830f0bf217dc91184f30aa604fc1058239173e007457c83278f7e0e9434f80b2844f0134028811b061e4e02105c337142104fe00180510aa61c84026811b009e06fc08e80a516ea09e409f8239274217320dfc2011f920784b1c404f80a2046c026839f009e13bc5a0404f80a2046c02682271ad6000c026820100a2046c11396391fe600147e883dd1ff600fc7bc8633037e0e7c105838f002e24949d780a7009e3ee47bf80690cb60b2c0158f9301c23fb435495170b0d089e100804d044e0c9c91193af1a9d0c9e113839f04020134002832707ba08249d782df09850c9e001822700a2249401d839f0416005c193804f807608040274227873e2dac026838100060804002804d00a2047474a82270bee0e7c08a8c1914aa10742568ac6883b0e7c74a8a55041600dc1d187eb25763b5c7948f4f083a161c21a88951e8228247a5441d85a2456c21c8eec844f089c1c083dd087248ba1c0c39f2881089e1c08f468417184c74a8a348413253c83a41c18d3e36da028c2010f6e0784026805123560824876405180a201340e08209219e10e476b41c180a20134ad64051809a070c0e0820922f246ac4848051038208243db8201000a2e6426440519f4e45e41ec841f231a01448d141c18402013400290b7219e435c0e083dd1791070602687b7040242dc2648bc903863de486790ed0c3e014420f90da80a313c420e404d8402001410a82110416014411381c1009a1edc76681c3099242e47b6861503c242ac278841f215e1076040841c809f2be440f404d800608041058051042201347588925009e11241fc90090bde1a7c20c90070f020e62281c515050e5832224c04f00060804105805104220134758803b00e6015408d8f51022a04741648c2b085b0b7c5ba404f80060804105805104220134758892502363d4408e8005042a089c0e08de3009e375c20f9012809f000c30c84f1006e0e8c3f592bb00764014317841d00e617a40278811078210fc2878511106a402a20ec03b002e0c9e034802b01921072026c2010236001410a82110416089c0e0805103c2013476c8ed11d323b3c27986e30d2618bc01b8acc809b000c10081e10236001410a82110416089c0e08925275e029c193804d1ee20b7c85d432784161a4c216404d8c4600fc002832701922be41fd804d085b430c16f8f7a809b0294216804d1ee63dac371871d0c5e196c432864a885b13c420ec443027a4ab2193c0170056366c0348848844f014410580a50402488c11388f70236078499f8ed521ce3ddc564826904da21ec34990a3217e2e243f742278402001411340518416084410a8201000a01440e0822784160844100900d21aa0f7c0f090cc83830f941f59005215a0c3c862405180a2) (ReplayFast.packedGroup 6 0xe942d580e9027e05b40ae80bf06e206dc46e87ef0d66483471584030dea2bdc1284403874a017c09f816d02de224219fc3a50b560cfa1d2c05f2cd227341d293c70d861b0452d82a719350e9602f9645067e03cc1fc850c867f017c05f89cd016504fe02f8071074a017c034833f01d2046c09f43a580be01a407489cd278e005c077834d81661b0c10b433f867e070c074834d04e10d3e1d28470869b017c074833f0132005c04d806900a2213c26c82410b5601c439a89cd069a08a413f822d28f60d3c0b892e10f7e33b46cb855d01661fd41d2c531144d0d3e3158d67117e0c944d392dd18c602ca1a6c05f00e227341cc433f84f203a2160c0170c0608ac47b41718b4216ac02f83f909ae1d049ec40e980be02fc4e69016817f01c402f4063a89204ac2d6405f80c6267403180bf278e0dec02f8063017e046c07485ab08064f1c467885920ed02fe031805f022a03a42d58403036e1d4c41a94e3133a405c035821d074a442c05e870f293624da031c0e9067e00fc0db8063056609cc160805f022a03a43a3833f036e018c15985a10806182c008817128c21dec9d180be82e355241cc80bd02e10b0619f803f036e03a403182c0867f06dc02f811b01d2018c1598c6900e617a402c815d067e082674a85f70412264413a433f81d206dc03185e902ba0b0613c82b38076056c2f4406380be045408d80e90b4216ac20193c70646087c48a806328c202f41379549053e05bc424887724d6223c1d088590a7a2bfa14fc94d05c21e32137d53f04e5018e074805f022a2454033821f0b42100c031816f04de251c139426f904609cc14181f302e3128c5ed406380be045448a8067002e01ac45980e90b560c7410f811b080606dc0b884b704e20a0c114806303e71dec34e40638946231447e89a312f2117202fc0e9036e005c02f819d00aa183c08f8019128e05ac0b6827500c506f6039826f002e02bc745834f1105018e03181b700be067408f801700aa22a442680e902da168445d85ab2afa05ac20193c7037a233c5a441bd80be01540db819d023e03c403980e902da005c00c860f128e065c20194b7176650743cc87490d6e3a2c31581f280c703a402f819d00aa005c00c85ab16a1017e0db80e9037a19142d085ab11761acc20193c700c601cc02f8daf051e483423c8295053d017e07481bd00c606dc322811f01fe005c015805f056601fc6bc93b72bcd0ace02f80e90582017c07485a11046018c00b81b7037a191408f82b3080624da031c0e900be16842018013007610340318bdb058317749d184a280c703a40de8645036e047c2d0803f00d622ec08185ab0d66100cb068a8f05ce1fbc160405f81d2168445d946100be01ac641839880bf51840db80e9037a19142d085ab11761acc201806327b2324c3a1954908ce017c6d7406381d206f4031851300e50b367de83e51f910b0650284e5069a0b041668f8e80c703a40db81bd0c8a047c07f801700565184031809900fe2002031c0e90bba06dc0de8645023e065445d85a1278e005ca2487af08a218d4031833f05651ebe20180e9037a19142d085ab117606dc359920d023e040c5f28b991ac621220dec0170022006c08081610f0d03a620181b7002e1794b34874101d206f4008801b00ce016422287871126054c57b8ade837b06dc2f180e90c1e17943a1873f278e005c4748645023e06f408180ff26ce00ec2b8802b08d2026403f8d690c02237a322c01701e2044420e460f836e005c0ce8055016e3442074c1b70bc65914201813d002e046c307819700aa02dc22a8173007620c441a802b0402087c11e80c9146a419c53b803526fe1ebc96d894101d1183e08a811b2c8a06dc2f196691b22100c4518129025e23d4228928b2a9253d42fb86070a1a3a5428b89150c8a183c5654915802e01ac033841c8c1f183c3a2827091eb0454b2281b70bca1d0c2f18469121201ac0024403836e516402089050b5652f497884f70bc61d0c08a89090806019c05d820b08d1100e0db94590b5624142838041297a178c27b8115121253d420194e7110a005c20e8455017a23d448982809213005c22c805b08392416079900e91ef213c0d346a597ca14f435248bb8b4216ac00b81b7020a22c407580f10d72015446d89772d3e180436a962a89ef005c0db85ab297a4bc407988ab013a1d0c08f803b0202294c28683f90bc62ac412b444988921cf223cc479117611e427b8935177923a608281b714c2107245dc323151d11e623c8a8e8ecf2134463447980e227ac45d8bad174211e45df88e917761d9c0d9853f0bb6212c3f3887705422b8c6ca9431021e2f02474ca8f039e21da3ecc1050376114422a87d9034d22ee43b88e917762e845df88bb197627aa45dc73b117523a627b94611779233601584c5122922ee1b38bc0916f0b0c38484ae915f3404638489780b20882400c5152582442a1f1ca9d07c5094644b82cf04a113de15389ea89c306b42e643e389ee36fc2708fe8842721249c08cab07c6331a106c8af100108161068205042643b2457c8af040a084c76b420da13e083480948af9d9208347584003800630a23abc0030ead1b6600186d889a3000c26848a38006248a44cc003190912ae00184aa9123000c4b648658006254a42fc0031249213600189048f13000c3c448358006))) (q (ReplayFast.packedGroup 6 0x256019841f19bd01e603c8095034a05fa04ac4f30c1101e604a80330ce606e43658047047e1894258881b100a0764280817f05be0d5c4d6816f0d0a01e43208df904da07120ecc4b110321fe402383ab07b21b1c6b781d8847f0254019867303721b2c02385c50b82170c2df83b109f636341d585fd047e30e46328c5d098a2d6211fc1b90d96025401986730d8e13ec2e285c3047e30d46aa8c3d0c1108fe27d92e1008e0eac1e4823e8373025433280330ce606e433c841f05c21904b53817e837300cc33980950cca06940bf8045083e190416f808106ae09b487c41a58066070c33940958cca1af404a84350d95025635e8095006619cc0d281b902fd07661fa860c837306e431481c585c219e20dcd2d90d8e0fd430485410c19069601986730d7a0254332871b0b8216fc30481a509fe189425884231036190441d80810b3604f497b41a58d8e150430683f528b102562758608806700cc332809508761af204ac0330cca025421c86ca812b025431283b1084e1902086c0d71b79025621c86cb08761af430480950a0205fc1708679110a0f64259409588721b2c30484db0962206441685c30b7e51641ec8542806700cc21c803307be13dc04a84e5021a139c0dc81c51cf2195c0d28e2c838b10ec01941b9887639120b3c4ff201d043604a84f700661394086843b1c8a33e44428d0305c23502086c09507be00cc2728657021a51640b38d2b087606e471681a51cf106e62e185bf0b4a07120b3c65702ce53043a0865282cf161427288850066023c2e285c302ce4b24623867104e62d820d2c5411d11059e2e1849b02ce0694523866d148506962e18091157e19b455e41678b4206e46968d72821b17142e085c30b7e043463b8c3f093631e451f866f0cda02445b78c7d06262ae2086c6571a55025627b83df0066187427285c10b7e37dc0d28e03072a1aa4258881d012a12842288df1021a55244c18d930cb617cc3178e12821b13dc6fb809509ca00cc0d284a108a2114c22a83df0876383429885c30b7e158c20381670b46043462e4167887638342e185bf02ce169408681c595760244520410dacde07140d3803f0219059e70184b110321fe46f883c31ae2207435483950c3a170c2df85bb12ca31746378d250e3a19ac3388dd90be62d9c13381670c5a4b04351409580660f7c0d2843b1c1a13dc6fb853103b2161404a41d987be13dc6fb85c50b82170c0ec8c5b0fb230da0ecc033034a13dc6fb843b1c1a177c2e285c10b8616ac2d481d918fa30fc55c866d093615720eccd2b08a20dba04ac5c50b8616742d081d9093602541f78091156507665568091144902562d085610b3a17740e2845308a21a0c203839b012a076448641a58066069421d8e0c834b13dc6fb83df09ca069425084510a3e381a0d2c4f71bee156c0c3866907be17742ef8e07034a12bc228851f9be2150470944af8e9e12bc28f81a68a6334dc01983df09ee37dc2988e0308761524706455d8122292a2a4c2e119f60b3c27e864d1b5514c62588819105a381c29886e31c2514c62e185bf0a8913de213803289cf13eca2c43df89ca135427383df2d4225148078e0c87bf135401984e507be10e42988cf901ae109c6fb969d09ee2f7435894388a63135421c853109e6516467d45319c0e0ec42138e4087bf59d421c83de878717142e183c289cf139427584f509aa15248078e0680673a140198e1909ca14c42738e351d2615062e185bf07ca1b8c4858d6e8a6313cc2758d2119f23a32273c0331c32195c72784e509ce18a47498d5f25fa1ea440b84b1084a39cca2c84fb1d19139e01995a11c3100ce0198e8509ae3a4a272c4e509ce0fe470c44e789ca139c1fc8e1289cf0fdc27344f788a221f4607969c89cf139427386e307b2170c2df84f71be214c42a0882b102e109c2588e1d1c460ec421d8e2c8a63136c2758e231c5a0ec42138e1c89ef139c37183d90b8616fcb4344e787f2381a272c03309ce135c27244e788723a4a272c4391d09135e277845c896f364c03c8df688bb170c2df845c892b1b8c1f5854087bf5a4c701402987be00a43de8d6e88bb0fac3f8802888b712842f685dd0e41100e30a804d260108fe26593570b42552a0f8c23f03e10e960e1809b00a10d3e036806911521e1a1a6d0431d6e10cc826433fa07a10e48264171801213cc273413f856e398c15c40e9849a494206dd59916fd02fe359875b08b6128c34088532c1e133202fc1b701d220a4097873f22ba036c042805f01d612aa02fc05f139a03a405f96ad278e16841fc850d0699036e074812f0b4220a439f856d22ba017cb5684970ef202fc0db88dd0e0e0c9427b80db0c0e4c6c36940e9827e017c0db833f020a03a43a385e52c8a1d042a840e980be0cfc1e4817101d202142064171867e041436a8529017e0012074c33f020a02fc074813f06e2017c4e68171069e22c403483a5297a02ca1a7c33f027e06dc079834e82e30cfc09f81b709aa05c41a7c16d26ca12542f2417180be0cfc08280bf01d204fc1b888b100d20e94b228171069d0e962a883f705f61b443e0434f82de2f6a19fc13f00be27341d285ab02da05bc19f840300da117467693d90e8612dc9d585f70bf2132c6708b37150e0d3c27984db1fbd12de5ed920d010a1ff222ed4bf0cd2310456b4403867e) (q (ReplayFast.packedGroup 6 0x12461d0960a821f212c3f3810e81f3029424a80f90d7e124224acadb0d7e2b72248c0a50a8d03e615080f888cb14fca6e445d831620da227c44f1222271222dd39d00ca2332222c2a903f1101e00b81052682047c02d860b118d100616b82d91ec90fce195874c87df163459143df8f1615dc2c68bfc87871ddc34e95bf0a1e0f0c04d80990eee1a7433f9555002e0f7c5328069022a10721efc77700be0c0a1e1d4fd2b7e217ca26439b8942182c02f92ac872f351c95643959de60fac77e437f80aa11a21bac28915a90d5e42483570a6614fc5228295178d0dbe1be8a5d07050d5e1ab853717a50d5e520829517850d2e487813a865329ec81e42e9852a28ea157c0a701450a7622a8a64848707a441f4241854e5a0a119c2a115d508261a981fd03f60a8c54d41fda02e0e64114827083f70d9453141f78eea57d20f6c021055e08ea0f1c40103f500a60148850837f11ac0df415b8a164d9c48a415780b210720a5c50b1229029e0a5837715a2029c799887702b62a04a75887e8297029c0fb910a814f029c0ab81e3029607f418980eb01e232e430181ed0c8907f60f195c90295078e0db8157014e0ddc035839728be0d0a0a5c15702b6029c00b885502960a1c96081ed1581052e053815b02ae07f439781b726a22f84104829d062617dc30381e3029622ac2698221252213a20a5c0a702b6055c0fe872f04120c4c0db829d046609040a582e920ed090600b80470f0d07f60db8157002e04b4a1a8375046207f40ba925f115108260aa80eb01e2180c2e441fd8e1631620abc209288e0824120846502ae07f42d7815b278e24b463f8e2b17b6011467787110c062fec96042418b4e2c440b5d3b51045055e2d380a7036e01ac120816b02ae03ac25583430c060b04345882301190906053815b00d607f40284209814e07f40388ad1269d07f605393c7041201c40cc87310e461c942d393c709424ed4a3d8d63190614840fe42098e4a05bc1ba83770b5e169c9739477104608247158bda84134f1c0b68dc702b74f1c08d824104120ddc1ba824306520d2ca3b815b0e4a1c8c4968515103e331a0adc15b02360c4c053434b8652090c05393c716ae1292194c24304120ddc88543139aca06dc0b981971229090e104837703ed08260ad811b1a922adc48a80a682b7056c1ba820906ee029c677831d056d0826104815b06ee090c120811b278e029488580bd018a581a104c15b02b2228a0adc72f02b6228c397816515023ccc12082090236029c9e388c519e220d446980710312365a121c77315a2124434e4241843e029a11fc4a5126d082619180a683fb09fc3a3872680c301840fe40a7814e076680b8b910ff504062ac80170a164d9c01d841c814f0ddc56880a7073203c4075860306ee2fec50581011159029e0ec930f06ee2a045fd8f330e5e06dc9bc8ad1002e4f1c3c983250412026c15980690056029c11f832505e6231211fc04d1102064c6cb40a7822a09040db82b3014e50d46d193190bf217d449385d30baa001479d4209836e4de4634944904f216b4057820883b30ddc5fd81b726f20e9455b8c69299609e413a9319007e17dc45a85ee838b040c20e41b99736090c4a084f51fe106964bb83d0833707c41bf415f8336231204ac973141901fe00b83f70076213c956805f1212128203cc45100b6116a01cc4970b421032019c5ed0bba0b0a014c033007201fc64f802905c23292014c02900f2221203fc0330072337c014807f19961aa404a84d50a0212c46688cd5102e1c6c43886c519b50256014900f00f300a41fc807880ff00a427f94bf00f100e6014807900721354a5f403980f200a4a5f81c300f200a401c8d130be201fa01cc0950a821b8c0e1803902be33fa01cc039005201e41f992d90bea011c2e085bf154a1e446b48513113212e4646415f80f200a42f882e11a7502560e18079005234742f8815e8073070c2838079005200e47378e690a820fe4ad08e2302fe17d436c8d688073070c03c80290962206441685f1012a00e468e815f85c2356a04acd1300ff0b846a840398b8616fc37185448053005c01c8079006617042df8029197a3864706871b012a108c6fb8081293a246cb4c8df1027a01fc2cd8cfb10724aec1e182e11ae234dc057826d09b101fe2e085bf027a054c0af859b088a20e4401881700fe12c44638e02812b00a401c8bb0805300e4b5080950072069401481c31a2d00a601c8e8d00f200dc20f8e450102246c71680291d1106960d284351d2600dc21a84d71d09069604a81c3086a348204ac0390066337c21a8cd480ff020403f84b68073025401c81a5038633ea0d2c09505be376404a803905c21f7469b4095807201e404a83d902fe06941f58e4b083e3a4a0d2ce85083e39020bfd69910ca017c22a84a0812b05fc74280790072005c01d81c31a2600dc6a5841f1cd20254720417f8072070c0bf8d21034a107c68141a589de01e401c8081123633fc2a08d1c82ff13bc2e185bf2b1e21ea04ac4d12d3100e60198cbd0072327c01b84f902fe334201cc033012a32946688033007213bc0bfc45d19b502560198095199600cc66d8cd109c612c440c882d0b8616fc24a4095806613f4086817f012a33120bfc033196e13f403c85c10b7e156c5dc864d2d3a061c656834b19621a9c19485dd17f1) (ReplayFast.packedGroup 6 0x2de2a388848047008c1fc869f07ea01c4a5a83988047030c02083330286221467385f70bf2008c076839d0b92046c4728135027204c4208837e8047008c67380ef0e5e17e4442892f023a04540bf860b016e1e2418e88a304ee04d45b8417f99ce221449780ef0186141c2fb814304260104199817f06fe00ac07088c482ff047402084550416104445180670b79008e0778ce70bee22140a180c30666070c4978507023a045435582c9049e142c195802281df03bc6738885018614044978009042617dc08e81150eba0b8482d8eb9084e4142077c88501861404020892f042635d40a1833302fe12dc1bf86d905f2095c302944d013e03bc1ab8d968287084cad0868b0426114c3a180c3008218a421780730c1600740c8936d0b56177c4c385011b0e17a409d8e310286109c47f42138082084c14d87510e861d2c34581d707e610c408580728863006c02a89190e9a219426843f38186084c14d92d90c521a2c3a18751008213fc497842f00e6217c28783f3123110be0eb810a8537084cb3b80c319ce17dc34f829b085e0104199831b132a1d0444281c32b62196447e442f88c24c5419596988537339c2fb9677066613ec27f824f08c20a6cb4c424f8082016ca4a831a84272214061869f049e14040048213085e0b84829442f84f2029423b421399ce030c020824f0a0224bc27d85f90bee17d40dd95b1022a1d0439f87430a4e40846b4831d296a09e43ed8212849f093c21791e708663c32217c42f08623c42127d1db03f3313c8eb417180ce150a061c1f9038651640b895150dea24ec31483f507f2111411e8247049e030ca5d844708e11116a2c81712a2a1bd449d862907f21fcc34f8279170107e6715892f02e3046c187817116ea1594a2c83f900121fcc34f8071162a039c53641718aca0c3c0b8832128b20fe402c821d023607e42228d812aaa125413c80a5171915960b883210082159402c811b17d210dc2fa92668acb0c3c5ba817128b20fe467683f50fe61a7c038811b16562c541758d970a5a2c720b8c30f28b20fd41fc811b00e2159422388c51bb605c40594565a8b2046c18783f507f215946a282e1001115964628d9711fa22546ed84df02e21224636456186461e722aec32315f10dfe02d837e8a9b0ccc439803b0f0d15261ce851c8a8f01c40f04545823629322a1c84d1141150608194ce8127024404985cc8a4319645a9429794420a9c61741d18072307c4b783ed22f1071e0e380590f7e086c04e81c3113a0fe40b3804107561bd467c8039120a045c45087b7109a09cc2b581d1052e12a441386f2852f390c4c0838310da3bc20e8c335231e46a48cf854d16f100e60e880392b420a5a1d2c20101f10a5e8d291750a420a5c01d95e925e50a5e0e882972b4200e634f8038852f4c148d29175074a10d420f829723424624b4c817f0072334c1374521a34a3be40e88433260a56848c943a58072469434f81d12b4214848c493052d3209b41d24521883e45d201cc52103a200e48ba95a100824eac8c994bd234a10cc20c8ef92aba462201cc521234a0e7c20f8435052e4c148c491a101025a6401c817e8a43005c0e885212b4212a48ba91a5260a107c8c48081069e5a62290d1930cb224b414b801703a201049d583f50a42150c2318d59016e1504aa545438082005caae80811a8d150600b8d468a433be429091928a63360493a452188664692019c4970065147e04083ca89ef122463544f5820a506a1b0c22306c113963b887a089c709e407c41a588b2069226bc4f311e5134e219833a83c7078c026446d88da4582268c5691ae655721f7cd1507de2ca225cc67f2041057e0af892e895f1c04597859316250c6e67385f51ad10c464dc831b062112560238d8484071e2417a405380a618cc101869881c700540718a8502620df2212c03b007e09e2188c9c90622280a1c2cea71f8210e47f3409d83b202741c2865708490e161c283f903b22214170904d2082109c75b4425ab420fe40e894bf09f622141709045207e412c005904c872f1a4c126409d870a52fc28386f52b4217f4a5f83f9110a010404e8425109e4dcc1cb83f9032212a441095a103a217dca5f80410cae1044a1c84c1116a0d5a212c3f9110a22740ec8397011609cc2e682e111c10e5e1cb842385c207621cbd0491d6e1094820438580820fe40ec85f125b24ff42fe8385072e020417090492082108c82643858be20fe496c85f527fa05fc36c84fb03a235a40ec82e1070a4114826800b207d07667d484af03b23e7c2688f99297e12547d384fb09723a72268cfa908723a7401d84af083e3e74040949d2d32561402844c587ee01e2257c4af1d3a3e9421d8fa8895f3e942578f99086a3ea2257cfa5095e3e742118fa8895f07647cf84af19d64c52257c1d91f3e195c7cd8fa71f4a13147d4871b097215947d186f507ca1b8c6198dcb0b0a12ba262c1d907f23e7a0eccfa7098a3e642358fa9083210bc7ce8fa507623e847d186f503b113162158fa889733e847d484b71f36002c7d144b7ab4217d4a5f83f919d235a436c850689670e3c3c044959f4e12547d144b180e203e2257c4a90cb23e7a24ac427087210cc21d8f9d1f323e7c7d283b10cae3e840058f9a83b31b8c7cf83ed0d22002c7cd869f07ea30ba07cc1d9202e03e43bb93a32c19))))) (q (q (q (ReplayFast.packedGroup 6 0x6f607c80c38236144c07980a701e2017c0db801700e2019c08881c31152191438f8789010a0ba405280c3002e22cc08881bd02da32fc42242e9909211b401c847308f211ec29f82e888f70a5451b44738a7a14e45e9446d976e0a541db4335866a124c01c41c587d600e2050c045014201ec00b80a30ab253c405380a52bd20f0c9578eb3038a538c4e8816f296e233c52741c5838a2d321b1c36506c61732214c2d7260507d600881f483d310a40f4414988e60522231c48515e111161698ccc809f013c6f1431b87ea0c6a086c4fd02190bb60cb82ec804f009c606443f945612a2199c3330c7d011e0238c2c8293160c0a4443185ae2b0a102c2050afd0e860c7883486c30f646984359814a2d0a1a0c4ef12950bb60c58340839307243db424f858a0b647a941af85da0b5c12740c78fea06bc59680c700be29ba063c9c9027a029456d8359166a0db46bd8dad0d020d8405a80b9033a02a43b189c9035e2cb447789cd160e121421888a126e60c240634361a7ce4b041b08afc86b304f44e481af165a35ec1ac843f161e02b422285a90b3e2c5c5938259074227345834445835e33dc596443f939206bc596849b288e2baa1acc9c9035e2cb42399461161d06be0d78b350ec210fc537836d030627220d7c7f5087e29bc4e4876f06b206bc45e876f139210fc537870b06e61cb42d18365164e08ce09287ca835f27243b9843f14de2c5c2c581af06ca5664235847d25ae2c3a0d7c8bd0b9e06bc0c9830915ee39c496e8a2925de0dcc69141af887e29bc58b858b117a27240d7939710821c1499a8afd04661a043e2435995fa0d642d8443f887e1fd2220c58d2c8110fe22080a7166a23bc21f89c904661a04222846f15ee529419b444586ce2cd2220c48913910d7e3b0835e887f27240d980a7166a1d84244858d0bb2212c3f383092a1110c63618b1680af1deca5f87bf00ae4dcc280936c885f29249ec437986f6029c1bc43f38a1e070c21142fd975e54e42208b7c846b028c95696990a1e08f403d860b07b20f1c1fc879d08c60fcc01a82d7046a0bf48c7917d230e0844a9e42fd8f3a08f40e6842f2332461463a82fd016110be11e8211251a1064058917e846b08d48d543f38a1e4ab403d807d0b920b5c0ec43c781464ab4305807b00fa172428783f3078d10262778038878f08f41e343f38a1e4ab416b860b00f601f42e483d9014608f4b4c81d9000a370c1088693016245f420f916c878f0b5c1ec81cd22f600e40ec84f118ea0f5a1dfc2d905ae3da21dec9611dd50ede18b94ac876b2e7c3038a6a85371624acc424f858a3ad2123c89f050908de5a6803884270d4c69c4075913601d42798fca82670b5c63d40cf8eee2d7205dc6a909b6144425a408984e603e2018c77728c20c0a017c8db0056022495f402d8176117c1d783d4800f1bd4434821300021b84003802d07b20fe41fa8d09019e00bc11b80311d523ab47518eaf122e144409942378002093c14d83b5048e144430a81338d2218bc3d183c0805f033c0038869042600b41fa83f91a121b8401a802f049e0a6c1da8247122e144426e86910779033eb30803515a500b601681331bfe128a016c8690426516401680170aba236c09980071bfe21a4109832109aa141cad084a90bea17e42ef86ef0b5235545f4869b10ea033c123824f05360ed456983e50a223082099cdff005a342429881d706464082003c8690426158400340cb93020e0c00d400785d621a410981d71db637fc00382c30ef2032c066c3f90951032e3bc813303ae0c840bc8dff000200b43708d09046e005c065843f1b5215741ec8cab270215d431783bf0c2e1a443d140cb81961b0c23d400790d2084c0eb8741076e1d641e3832102f237fc370855d07b221a4109802d2756184c6848cab270215d431786910c96215c95d8007087e03321e3c3f90ab90ede43482131bfe13ec11b83f92cd212a211bc869042613ecb468d090266075c19081791bfe00b400b892d1b52119c06f84c1031e05cc453857508663b1a099c86904263b6c09984fb280d04ce19088690426075c3c986d10df21dc40bc8dff005a1d642659459297e342420483f5297e04cc01080a7275624b42fb88c5296a0f1c11b43b59d9600bc7b4429b9ec200bc761424f9ece00bc76442479d7a00bc7ad40cf806a00c4b308e991d523a6c75680cf1d45084e5798ebb005e3d62044c089034d080e340867f2c1d07e60528b5e82ff03e40bf8323077105fe35f817f01dd03162358477280603120bfc0a50ed2050c18480a709621734270916108ee14fc2ed884b0fce2a8a0a1c0a51c0103d600b80f5114203b410141318ee21bc49e940ef814a11fa061cb8516d9008e28886508037006c08d801b061e008c06180ef07f21a7c3f988fd125a52f40cf80a5076d03be00d830f0046030c07781310d3e23f4a5e80a5033e11b2098c0ef0186006c1878023094607cc3b5819f0a2903be00d830f004606fc25088fc80371bd4061801b07f203bc28080231276070c34f847123b611c40fc401b910a030c07785010e5e008c49d84ff00820ccc098801b00b6016444b890d12fe2c3c59a8b1f160e0ed48e3871b238504c606180ef1276140427f804100e61cbc19980f300ce05c445087b7061a15ac13b82470d76276a077c0ef0a8e24ba077c885125d) (ReplayFast.packedGroup 6 0x35c0d241a381860c4a0a8ce95064217d45f4414f8b76150c6fa414981861972093c7770605048610186f680df01bc58a812114da029c0a841218242031c03786c1162904860378b1502a2053c0378b15024e2c740a48b2b0a5a162c4e381ab272e02941b2884115b21c141cc9337024232820a7c06f162a049c58e8149165614b42c58afb01ce11b20a4c1490af657aa0a4d6690ef2049c58e806f162a053c01c852f02922c120a7d6690ae61de40dd8127163a01bc58a89c706422bd407e8149160a14bc3618b3311722c9404881250a32514a0a4c36500de2c540738573138e59e4586814901222c940a7859f0e0a2ccc3f09474824f01bc58a812702a31b0c5994127834606ec0378b15138e22e44fc8b2508d602440938151018e14f458283c9161a02b40a484f104b105460d181bb11722c943ba806f162a271c40a80e702922c340a88398824f271c0d181bb012222e4592813d000627e49b8877500de2c541d988150da20bac3ab8f3107fe039c5868eab024e096a1d9c1a3037622e45928125138e02449b88573018e0e9e3b4831728a5068e4e381ab00de2c54595858b03462ccc1d383b30fee031a1d9c9c7035601bc58a8b2b0b16068c59983a7102a01bc58a80e70b1602942368ad915f60e641b98dd4874f2cac082806f162a271c29c853b160a031c1d394430ee21b441758b0d172a0b0c1d980ad0ede19d46bb41a380de1b0c58a406f8346031c03786bf166502d6adf93e70172147405a88a08347271c0378b3308f62cac0d18a6d0ec20db61b681828347271c23d8b2b036601bc59981a306be212c3f380c3036e0ad404b8afb15ea0d6c409406f81f211ec595876f138e01bc1a9837706e61214536406f88f62cac3b7849300de271c3f487090e16029c59289ff046629b2249c47b165601bc2d78a6d0b462c940928a6d138e1dbc3e583530f5a27fa037c0a714da11ec595836500de124c2b981a32b31124e07c872f08f62cac0538a6d06ca1d944e38373090b16c457d447f86ca321a23dc0f100be0a9453680f908fe2c942ce847b166511fe4e38b3306da04f4092839929ee1e543e988330f922c3405e868b276a4f9c111940a88f759a4125406f86120c5c18580c700de2bd2239d3e7073111b69c78797272d090612089e8888b49fc5ce8295141d105649b827287df00f41f0c0c318a1080e15b82030fdd0f7e13c8d8301864bda1c9c85f29410dd668280c6868f1a4c19dc0a500250946a34822b06e908c619a81458dea031a062ccb9004e3022049c33b1e9d004e07c8013063a442c07c801303d61454145819d05fe03145bd94670e9251a4a38809317021afc5c193c72b0e1ca2049c0c516f603e446a801381f2004c1918093018a2dec5c08769278e17340d6801306120d8c55182a5028a1f945b4859f0f3652ac5bb4145818a2dec9b8809380262e0c07c83230d5d004e5a5830b018a2dec88589dd04a217340098b69028a039404987750462167c5bb80a302922d949da96792a9233e44314231818a2dec12889dd221617340098b69028a4dc4049c0e50b9a2e0c406859728ea1f943cd8093029d051612885cd018a2dec885801316d203e4458807116e62d6c2978038802703145bd80f90a2a005c1c082a5002600845c182f528ea088c11887df028a2d3a128c0c500be2dea062c0c52af203142c3830b1695031606282510b1e1732128c0a70b1a2e0a062c251018a2dcc29984b116b50946984825128dd03162e7910b018a56641b18367014e2e0a128d309014e0d8a099cc7b026656e2127c25105ae093a168c44519e506660cc810a8477338c54b91d3082a46ea078c23b014e03c2160c0c3285103c611d80f100be12ba125c6bf018d03c612580f10b1a38cc2be858d2aaa113a125c05f047503c611d805f047615cc1f789cb165e12241258b33165e272c00b832d06560d4c14a8aed0d0203c4ada80f9061235e404d8d4681e303c4590832d0a6a0f0c063423b868e0b041f082d114e2160411d8a6885a30d1c16085990b060b44594434785821654533859916310b4616083e105a208ee4cd832704750b4616083e10b32272c19382a716650b0616882c10d5a1c242b98dcb1c650b462b99370858315cc4bd858f13361c246e5823b854e29b20dec11f00d2150a0d4c017109e01a4532841c82c3324402640638186018a080c0c3020205da0abc0a9120235220aac367035103ce0108db081e304bc27a40eb85a20b7c89740c3837a03cc1c98157018603ac07881b704e609e40aa847b095503ce0798157037a054e138816904e503ce0ab81bd01d603c40db80f30582054c0aa827881e7058423680f301e206dc1a3816907be4eac2fb804d0bde08ec08980c301e6017c0db87890206041437a847287bf11b46e8434788da54ec0b08157037a03cc02f847f0132550430880a70bee181c53e95a5068e0f7c539447f837a055c13c447b85821e24081870c82c3055c0de80eb01e64d34603415788da06f406180eb01e603c402f81b72572070c2fa85f70236055c0b081031466041437a804d08e7064c0b6caf70071055e23680c3131a046c0ab93830386078456f86f515ed055e07880c3257217d40758017146622340ab416182da058413a86030bdd11b60de837108da070c13a446d837a04b407581b7045e12aa174d48b1125)) (q (ReplayFast.packedGroup 6 0x55540e786812862241c4248681286255544108eb30d3e11ac500850305361e7c26b8aab09c206844cb95b48537280400b8bf10536137423784e19866202cada429b97e2280414d8c33182e14ecada44dd804e1f0a14dca010d7e0a6c60a44d7a7ce08a40cb819d0f1e4f92268c1890071132e5d58a2084c31ec413044b788d614c2242c9ab210d10560dc80b287e3102c20685f71b150fbe3218647018d042600e810912ed0f7e12694908717180c45981a6868f4cf48a941c18046014c1a381c102362d4a0e0cc57018e08740e083d918ae031c02580b700b2044408b838b03d60f7c099948703961aac52e43df8096145407a83aa87171a7c24241c1823602dc1c581c121150e2e08d86f5018e0e2c349869f00e230ba1c5c38b016e42321c5c11b05ae46621a3c053004602dc08d834686c314041f743478dea2d4c0f3c221018d070616b919682632e8c1c14053804604c4029416982320c848af4131840207842a240538046358402940e189ae4214070931d02f2180c40840bb914a331a029c1c10046013452680531ebe02ec17995fe8177293402990872b22422c026820100b203e402093630d1222b4064908d0c2a0014837862f18aa0f6419286e10c96215c40b8cc70176229484240538422369a01ac03d0395008e34f8c9502d2014c0118bdb068e0d8410e84b28047014c011920902d23c5c0f3803507b21e3c604836122e20fc41ef822104fe0e2c8d88131068e008c3c7805b0452302400b88c906f904c60988bec87bf0d1c133841483cf482430a920a806b0d841a383df20c2087c8b8841504ce482c88281e70069105620a917087bf080497e87ab0f06256432785eb219218b437081eb17d245c403889a082d30d1c1ef816904d209ac83091b1023612da0b4c34706c20f7c184920b043e05a413843df868e45c41ef826d082b0b4c8d843dfa0c20b5c8b8405380a610548d8906107be12de16d8fc087bf014c1a383df082b014c1a3841517b609cca9d8a5d18991056029920b06c210541848169843a0d1c135910520c2482430a8201014a43243dd87a926fe0fcc0b48fc0882b014c830917105aa070c7e0405386c210548d8821f00a645c220ac36105a6087c8b84361800a008e01183db07f62122029c3470e7209b413390c92416482478b81e72209008e0118053043e008c02994b51d2a17d41fd83610991014e20a84b70d3e014a25bd171042a482220ad1ed04f6008c1ed92090c5e080410d90c92ac64a9c42b8403241500d610d90c8804747b400b80a520c2105401a820100ce482431383db096e45c42658fc1061a231c90292030dd6008a265d209014a325405844b7814a482408d8c9501623f0201ac69f20c200d48b8820f00a732540374035a0c2482c310827b23da029408d8fc1006a12dc02990c8896f10541fd8c90882b52d420a8347a416482434f8346896b0a141cc444d953e1134b1844b186fa2a7c261430386fa0c0a257caa7054e2692249c2290e29121637a8b5324d511ee01587891b350ba625189f882db045c01e811b002e213422a86da803f046c01e811702222be403980590186197423d86f501f20dcc00f82e902d9007e721807300b24ec41b9813b003e01344d8447b822e2be4061865d1c8600f49d8811b0e5e140425486590dea2d4c1ed829682772be42f4860b0275119679384ef05010b2e2d982cb08c911b6667827088cb0b7c7c243ff8cce13b2162c2c520650cfe19f8eb687933c94915842724410d2e1e5808117a9099656287850a7e14dc13242c7925a4c6c121425d814a1a540094239a63a34ba001c1bb000506ae37b824e829302cc0a48479052a28e20a4c14908da520424941498292317c2898c7104ba1f9442381ab18d614d423d41ab8a2631c412e87e50f3608e455a8a39115e0d949b885730b3e0d2a0a4c14906461b4412d81ab29d231aa0d5cc7304722ad41ff81a0829328e411c8ab5035631c43b4825d0fca211c16381bb18d612142c785d881e71e2413940d7820a01ac0a480f301ae06944079340858f31c412e87e50f36211c3b48239156a0d941638c6b07921afc63943c984722ad451c9371117215cc1a5d5f118cd0b1e51c807108ca304a12ec76904722a8c55a4239947212c40538c7303621d8c02f84af18d615cc2ec884b0fce542411c8105018606dc1634239947206c40538c730ec6017c63584b1095e15cc2ec884b0fce08e4a8f806e8473017c63583c91826317c51c823917c61c0c61d825d069508e606181b704710f261e48a3900be31ac0d984af0ae612c43b085d910961f9c06181b7096a31c4038809714fe542225aca3900be31ac0d984af0ae612c43b0810f0bb112c651c805f09ed12be02f8c6b0186029c63980b302b60c4c1a98a3909120a5423c846f0612469c059826b28d2124e1858be2890b13dc51c447b98d628e424486ec88db0c5c63843ff891228e21e4c0a718e50ece061843686970a5423c432781862d52181ca9f00350b26445804c84b70c8c4c7425986e621e2071ccb5176a2802045c885002e046c08a811d19ce0104a2c869f10423acc2fb876b09421cdc164877b26da07ccab68d750116019c065884304f229ac071802a8117221428a84a10376017c3058af907360104a5f85e9064e0d2a041c083011611a2101c1972845069698985cb01ee) (q (ReplayFast.packedGroup 6 0xeb433083d903ae0fd46708461125a583c02988fb1b4e0f2471b8c231ebe0384804407980861bd41908077056a0ae435b85f90c0e0adc0db87ef1b0237fc1b0832303c2352496c92670cc2075c1fa8ce108c22a2203bc0430dea0c8c0f0832100ee1be415c82bb2a96297407c40779b0216dc37a8321008637fc19181e102f65574109836f0fe609e419d404383ae53f437a83230086046c03b811d041501de37a83230086075c06681bb009e0fe42b089a8809f065c1fc80410bd1010e37a832303c20e7c02181c1198d010e0218d8103ae1bd400b8c57125a2a1c1d8856108ce0104241404399f21bd41918d8103c20d2a014ca1304e608bcaa74019805207e4264802910921a040fc80f912660daca188ba31092006401481f901f21a04499836b04e6261402083092aaa07cc21283530d3e11ac00288212872010c027827f045a50c403c81150c1601dc3618a16808726c44b54019805221240fc80f9002e010c969932f033a02e41118229015a013400c84bc815b2124a0a802880f300a40fc8b090542288a03bc747065a3852021c02903f201dc57c804280ef00a4a0c884880872124014955503f201dc31b8039008626c41508d2880874a640214077805207e407c869f08d61a04a189555002e2ba4a52803d007e0cdc28e93b727ce00141118d89091a0a846948aee80872084a1c4035802e0e0494a95b2805345846a98849002e00a401a8079008608a43c788d713f620242248a2306ce54243f187e50f9a1e6c15a8323016a0bac257867b143252aca3c8a1b0556124a021c03500f2287c0148d531092281c1aa80430f1e235c4fd88090eda1f8c3e68b4505d62862021c035140e088c03b89fb1012010c03cc1b5035a287402f89a480870ab41aa8035143e01e43b68a230fbe029c3e9832f095d00d60148d53109206c415380c101b206ac01a822329020d546a98bdf06160ab403c8c31014e010c25781d9065e039c3e9867b0fbe0a944754079855a0c2c1aa83312a1100d606c81ab054e06c40148d5310921e3c9da88d718162f7c056830b006a2a9c0538c312a0a118a01acbdf055a048c2504029852e00a415383051092354c03c803522c101e601482a703620a5c18b8d530402212413d8bdf01c606ac1aa82ad0d7e597c61887e30fbe029c02187cd0fa612bca7d8b45065e01e43dc82230f1e447a071c02901b30a9c8b08849024a11241b38c3080530a5c4249161005211245d54029852e01dc4fd8029062e2abc6a98849140e132c1aa82ad014e010c25781d91546048c07382f103a619ec07e82a51432129c93a89a3224101de6a991611092005c14480e28053039450080d901f60a9c37d89fb028e0a5c36482a7155e45844248aa30fc61f7c3e3802900ee19dc5039463142903ee5578297007a03948b088491402036415389fb01f60aac06a94870c0608a43cf8285095e079455195030fa903ee4fd8a0101f6051e4d280a7099503ee557829722c2212455187e30f8e01dc5038259175501de1b281ad00ee2a8206cca01052e03948b08849143e2f7c0d880d901f60494b2f81ab0fc60ab435f87c718620b8c0538077095d036650f803d22c2212403c80d5290e2a9c3018dce818300f450f91611aa6212406080d50c060d0c3a880d9290e04946e78365095d036618f842c8183354c42480c103d60c02060ca1f1092458407d812503562f7c15680c10246036207dc35306aa0d245f740c19aa60c8c5ef830b2236030406cc0c3154d030650f812503562f7c18580e50362354c09e837d04b630745a293610f9e03040a34077855a048c1b2830b1aa60804424827b052e2abc364965f28a21f8c3ef82f10f9a1f4c07d82ef00ee0cba03cc2ab054e26845ef8aaf052e212400b817906ca2a8c09287e303560ae415b87cd02462d1430086070bf2007406c81d3183a0f4c2954035802e07ac18e9383071e09440fa803500f104968b08d53054e06c442482290f1e11bc46b8bdf024a309409c8493194205e41558c3106161d8c1c687e30f9a51e42ab8c1c824b11bc8b08d53054e212400b812506920dcc61886c30cf60c8c05a4125882612bc09282a71aa64584424822908de235c5ef9463181602b43c781b105560c2c250d36108c70bac60e4413854e21248b0946318160dc43cf8d7d11861c4c2098c250946118cb0f446f852e21248b082a70d7e30c4224ca8b0f890c1635f8c3085130c746a941d3a8f64ed40f282230fae1f52021c323008506ae1538bee80f307e48b0884900860c8c39e96052b7e1dc40d54043814e07e48b0884900f2010c0e98219110a0e3c144947b013e128c367404380f20c1405381f922c2212402184a30952000c2c294a88087029caa581f922c22124224831d056e029c02189f906971964663430583f20a5c18286c10cf50c160fc82a5095221240fc916100f20a5c1528659043a12cc07486e3166d01e60fc829700f20a94254852085372fec1a1425183a607540f5825081c707acb02810305120754182407983f22124a2c807901c6280425194692c0a1c4449b4079a8b207e433d80a722c2212400b829b00f2552c6c3806b068600ac34584a3069501e65ea8863094612a403c859f1ac50a6e56f954b24ca4ff44a441f990921a0414d9431109255540fc429b9092555434f81cf05362ed4250429b9092) (ReplayFast.packedGroup 6 0x1bd400c8105166206940e88c0902990416568801907b61cbc19985dd095103ae0248019022e00fc0578515255e39345688a810bea442ca3d88cb082e03aa024c0190236030c02480f90dea4abc4c0893b0986009c1dc40498236012437a80af009a03b408b8111007e005c08280871276019c03e847b24d50416057804d0236030c01f89df03aa01f4226404980921ba400c811b022e030c088803f015e4c4c039807d03aa113451884c3034a4a0a07dc24106ba1112075c3db05d2129a060d3d30441012602483e0816b1dcc67e88b6815702ac03880b5014e361c3df869e816b02d405380c10a1e0f1c1e18389018d03063b993a3014e361c75981e2816b0abc1368ad08157029c6c3836b0e76264c0e74097862a0c5c063409184da4ce410d80a10e223812044c25d22f5020e8f4801b2372022421c80831e1d022600d91e923b210ac8dc408792760512041d1e9086a4794126808125f20024047808305c24162041cf0f23d21c4487f81c3001213e4022824d086a0204af491e5013e059467a94b705b203ac8b480d90966430413e84790b4a104433486070ea901f60138113002e1a7c02b819128625844759802700d6019c00885bb0b6e03ec2de8b1b109e00ac450817d080a295c32f888506de067a013c0570d2e0244b08807d2862009c9e9869f28f60d5c18d80572c2211440488ad7007207c40478beb176e02ac1db402780ae584401384510d3d009e03580670022015c00b80270b7616dc2de93ff0e924fba013c0572c220f3403e80910d2e01ac0528017010622141d58549257e009c0e38220804f0eac44288212d12009c1a18b4c810701f404889d1108a070c091407d80ae58440488697014a004400b81030182112c23a86dd043650c434f845908a207fc3e1808300fa17240c28087013a2742043c697089650c400880572c221a7c22884751d66086c00b845903fe1f0c052809101821b74041807d27de229c08181850b92100203ec07d010e09ca041c10301460e0c0418137026a16dc54f801b1089020e05185c9030a01da008c01100e20244030c057002201c40448061024e1a7c00b80a5169a5844035806700e2030c484845908a203fc082884f1aba4f4c0288dc104ce0882030c01100e2015cb088089002201ac03380710186015c00b867f0122025c34f878700c204642818083013209bc2f8835705b22cf204bc089002201c405281b7018602449e18b4c81131a7c04b801100ce030c00b806b01121a1c04e84c510c5025e00880c300e2027405a40898022030c0358017127a00440388091014a019c02b803900f21bca008c1b70022030c08f82e701f1004634f813f0186027409780970c1604fc0618017011200443c3408986d601cc431803f168e0222097c057012e5844048860b027e06dc02c8c9118aa218c5ea84551a3204bc196863d09a1025e04b888b00d2005c03688b3036e030c28e834f023e2374519950b253217d440393190d3e0fe42ff8d792bf62e2a04bc017027e00e437a809700ae029c0268374827f24d40db80c327862bda093c1b701864f0a04bc0c300d2025a092d47b2c21048e28681b917c9044e02b96110cfe1a7c00b80670226070c0b68469108a1524a2c4113904250e403580572c2219fc00b851d08d2046409183ab0225048e02b96110cfe1474234801700d60464b4c88212872044c44282730106552428384c10f8504660d182570f0d044e02b96110cfe50c4048969915960ff400c83e507d609948f840fb80ae584433f8257255a070c01d80f7802e1e1a048c12700af111c3bd809100ae4e8c24e88850d3a08840dd8cf7172633e408f40918ef60244410869d2ad63652048c49d00be03dc24d839b01f61dec410869d2ad6222c449801901220c4207ec06b0376019c36d40fb893a1dec34e8457016903de24e81bb09360924ab98639080d038e57b8b988177001405d40e186121bacab580c6819b3ce40708ec1019a3cf41f58c1109de0332070cf3d019a03841f58f3881c302b4066839f01c2256c00c40e1819a0e7c1ec8e2707b5036610c89bc819b070475380cd05c23b02066c0b71e2d0306a3893a281770f6c00c40b9818612ea05acb99003102b603880188123097c04883bc812f14744744079802e028c1d088e880ef2cec4dd40618c1e23a2027c3db07f60062021c6f50236013c003966909521bd41918399009e1bd419181e100864e6415484b7198d013e37a832303c2001c02784d9092a138a027c0410dea013c034832303c2001c00b80610d0e27bc5d1937d0f262e8a030c04f04d61bd4191885f022a01041fc80690086001cb3480170f4a07bc20e81d713de078405e8287125a02ea027c6f5000e59a40bf404b802e008400e8a5280871bd402180d50096001cb34801706424a5c4ba82b70c0e013c25288db03ae046421f81350821013e021804b01aa030c07b832303c20c840039669073e005c027816903820e74496404f8226030c3d292970c0e035415b804f0f120bb40e5811901722974b12404f84ee03e2021c007012e1bd419181790a0e0f8c05940078dea0c8c0038043031e013a021c0070dea010c1908a2f023a1bd2003c6f506460c840218dff00ee0ad4053807906f608f41b081e102de001c15c8601036e0adc09480610d6e17e430380150fde36041cf86e1027e)))) (q (q (ReplayFast.packedGroup 6 0x10c063810f06bd048e1cc808b15a103c61cc89cd073226dc00c80f128c22b8402180c70ed2017c0918d8f012e2a8c1d387e303020544412851b15c9051e23e801902a62b82045c08b0522022c1508147014e010c4fb86bf13e905f61649430828f022c1508043028e06744fa817d0d7e27da0bec08b008627d418c839901f20dcc3b48aa3035a1f9442381ab02fa1b04547417d808627d477b82a513da27c40be94310f6a175a0d5c9f506321da455187e30f9a0dcc4f289e30d920ab417781e500990676148808a82fb14dc29a8019139a113a0a8d5b703e5051e0458291133d022e0458043018e048c0538d9c8247297c14a899a8117022c1cc8147089e1a7c02180c702a214d40918a2915ee11acac0415389321a7a0a8c043012e00e20a3c08b00ae0e62045c043018e36740218399064a031c07c83730116113c77b81230a6a50c442a85730fed022e0558043018e51844e68ef7054a00640918a8f0a6e0f3c04584908247239c4e040439bfe0e646ff80430dea05f40a380f902a208b431580c3033a048c053821706ce054c0ae81ab04fe228a0d5c04f02a251ec11f415390b206ac64b415181f2054c137819c828f1bd40eb814702a20a1a0a3cdff0dea05f4053821706ce03e40a38151009905f602180f9037a3b6c0eb81b90ee2259c21e822d04ce05f20dcc1d71db606f40dc86f501f22e8c1be826727ce0a1c0cb80d913cd06f607c86f5037209d4114822b1bfe09e476d8253153e054402680868373143c37a41ab83fa22220cec50d0829010e37a8dff023a010a0b1c16300dd007615b82b9003a55620cdc7ef05061bda0c8c2a10546290a0b1c2a7133505664fb80a7133d051e1cc822b04ce021e0f0806f01061a4c8dd802b002e021c8f1811b09de15bc3e880b281cb03940a3802b009e23f20a3c02b01ca0952075c04f04e1033e1f983288153028c048c19f009f143c02f80a9009e58442878159012202f44514091809e0f0c067846b015200641a9830901222764abf83588123143c02783c3019e02a40489611104205bc061837101360264057874508aa1164075835703364ff4283931d050102a603880cf009e12641fb882108d60f0c28780a702b205bc0618163011e4ebc07c826b01320c9446e943901520fe453293a3265e1d7c179800f03720a040c984df0d422ea42c68ace819f1a7c027c50f02de030c0b1819101f20e64135809b01324ed40ce80cf125624b4021804e819f0e649da80cf028d068e1508da4833b064428780a70333085c35f87f48323143c05381910646017c3be4191864606420a3d3bd0949013e121804f1312342c0a387808323143c0c8809b06e205bc0b1819d0332179c18e82b90dee181c2fc810b0d1654c416341998a1e06441b8819d0346066418e86f68347586c287419d8a1e0644136826b014e05bc0618163033a4ef425293b52c65067666385e714b21afca5741918a1e05bc9de817e802f005c6ee40fd802e03f20c7c0170715063600b87c281af005c06b414f802e053a0c2c017037905c600b817082fb005c687402f802e00ba0bdc0170a9105a600b854282cb005c3b3414d802e35720a3c01708b5051600b834e827f005c20e4137802e0e0209ac017057d04be00b8a52824f005c6d44123802e359a08cc0170e65044e00b8262821b005c36d4109802e1b5a082c017118d03d600b857081d7005c5fa40e7802e2282071c01703bd02be00b884e80ab3f3416683dd07d63f42028c24110ee11140738622805703ac01540498036130a015c0e30092015401580af014a014407a80571042009c449943906ae00e403e8b4c80a30064071806700920154015851d007e02bc7048285051614545fd805104520c0c25840f5803249ac49d82d30072244c29f88b12ccd038e024805500561474057804d007e182c0ed80870a9a277c0fd8ad117f611ca02ac0af005600fc10f8e95061e04740718e2715f217e42f483251b120152024c04901d71bd4071c0af005600fc10f8e95061e047408a855d1c4e17e42f493bf00ab145c2af8b02809300fc057804929c6087c74a8225023a04541368af90bf2366c2f480dd07320c944108306809300ac28e80af003202dc071804900aa06340dd828b2cce49ac29f8039029a2cc46a640e3803202bc03088211126038a02ac5150ea201240c680af04ce01544e9852880ab02bc015851d050a1d4444980f4809300ac22e803f015e005c08f85e9109e012428a838f0215012601f802b023e03fc22e851d11ba18f405788cb01e900ae01f80af009203ac0158073285a015413384b4805702dc01540f5829a244c01c402b80ce012408d8117038600fc00b810501ea1e9c5ed810d109a00ac36d845f02120f4207ac0af020a046c37a89d300320444598806701d6045c06181c3007e005c0d280f502e21bd40a6926b00720e5465384270669041600c83db0226144c082411381d6012408d8117022200fc057801705fe54d415883e111e20e7425141058092029408d8b99007e02bc082811304ce2d32089c34503aa2d32082c11b17320534075c04902362084ab580af1126030c00c80e381c63654a18807d0705038e71381e101c50126075804915a2007c0ea872f193a005c02480af007e030c08d80eb15a2007c0338a81022e04440e182750f12231c4ca81c903aa) (q (ReplayFast.packedGroup 6 0x43d402390ab010321bc201404780b2086c28e80f1276e227c9da810326e61292017c007005645ec01c83f722da45e403880f110c62b7c00591731772156c0b54007816e0104017809d01ae001c06d8081008d036e20c8ca6808f10cc0a34007813a011c020800701b6054c25c40db9a3e55ac02b94ba800f036c072800708e10396b22892c81b71e74a5a80f081030204b4c4047805e027420c8039008e036c8c683ed0866006477a869f0dea0fd41f98471085e52ba06dc02f0072036c05683ed09a5036eb4c80410103020406d4047883241041a680470d3e1bd4a5740d7838253e2063c3d901c9027601781c704420fe437a81c70072027467c81c30f3a059c00f8d2b1362083421d849e805f00bc8c780d707f2027480786f5066a071c0b88205018d035e8cc80d701fa46ac3ce91850c5e00e41f6802f231e413430d80690dea0cd411882051916049c1d8919f09b614449a38a45105e122cb164127a3325914a578153297503f662a82050461035e0389199235600e41f68018805f46ac017919900720fb406b8201209a186c00c83f5230a18bc17e40d798ea08c2069c27b01e100be0e386f5066a08140f3402d92fa1d7425f81a6803f007c2e481c3023606ec01696450bc611540bd900f108900b60dd803d003e17a42e4811b00ae00ac08881c300be33e401780d702a2034c01686f5171611544fc83db2c41034e2518181026500be67c81bb007a007c2f4811b0056070c0b88b8a803f046c02b802b038600f40dd805f005e56c49b684a301a6007c07e859d0276243c07c40fd80e64ec42dc856306fe0be4adf808a81a700bc9b68cf90236065c01581c301fa21345c5402f81a6065c08d8111038600f40dd805f0e821d0c3ba8779025200bc2ee812708d221340b6818d00b2224c4268af715be4bac18185f702721042093c1bb007a04440698743023604a401785dd0eea070c02f940108a204d41818844805f049c02d802e82531dd401580570376128c0c085e30266309c63f4085810a228a090cd8107ee0baa085c0ff283203c207fc28f039d026e0b785730186053404d80ff02ae04fa05cc0b90de9041e5408792808701c40214101894a3f4a07bc18b032a065c35c811e809701b40d44015802a012a077c0c309b1036e06180f68007017c00140cb810a0a72062c0430fe9022e08580f080d704843464067890e1102023c0472ab900a6139819b0051018605c80a707b20124b1983d9009202e4045831d018a018408a8915032e036c02f81b7014e01ac033877d095a02f40c780cb09ce25da06dc0c30626013c16040cb805606dc673826f0bea17e4141819b0dbe2a1416184fb0efd03161ec804901160c7405c805f01860454015891500ce12a41ed80c51a4e55cc4bb8179198d03161ec80bd08be599c935853f0cb25992045c0b9014e0f6404540b98646010a045c0490331015635f82168093017cb08804900aa0574451802b01b605bc00c8115018602f4045831d00d61a7c0148909133101566ff80550172017cb0881150076242434f40b980aa030c0db944929964e846a48ab7025600ac0c6805b064a1b7444481b70d6a18ec1ea86010a9d015602f96110cfe030c02a80b9289235241018ceb08cd02e602a888500be584402481b725b24ff42fc832b09f60acc695831d19060d5c0834055818602e41928019043e130c02a82db048902e602f96110cfe012406181b701725124a658d490256080c234866326ee374c6c48c0481730c7402481b70565012602482c1018602e406281770202026c0948ae901e10316061804902ee0f0c19280b9809201de061815a8093030c0278313018606dc03b804f02e6012405c87772aaa00ac13987ff0d3902e603b804f0092030c192802b018a1d0413980cb017203bcaa4884481df2be462a83a90bf22aa2065c50d18aa032a062c0c3064a01249d181b7051a02e4062850d18aa032c3a882f7070d032e11c8506818b030c192804900be01dc9d18ef70056182c57c8189076a0a0203bc3790093030c0db812d02ea013c0b9402781b6009c07c806100e2046c033806b022a01dc02484370b225132024c0190d3e1454a18898101960e4c02484c50cf901de07c80710032009c08a806b0236087406d806110421454a188323039e02940a585cd13020e4c03b81410092031420d40db804e018428a943107060de409681b701860d4c02781730ae60294013830901f20c8c03081cf0a2a50c434f846b01b603bc35f89d881df01c410e890280c3009c07c817f00be0c8c1dc910b014a004c038821d003251ec32182e913020e0c04140278dea009c07c80a501de029c2e6806100e2050c05283b9003211dc23f406181de0ee4052806101f20a9483b80710032048c29e81eb046d03be07786bf07710186885802781f201c400c851529fa009c030943107062604024419d80e200aa0c0ca2d003105f601c84290589056616c82d71ec5054602f85b5023d00b622c802c828f254437383ba824700ac11040f181e2048c149829900de022c0218ad104961782091c0f105220f3c1cc40f18086048c4fa839901e2022c0a380190c9205f44fb83670105051e1cc869f024627344f8846b01e223449e2815882470a84078410f87f20f7a078c0f115ce26dc1cc810f091e051a087c1230bc226dc0788ae70366) (ReplayFast.packedGroup 6 0x44941f081cb030a1aac8c784211dfd008e08b811100d200f4011812f0d5600041cf818510c5008e01e83e1038600040048439035d0026004893e8043040c5f24009801201c40124009810e002403481c88013021c133803f011a01a416880090aa627f2004c08704ce023416880b70a12008406f88a30046099c031807101e208a413f804d03f60022046c0b70bf61f440438017045e0af2043c0b7007e02b43e88087043e03646cd80f0810f02b405b8023018e17ec06e80b70fa201c428e801701c2023439c865f010d031e05680b70fa2008c01f807100d2039c0b4898d151a180c07840ad819202b406340c9819201c407840c9807e032410d81d50689032603480ed01ce180c17a80ef0ea23202063c0710a3a03c403492c1048e1d449f440ad815a031c10f86bf0191031e05b811b0a1a087c2d485a3000a03c41fd8d6300ad02b610f80ae80bb008c024c1c32b223d7c02480c700a602b403740499ebe423416f805d00920e7c170841f086a422482990792a8a1c5a02ecfe7073e01247e98385086a5a647f1816f11f901261cf80491fa603d41c2404989f200ac074839f01b6017416c919929c63a5401185f717b61e9c625897d0042012202ec39f08720334011801329c65274051867107961bd40f4816f1e661b9402e40e9873e369c60c80e901eb008ca4e40ef81e20e3c115889e81d70fbc0374087aa9205aa004c009010d0396004819081c70024b1940518012014201ac0090069038600484b481b700240a4406f801201ba06bc0090675004e00480128197002410440c98012085a062c009034502d6004888e8167002405940b18012244a057c009018902ae004966681430024935409f80122f1204dc00914a102660048bd6812700244f9408f80122e72045c00917a102260048a90810b00245c740818012128a03ec009095101ee0048bd880bb002464d405580122f32022c00908a6061c2cf84a4805b09e4013401d94ba0bcc00e402380aa00b41528009004609b402a8107014e552c03e808b01e201141348d871932027c03d951d125212942548257078a20f402e8e3e8047002402a80a72a9601f407881d504da041c045804504d2361c64c809f00f65474016802300ba4afc07181f7125a310c935407d80aa09a4022968b05e90176053829b001203ea011c05504da011413480a71b0e3264aa5951d005a070c11e85f50c0218b41d78ba501e2080415e80b7047600ac00484d507b22554496802301d2040401b861907461fac3f692b50f06193c1cb9115068e48da02ac19d00a9015e00484a480ab002402a80c4805b0674012c009018a1b040594011802200241c840118012058a007c377020d002600789cd005a04540a980110d3e20841fc855115260094004807d15ae064c15084de805b1a7c008800900fa003c1fc882110c601e456b821501c100460168010809701b403481131146583c0244011a59200440254049810a005a008c0111d2a17dc2078c890109004603e83f101120204024835300fa003c01f8057002201a40898eb30d3e208449a83f72872023c034814f00ba15b49f481650a1a133a044c081001e01a40088057104224d4044814f011f02d4a0a808a8113002456f408180fa0782024c0492592002413a405d898e0c4412f876f0305012603e81dc805b054c007c02d001e015cb08867f005601f4004802701e250c45d1403188120002016c10b2c2201f401689c301e100b634f807d009200f4020810b2c220174aa48667022a04740048455005a228c1fe80890ace00c496985230a0a062202ec02b009700241398026809301f4039805915f232e4078400980fa00ec004860b013e0024007c049002100261e18009002201f40e1851d179e4edc078400982a60f6401d80ab00fa0c2442f869f08d612741fc804f255a070ca26813d015e01a400b80ef009604fc06493a30ebe50441928081009a0174179846d0c26003c0048bf30d820552004c00910b2110c16540818156023c03e868f195e026c585878b1c4a2cba03ec07d0126004203ec0ad07b2024c03e80808127087c0388093010101f603e80a281270124054408180e20204a0c8093043a0492049c07d004d0226a9d81392a910206013807100fa022403880190102067413c827328621a7c0248115023a046c3c4836f0606063419e88a32c1e11644cc408980e203fc040819d04e609e4a188eb30d3e01f40248115023a1e241be818d067a228c0658de91089020633f80ff2c6d01fe075944c80f30f7c126810f167e024a023c0470022000411a969914f5011e000839f008e01e42548145013203e203cc001073e017c023c2352d320ca2017cba301e10006003802f00020f2c8bc903d042245ec34980010d3e01bc1108059004610cc77980f5004602248bd903d08663bcc28f869307e6273c13796a719ea55245dc8661140a0522000d03d014a45e4108917b0d26000400c8b9900b6001411080c119ae218c1f9807f013201e2000cbf722f20f641fb916d007218bca8680b110ae218442e885b03b24aec3d9886b10ce300c6e68ef300020f0428891730e5645dc275871b299a1b12017c007005e45ec02390f500560f64050821b215645e431880808143256c015404780462f5413480a1011100be003802f0e22070c015917b22f20fdc8b6862f07b2))) (q (ReplayFast.packedGroup 6 0x143c139832507f2154c08e801701a600c4069862b004a04243e8807701a1000e0488003005d0006000804880f30004242403580020982007c035001d01de4b1800e80eb00041c440738002171a035cc83001d019e0008c1a80c3000438b405d8002257a02dc0010489015613d80b080a700049f1404b80021e32023c0012b2100eea5a800e80730004825403384fe003a018c22d001d00b6115800e8057000484b40298002419200ec0bd001d0056000805f00ae06fc02e4013809602ba005c01900c202a2000c00b038600040e6802c80170004052801505ba006c01c800b07b221641eb400b80020b740e6801b0072006404183eb1b2d000600e800b073e046c16b8000801b044408d80548017014c0e6800b0aea0b84167800d009e3a6a006c2cf0019002e029801d0052013c1fa83f907b2029400a81cd005601bc009821d14ba09cc98e8b47166e01e417086e3006217ac43087b318063aa40058ea2806302940e685551ef6081c7fd402980a6013c014402b85c250fa014c053003a073467380270bee17e452e8273057a0ae457c81ed05ee503a00fca5d263a047418e806106fa00a415c87250bf2141c1d4401d8062007c1ec801d014a0054015401d803a00c608d8030803b007c1ec80a5002a00741eb8031009e0d0421c8074806300c400f401d803a013c00f802305aa3f2c00a8fc90d2600ca00ec03b008e007406b403b803e0f64052801500460b547e58ea10c4237243d587831f9200eca8d401f803e073408d805b11c6006202dc01f004e046c027801d839a2974139829f168e087400e40479b6a1a4c1708fca803f073402d80530222045c01380190042045c0618111007a073416b80470852007c1f3812f0266069416b8b9880b70734029811100ab045c02a8021004d015606a803d07c2045c07384ab00b2016a029c2d7084501060e2800080570734015403b9f921bac7e24039839a29e2015c46507ae3c9a010c30d01e500560158015041e008a00ac201009a0164015802100e600f400a831503b20b6c05780bb018a00642358c86802b013402c820100e600f40158dc5009a080400a805f2a16000c0e68ba3074900ae026811b040200540e683a5042200749c04021844e0804078804d039a0054020802107f20e7c02982010f3a52d40158069191609cc115827f045a005c18a8023023a046c45184e9023208444c580e519ba1444580402b814a2d8c001805f026100860208015039a006c0268059076609e41b14015809a083c00a802304020454034885f00760734078823500fe09fc09f401584020582007c0150006003c35f80b4801f02e4934800e802b02ac00780b9054e021a007c09301ae005403d800301161dbc01084790056003c08384e501120d4c11980548057035c00a807b0006022c3b7809300560d4c1b98377011a16c4044402b802a01ec010847901e200ac03b80888057026400a807b0006022c0498489002a01ec001808b0ede0c5c55187e5108e0d940108479012606c42ec8d0d2b6a15cc02a85352866195404f4021802a01ec001808b01e2008404488870a260262010c015014e01ea00ac71901c6005404287630e32024c2bd802101160db4044401581e201c400a86bf0131005600c871901e20c8c01080670ef206ec6c08015011a0b941be806b0a9500560dd877901e20c8c17280d726860c2c01c802b026e00543668350805759a4078832308f203dc015852f013d019e38c80210112024c045848f06160682010c2b500be022c05a808d00ce0084049808909124faa010c1b500420232033c08d0dfe020404981b506b6019a040c0810b9e03c4244832300e2030c004807d04a902364f282a7011d01de2d780768103021c04082a700f5021e4fa8093062e021c46c899e810f020405389f681031c64071406382b200e202dc3392a6a521a028c2a1054e01ba01bc2d7006d012e3708062808f33042188cc2808b0efc211904c806701c4037402b9b0206ec3bc812105d61b4437e402186b61bfc033401f807200041cf805b170d000e001811b13f24dc4001801f054a167c0e18009297e125c9e385d1081a2e2a001c9f926e2167c0018497006600c403480210e6201c417d802b009e002415294bf053d00ae334840b07fe012a001c00913f20a94a5f80810056000c3ec829e805727e49b880090042177c3ba802b023e040c47c824e805727e49b88033054a00842ef80b9022a013c0408009297e1cc414f875d0bfe181c36f831d004900860108009801200aa010c033010e01444fc9371008a1d442ef82a5278e115c3779439011a0a7c02780470042033a046d37113f2167c2ef82a50eea4f1c90680bf0d66133401884970a1e34d4b07408780a227e49b8804500664fd414f405193f20a94a5f403393f20a94a5f805113f24dc42ef87750066020405e868b0056057a019d3c7001200cc0cf80a3010d00ce9b889f9008a2a040194087929a0da433e4051854a341c9e3805080c7192407540478d564ab201fc0af014207ac2bc403785b23d9a018c00900620e2403880ae80630b5c011c02303b20b8401f82010002008c0ec803700620f64004904d0c3e0e8c3f687830856410c82583f70d26120201fc00100120e7c01f9043008e0cfa01fc00108d60e7c4ad4023807a000400480690222045c011904d059e) (q (ReplayFast.packedGroup 4 0x4001801300310006004800704f2070c00040078012001c0058001007a000c00c80170236044402c8015022e0c9c0068021025e14940018019017201d40be803f0d49002e00480070002000c032803d0236044408b802103960414086809511da00ca003c0010236000c09140018012001c001800b0001001e0018279002200040078019003e2482000c00f0006006400d800100220e7c00e80068023000c00780110031006e00d839f000e000c007801904aa007601b83ed00c5006e030800f8036003c001800a8037006c0018279001e006400f89990aea014c32b842700cd006e00182730032005c6bf804a801f000c00d800f25b201f412785f90a824dca007c00304e609e400d809d017201141278063006e2304349803501b6141c03e800f1162015200dc00300360062008c079002200ac1f480288037005c06088b100f9003e001807d0bba22c44c3806b001d005e004805a802b010401c401187ce0172001c043000601c404b4003801201c40118003002201a40368115027e034c0238005007601bc00a804d006609ca008c0230006017c034806d022a04fc069801d00ad000e03880170006013c065801b12b5000e00b8003064a09cc057801101a60144023802d195e026c026888705e6016405980e7198e01cc2198574802f) (ReplayFast.packedGroup 1 0x9c0008051015e02e404b800700060064004800500720c9400b802b1b12089c29b89c0800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37048 : (runProg 6 (evenMask 217) (s37048,get4 s37048 0) p37048).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H4 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [44, 47] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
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
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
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
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h24 h26 h32 h38 h58 h68 h72 h76 h88 h90 h96 h102 h108 h116 h118 h122
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37048 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3658,Z7177,(R u1 Z3 1)⟩,⟨Z970,(R Z4835 u72 72),(R Z7746 u118 118),Z970⟩,⟨Z1885,Z5706,Z1885,Z1885⟩,⟨(R u113 Z2531 113),Z6546,(R u113 Z2531 113),(R u113 Z2531 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3874,(R Z7269 u116 116),(R u65 Z227 65)⟩,⟨Z1168,Z5083,Z1168,Z1168⟩,⟨(R u38 Z2041 38),Z5858,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u127 Z2841 127),(R (R Z6680 u108 108) u116 116),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4302,(R Z7442 u118 118),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1389,Z5271,Z1389,Z1389⟩,⟨Z2180,Z6136,Z2180,Z2180⟩,⟨(R u63 Z3136 63),Z6982,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4692,(R Z7655 u108 108),(R u15 Z731 15)⟩,⟨(R Z1551 u90 90),Z5415,(R Z1551 u90 90),(R Z1551 u90 90)⟩,⟨(R u38 Z2356 38),Z6280,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3318,Z7095,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3716,(R Z7199 u116 116),(R u65 Z28 65)⟩,⟨(R (R Z1018 u88 88) u116 116),(R Z4866 u72 72),Z7769,(R (R Z1018 u88 88) u116 116)⟩,⟨(R u38 Z1931 38),Z5778,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u49 Z2548 49),Z6575,(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z3992 u72 72),Z7297,(R (R Z296 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1199 24) 32),Z5151,(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R (R Z2078 u72 72) u102 102),Z6032,(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R (R Z2909 u88 88) u118 118),Z6891,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨Z618,Z4366,Z7571,Z618⟩,⟨(R u76 Z1430 76),Z5302,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2235,(R Z6163 u118 118),Z2235,Z2235⟩,⟨Z3201,(R Z6999 u118 118),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z753 79),(R Z4755 u72 72),(R Z7678 u108 108),(R u79 Z753 79)⟩,⟨(R u38 Z1723 38),Z5466,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2378,(R Z6344 u118 118),Z2378,Z2378⟩,⟨Z3462,Z7112,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3759,Z7230,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u24 Z1078 24),(R Z4890 u72 72),(R (R Z7810 u108 108) u118 118),(R u24 Z1078 24)⟩,⟨Z1978,Z5824,Z1978,Z1978⟩,⟨Z2653,(R Z6611 u108 108),Z2653,Z2653⟩⟩,⟨⟨(R u24 Z356 24),(R Z4042 u72 72),(R Z7350 u116 116),(R u24 Z356 24)⟩,⟨(R u26 Z1290 26),Z5183,(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2116,Z6067,Z2116,Z2116⟩,⟨(R u58 (R u26 Z2981 26) 58),Z6910,(R u58 (R u26 Z2981 26) 58),(R u58 (R u26 Z2981 26) 58)⟩⟩,⟨⟨Z689,Z4570,(R Z7595 u118 118),Z689⟩,⟨Z1490,Z5321,Z1490,Z1490⟩,⟨Z2263,Z6203,Z2263,Z2263⟩,⟨(R u127 Z3249 127),(R Z7024 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4778 u72 72),(R Z7700 u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1789,Z5493,Z1789,Z1789⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6452,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3525,Z7130,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3800,Z7250,(R u65 Z128 65)⟩,⟨Z1094,Z5060,Z1094,Z1094⟩,⟨Z2024,Z5841,Z2024,Z2024⟩,⟨(R u113 Z2739 113),(R Z6643 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z452 65),Z4188,(R Z7380 u116 116),(R u65 Z452 65)⟩,⟨(R u58 (R u26 Z1308 26) 58),Z5214,(R u58 (R u26 Z1308 26) 58),(R u58 (R u26 Z1308 26) 58)⟩,⟨(R u58 Z2142 58),(R Z6096 u118 118),(R u58 Z2142 58),(R u58 Z2142 58)⟩,⟨Z3071,(R Z6944 u118 118),Z3071,Z3071⟩⟩,⟨⟨Z710,Z4652,Z7635,Z710⟩,⟨Z1510,Z5391,Z1510,Z1510⟩,⟨Z2329,(R Z6228 u118 118),Z2329,Z2329⟩,⟨(R u63 Z3267 63),Z7047,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z914 u90 90),(R Z4798 u72 72),(R (R Z7724 u108 108) u116 116),(R Z914 u90 90)⟩,⟨Z1823,Z5615,Z1823,Z1823⟩,⟨(R Z2501 u108 108),Z6512,(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3615,(R Z7153 u108 108),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3680,Z7181,(R u1 Z8 1)⟩,⟨(R u24 Z975 24),(R Z4841 u72 72),(R Z7751 u116 116),(R u24 Z975 24)⟩,⟨Z1917,Z5764,Z1917,Z1917⟩,⟨(R u113 Z2535 113),(R Z6552 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3881,Z7274,(R u65 Z238 65)⟩,⟨(R Z1179 u88 88),Z5087,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u38 Z2045 38),Z5862,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u127 Z2850 127),(R Z6691 u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4318,(R Z7451 u118 118),(R u79 Z551 79)⟩,⟨Z1394,Z5276,Z1394,Z1394⟩,⟨(R (R Z2186 u108 108) u122 122),Z6144,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u127 Z3153 127),Z6986,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),Z4698,(R Z7662 u108 108),(R (R u15 Z741 15) u31 31)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5435,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2360,(R Z6288 u118 118),Z2360,Z2360⟩,⟨Z3378,Z7099,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,Z7217,(R u65 Z32 65)⟩,⟨Z1051,(R Z4878 u72 72),(R Z7779 u116 116),Z1051⟩,⟨(R u38 Z1935 38),Z5783,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u113 Z2577 113),(R Z6583 u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨Z300,(R Z4012 u72 72),Z7332,Z300⟩,⟨(R u24 Z1205 24),Z5155,(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2082 u72 72) u102 102),Z6038,(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R u58 (R u49 Z2920 49) 58),Z6895,(R u58 (R u49 Z2920 49) 58),(R u58 (R u49 Z2920 49) 58)⟩⟩,⟨⟨(R u79 Z645 79),Z4456,Z7581,(R u79 Z645 79)⟩,⟨Z1452,Z5306,Z1452,Z1452⟩,⟨(R Z2240 u108 108),Z6174,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R Z3225 u118 118) u122 122),(R Z7006 u116 116),(R (R Z3225 u118 118) u122 122),(R (R Z3225 u118 118) u122 122)⟩⟩,⟨⟨Z758,(R Z4761 u72 72),(R Z7683 u118 118),Z758⟩,⟨(R Z1759 u102 102),Z5471,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2386,Z6410,Z2386,Z2386⟩,⟨Z3488,(R Z7116 u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z7234,(R u65 Z69 65)⟩,⟨Z1082,(R Z4894 u72 72),(R (R Z7824 u108 108) u116 116),Z1082⟩,⟨Z1998,Z5828,Z1998,Z1998⟩,⟨Z2667,(R Z6618 u116 116),Z2667,Z2667⟩⟩,⟨⟨Z406,Z4150,Z7355,Z406⟩,⟨(R u26 Z1294 26),Z5191,(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2128,Z6075,Z2128,Z2128⟩,⟨(R u63 Z3025 63),(R Z6914 u116 116),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z693,Z4580,Z7608,Z693⟩,⟨Z1494,Z5326,Z1494,Z1494⟩,⟨(R Z2267 u12 12),Z6210,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R u127 Z3253 127),(R (R Z7029 u108 108) u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z4782 u72 72),Z7705,(R u113 (R u65 Z856 65) 113)⟩,⟨Z1798,Z5498,Z1798,Z1798⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6472,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3572,(R Z7134 u116 116),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z176 68) 76),Z3817,(R Z7254 u116 116),(R u76 (R u68 Z176 68) 76)⟩,⟨Z1108,Z5068,Z1108,Z1108⟩,⟨Z2029,Z5845,Z2029,Z2029⟩,⟨Z2755,(R Z6655 u108 108),Z2755,Z2755⟩⟩,⟨⟨(R Z481 u12 12),Z4232,(R Z7392 u116 116),(R Z481 u12 12)⟩,⟨Z1355,Z5219,Z1355,Z1355⟩,⟨Z2147,Z6108,Z2147,Z2147⟩,⟨Z3088,Z6962,Z3088,Z3088⟩⟩,⟨⟨Z714,Z4660,(R Z7640 u116 116),Z714⟩,⟨(R u32 Z1514 32),Z5400,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2342,Z6246,Z2342,Z2342⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7051 u118 118),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z940,(R Z4805 u72 72),(R (R Z7730 u116 116) u118 118),Z940⟩,⟨Z1830,Z5645,Z1830,Z1830⟩,⟨(R Z2505 u108 108),Z6520,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨Z3620,(R Z7158 u108 108),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3686,(R Z7185 u116 116),(R u65 Z19 65)⟩,⟨(R u24 Z983 24),(R Z4847 u72 72),(R Z7756 u116 116),(R u24 Z983 24)⟩,⟨(R Z1922 u102 102),Z5770,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2540 113),(R Z6558 u116 116),(R u113 Z2540 113),(R u113 Z2540 113)⟩⟩,⟨⟨(R u38 Z262 38),Z3885,Z7279,(R u38 Z262 38)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z5099,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2049,Z5867,Z2049,Z2049⟩,⟨Z2871,(R (R Z6702 u116 116) u118 118),Z2871,Z2871⟩⟩,⟨⟨(R u76 (R u68 Z593 68) 76),Z4344,(R Z7469 u108 108),(R u76 (R u68 Z593 68) 76)⟩,⟨(R u32 Z1399 32),Z5292,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2191,(R Z6150 u108 108),Z2191,Z2191⟩,⟨(R u127 Z3164 127),(R Z6990 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4710,Z7667,(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5441,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2364,Z6310,Z2364,Z2364⟩,⟨Z3417,Z7103,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3730,Z7221,(R u1 Z41 1)⟩,⟨Z1063,(R Z4882 u72 72),(R Z7798 u108 108),Z1063⟩,⟨(R u38 Z1939 38),Z5787,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u49 Z2598 49),(R Z6591 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4024 u72 72),Z7336,(R u15 Z318 15)⟩,⟨Z1274,Z5170,Z1274,Z1274⟩,⟨Z2104,Z6051,Z2104,Z2104⟩,⟨(R u113 Z2952 113),Z6901,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z656 79),Z4492,(R Z7586 u118 118),(R u79 Z656 79)⟩,⟨(R Z1469 u31 31),Z5310,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2245,Z6188,Z2245,Z2245⟩,⟨(R (R Z3229 u118 118) u122 122),(R Z7011 u108 108),(R (R Z3229 u118 118) u122 122),(R (R Z3229 u118 118) u122 122)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4766 u72 72),Z7690,(R u32 (R u15 Z766 15) 32)⟩,⟨(R Z1763 u102 102),Z5483,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R Z2395 u102 102),Z6416,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨Z3495,Z7121,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3771,Z7240,(R u1 Z103 1)⟩,⟨Z1086,(R Z4898 u72 72),(R (R Z7830 u116 116) u118 118),Z1086⟩,⟨Z2004,Z5833,Z2004,Z2004⟩,⟨Z2671,(R Z6624 u118 118),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z434 65),Z4164,(R Z7360 u118 118),(R u65 Z434 65)⟩,⟨(R u58 (R u26 Z1298 26) 58),Z5196,(R u58 (R u26 Z1298 26) 58),(R u58 (R u26 Z1298 26) 58)⟩,⟨Z2134,(R Z6083 u108 108),Z2134,Z2134⟩,⟨(R u127 Z3050 127),Z6923,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z697,Z4624,(R Z7615 u116 116),Z697⟩,⟨Z1499,Z5362,Z1499,Z1499⟩,⟨Z2304,(R Z6215 u108 108),Z2304,Z2304⟩,⟨(R u127 Z3257 127),Z7037,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z887,(R Z4789 u72 72),(R Z7709 u116 116),Z887⟩,⟨Z1813,Z5503,Z1813,Z1813⟩,⟨Z2466,(R Z6483 u116 116),Z2466,Z2466⟩,⟨Z3579,(R Z7142 u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z187 68) 76),Z3842,(R Z7260 u108 108),(R u76 (R u68 Z187 68) 76)⟩,⟨(R (R Z1124 u88 88) u118 118),Z5072,(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨(R u38 Z2033 38),Z5850,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u38 Z2773 38),(R Z6664 u116 116),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u76 Z496 76),Z4254,Z7416,(R u76 Z496 76)⟩,⟨(R Z1364 u31 31),Z5240,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2151,Z6120,Z2151,Z2151⟩,⟨(R (R Z3119 u116 116) u122 122),Z6971,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z718,Z4674,Z7645,Z718⟩,⟨Z1534,Z5404,Z1534,Z1534⟩,⟨Z2347,Z6255,Z2347,Z2347⟩,⟨(R u127 Z3291 127),Z7058,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z951,(R Z4809 u72 72),Z7737,Z951⟩,⟨(R Z1844 u4 4),Z5671,(R Z1844 u4 4),(R Z1844 u4 4)⟩,⟨(R u49 Z2518 49),Z6535,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3637,(R Z7163 u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3699,Z7191,(R u65 Z23 65)⟩,⟨Z998,(R Z4862 u72 72),(R (R Z7761 u108 108) u118 118),Z998⟩,⟨(R u38 Z1927 38),Z5774,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u49 Z2544 49),(R Z6563 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨Z281,(R Z3982 u72 72),(R (R Z7285 u108 108) u118 118),Z281⟩,⟨(R u24 Z1192 24),Z5132,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2062,Z5871,Z2062,Z2062⟩,⟨Z2880,Z6885,Z2880,Z2880⟩⟩,⟨⟨(R u76 Z603 76),Z4356,(R (R Z7486 u116 116) u118 118),(R u76 Z603 76)⟩,⟨(R u26 Z1409 26),Z5297,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2212,Z6156,Z2212,Z2212⟩,⟨Z3177,Z6995,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z749 79),Z4732,(R Z7671 u118 118),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5448,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2368 38),(R Z6330 u108 108),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3455,Z7108,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,(R Z7225 u118 118),(R u1 Z45 1)⟩,⟨Z1074,(R Z4886 u72 72),(R Z7805 u116 116),Z1074⟩,⟨(R u38 Z1943 38),Z5819,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u113 Z2634 113),Z6603,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4034 u72 72),(R Z7341 u118 118),(R u79 Z343 79)⟩,⟨(R Z1283 u90 90),Z5178,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2110,Z6060,Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z6906,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z660 79),Z4560,Z7591,(R u79 Z660 79)⟩,⟨Z1479,Z5315,Z1479,Z1479⟩,⟨Z2253,Z6196,Z2253,Z2253⟩,⟨(R u63 Z3237 63),(R Z7017 u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4771 u72 72),(R Z7694 u116 116),(R u79 Z788 79)⟩,⟨Z1772,Z5488,Z1772,Z1772⟩,⟨(R Z2399 u102 102),(R Z6438 u116 116),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3505,(R Z7125 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3794,(R Z7245 u116 116),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u24 Z1090 24),(R Z4902 u72 72),(R (R Z7844 u108 108) u118 118),(R u24 Z1090 24)⟩,⟨Z2010,Z5837,Z2010,Z2010⟩,⟨(R u49 Z2706 49),(R Z6635 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z446 65),Z4176,Z7370,(R u65 Z446 65)⟩,⟨(R u58 (R u26 Z1304 26) 58),Z5205,(R u58 (R u26 Z1304 26) 58),(R u58 (R u26 Z1304 26) 58)⟩,⟨Z2138,(R Z6090 u116 116),Z2138,Z2138⟩,⟨(R u127 Z3061 127),(R Z6930 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z705,Z4636,(R Z7627 u116 116),Z705⟩,⟨(R u32 Z1503 32),Z5378,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2319,(R Z6222 u116 116),Z2319,Z2319⟩,⟨(R u127 Z3261 127),Z7043,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z909,(R Z4794 u72 72),(R Z7715 u116 116),Z909⟩,⟨Z1818,Z5507,Z1818,Z1818⟩,⟨Z2478,Z6495,Z2478,Z2478⟩,⟨Z3595,Z7148,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3861,Z7265,(R u1 Z213 1)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5078,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2037,Z5854,Z2037,Z2037⟩,⟨(R u63 Z2826 63),(R Z6675 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z512,Z4286,(R Z7429 u108 108),Z512⟩,⟨Z1375,Z5248,Z1375,Z1375⟩,⟨(R u58 Z2156 58),Z6130,(R u58 Z2156 58),(R u58 Z2156 58)⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R Z6977 u108 108),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z723,Z4682,(R Z7649 u116 116),Z723⟩,⟨(R (R Z1547 u90 90) u96 96),Z5410,(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨Z2351,Z6268,Z2351,Z2351⟩,⟨(R u127 Z3296 127),(R Z7065 u116 116),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z964,(R Z4826 u72 72),Z7742,Z964⟩,⟨(R u68 Z1857 68),Z5698,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u113 Z2527 113),Z6540,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3644,(R Z7168 u118 118),Z3644,Z3644⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3661,Z7178,(R u1 Z4 1)⟩,⟨(R u24 Z971 24),(R Z4836 u72 72),Z7748,(R u24 Z971 24)⟩,⟨Z1897,Z5707,Z1897,Z1897⟩,⟨(R u113 Z2532 113),Z6547,(R u113 Z2532 113),(R u113 Z2532 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3875,(R Z7270 u118 118),(R u65 Z232 65)⟩,⟨Z1171,Z5084,Z1171,Z1171⟩,⟨(R u38 Z2042 38),Z5859,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R u127 Z2846 127),(R (R Z6682 u108 108) u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4303,Z7445,(R u79 (R u76 Z544 76) 79)⟩,⟨Z1390,Z5273,Z1390,Z1390⟩,⟨(R (R Z2183 u108 108) u122 122),Z6139,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R u63 Z3140 63),Z6983,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4693,(R Z7657 u116 116),(R u15 Z732 15)⟩,⟨(R (R Z1552 u90 90) u96 96),Z5416,(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u38 Z2357 38),(R Z6283 u116 116),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3320,Z7096,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3718,(R Z7200 u118 118),(R u65 Z29 65)⟩,⟨Z1023,(R Z4867 u72 72),(R Z7771 u108 108),Z1023⟩,⟨(R u38 Z1932 38),Z5779,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u58 (R u49 Z2549 49) 58),Z6579,(R u58 (R u49 Z2549 49) 58),(R u58 (R u49 Z2549 49) 58)⟩⟩,⟨⟨(R (R Z297 u72 72) u102 102),(R Z3998 u72 72),(R Z7302 u108 108),(R (R Z297 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1200 24) 32),Z5152,(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R (R Z2079 u72 72) u102 102),Z6034,(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨(R (R Z2910 u88 88) u116 116),Z6892,(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩⟩,⟨⟨(R u15 Z621 15),Z4432,(R Z7573 u108 108),(R u15 Z621 15)⟩,⟨(R u76 Z1440 76),Z5303,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R Z2236 u108 108),(R Z6164 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3213,Z7001,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z754 79),(R Z4756 u72 72),(R (R Z7679 u108 108) u116 116),(R u79 Z754 79)⟩,⟨Z1736,Z5468,Z1736,Z1736⟩,⟨Z2380,Z6404,Z2380,Z2380⟩,⟨Z3463,(R Z7113 u108 108),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,Z7231,(R u65 Z66 65)⟩,⟨(R u24 Z1079 24),(R Z4891 u72 72),(R Z7812 u116 116),(R u24 Z1079 24)⟩,⟨Z1983,Z5825,Z1983,Z1983⟩,⟨Z2664,(R Z6612 u108 108),Z2664,Z2664⟩⟩,⟨⟨(R u24 Z369 24),(R Z4046 u72 72),(R Z7351 u118 118),(R u24 Z369 24)⟩,⟨(R u26 Z1291 26),Z5186,(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2121,Z6068,Z2121,Z2121⟩,⟨(R u58 (R u26 Z2984 26) 58),Z6911,(R u58 (R u26 Z2984 26) 58),(R u58 (R u26 Z2984 26) 58)⟩⟩,⟨⟨Z690,Z4572,Z7598,Z690⟩,⟨Z1491,Z5323,Z1491,Z1491⟩,⟨(R Z2264 u12 12),Z6204,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u127 Z3250 127),(R Z7025 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4779 u72 72),Z7701,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1791,Z5495,Z1791,Z1791⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6456,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3546,Z7131,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3810,Z7251,(R u65 Z129 65)⟩,⟨Z1095,Z5061,Z1095,Z1095⟩,⟨Z2025,Z5842,Z2025,Z2025⟩,⟨(R u113 Z2743 113),(R Z6644 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z455,Z4194,(R Z7381 u118 118),Z455⟩,⟨(R u26 Z1309 26),Z5215,(R u26 Z1309 26),(R u26 Z1309 26)⟩,⟨(R u58 Z2144 58),Z6102,(R u58 Z2144 58),(R u58 Z2144 58)⟩,⟨(R u58 Z3085 58),Z6959,(R u58 Z3085 58),(R u58 Z3085 58)⟩⟩,⟨⟨Z711,Z4656,Z7636,Z711⟩,⟨(R u32 (R u26 Z1511 26) 32),Z5393,(R u32 (R u26 Z1511 26) 32),(R u32 (R u26 Z1511 26) 32)⟩,⟨Z2330,Z6236,Z2330,Z2330⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7048 u108 108),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z915 u90 90),(R Z4800 u72 72),(R (R Z7725 u108 108) u118 118),(R Z915 u90 90)⟩,⟨Z1824,Z5635,Z1824,Z1824⟩,⟨(R Z2502 u108 108),(R Z6514 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨Z3616,Z7154,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3682,Z7182,(R u1 Z9 1)⟩,⟨(R u24 Z977 24),(R Z4843 u72 72),(R Z7752 u118 118),(R u24 Z977 24)⟩,⟨(R Z1918 u102 102),Z5765,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2536 113),Z6554,(R u113 Z2536 113),(R u113 Z2536 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3882,(R Z7275 u116 116),(R u65 Z239 65)⟩,⟨(R Z1180 u88 88),Z5089,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u38 Z2046 38),Z5863,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z2852 127),(R Z6692 u116 116),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4332,Z7454,(R u79 Z555 79)⟩,⟨(R u32 (R u26 Z1395 26) 32),Z5288,(R u32 (R u26 Z1395 26) 32),(R u32 (R u26 Z1395 26) 32)⟩,⟨(R Z2187 u122 122),Z6146,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u127 Z3154 127),(R Z6987 u108 108),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4700,Z7663,(R u79 Z742 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z5436,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨Z2361,Z6300,Z2361,Z2361⟩,⟨Z3392,Z7100,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3725,Z7218,(R u65 Z34 65)⟩,⟨Z1052,(R Z4879 u72 72),(R Z7780 u118 118),Z1052⟩,⟨(R u38 Z1936 38),Z5784,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R (R (R Z2593 u116 116) u118 118) u122 122),(R Z6584 u108 108),(R (R (R Z2593 u116 116) u118 118) u122 122),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4018 u72 72),Z7333,(R u15 Z308 15)⟩,⟨Z1235,Z5156,Z1235,Z1235⟩,⟨Z2083,Z6040,Z2083,Z2083⟩,⟨(R u58 (R u49 Z2921 49) 58),(R Z6896 u108 108),(R u58 (R u49 Z2921 49) 58),(R u58 (R u49 Z2921 49) 58)⟩⟩,⟨⟨(R u79 Z646 79),Z4458,(R Z7583 u108 108),(R u79 Z646 79)⟩,⟨Z1464,Z5307,Z1464,Z1464⟩,⟨Z2241,Z6182,Z2241,Z2241⟩,⟨(R Z3226 u122 122),(R Z7007 u118 118),(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4762 u72 72),(R (R Z7685 u116 116) u118 118),(R u15 Z760 15)⟩,⟨(R Z1760 u102 102),Z5472,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2387,Z6411,Z2387,Z2387⟩,⟨Z3489,Z7118,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R Z7235 u116 116),(R u65 Z70 65)⟩,⟨Z1083,(R Z4895 u72 72),(R (R Z7825 u108 108) u118 118),Z1083⟩,⟨Z1999,Z5829,Z1999,Z1999⟩,⟨Z2668,(R Z6619 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z414 1),Z4152,Z7356,(R u1 Z414 1)⟩,⟨(R u58 (R u26 Z1295 26) 58),Z5192,(R u58 (R u26 Z1295 26) 58),(R u58 (R u26 Z1295 26) 58)⟩,⟨Z2130,Z6079,Z2130,Z2130⟩,⟨(R u63 Z3037 63),(R Z6915 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z694,Z4584,Z7612,Z694⟩,⟨Z1495,Z5349,Z1495,Z1495⟩,⟨Z2295,Z6211,Z2295,Z2295⟩,⟨(R u127 Z3254 127),(R Z7031 u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4783 u72 72),Z7706,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1799,Z5499,Z1799,Z1799⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6474 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3574,(R Z7135 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z181 68) 76),Z3823,(R Z7255 u118 118),(R u76 (R u68 Z181 68) 76)⟩,⟨Z1110,Z5069,Z1110,Z1110⟩,⟨Z2030,Z5847,Z2030,Z2030⟩,⟨(R u38 Z2761 38),Z6659,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u76 Z486 76),Z4240,(R Z7393 u118 118),(R u76 Z486 76)⟩,⟨Z1356,Z5220,Z1356,Z1356⟩,⟨(R u58 Z2148 58),Z6110,(R u58 Z2148 58),(R u58 Z2148 58)⟩,⟨Z3091,Z6967,Z3091,Z3091⟩⟩,⟨⟨Z715,Z4664,(R Z7641 u118 118),Z715⟩,⟨(R u32 Z1515 32),Z5401,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2343,Z6248,Z2343,Z2343⟩,⟨(R u63 Z3272 63),Z7053,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z948,(R Z4806 u72 72),Z7733,Z948⟩,⟨Z1832,Z5648,Z1832,Z1832⟩,⟨(R u49 Z2509 49),(R Z6522 u116 116),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3632,Z7159,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3688,(R Z7186 u118 118),(R u65 Z20 65)⟩,⟨Z985,(R Z4848 u72 72),(R Z7757 u118 118),Z985⟩,⟨Z1923,Z5771,Z1923,Z1923⟩,⟨Z2541,(R Z6559 u116 116),Z2541,Z2541⟩⟩,⟨⟨(R u38 Z263 38),Z3886,(R Z7280 u116 116),(R u38 Z263 38)⟩,⟨(R u24 Z1188 24),Z5101,(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2050,Z5868,Z2050,Z2050⟩,⟨(R u24 Z2872 24),(R (R Z6703 u116 116) u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u76 Z594 76),Z4348,(R Z7471 u116 116),(R u76 Z594 76)⟩,⟨(R u32 Z1401 32),Z5294,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2193,(R Z6151 u108 108),Z2193,Z2193⟩,⟨(R u127 Z3165 127),Z6992,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4712,(R Z7668 u108 108),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5442,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2365 38),Z6311,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3420,(R Z7104 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R Z7222 u108 108),(R u1 Z42 1)⟩,⟨Z1065,(R Z4883 u72 72),Z7799,Z1065⟩,⟨(R u38 Z1940 38),Z5788,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u49 Z2610 49),(R Z6592 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4026 u72 72),(R Z7338 u108 108),(R u15 Z320 15)⟩,⟨Z1277,Z5172,Z1277,Z1277⟩,⟨Z2105,Z6054,Z2105,Z2105⟩,⟨(R u113 Z2953 113),Z6902,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z657 79),Z4500,Z7588,(R u79 Z657 79)⟩,⟨(R Z1470 u31 31),Z5311,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2247,Z6192,Z2247,Z2247⟩,⟨(R u63 Z3232 63),Z7012,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4767 u72 72),Z7691,(R u15 Z767 15)⟩,⟨Z1765,Z5484,Z1765,Z1765⟩,⟨(R Z2396 u102 102),(R Z6430 u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3496,Z7122,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3773,Z7241,(R u1 Z104 1)⟩,⟨(R u24 Z1087 24),(R Z4899 u72 72),(R Z7833 u108 108),(R u24 Z1087 24)⟩,⟨Z2006,Z5834,Z2006,Z2006⟩,⟨Z2672,Z6631,Z2672,Z2672⟩⟩,⟨⟨(R u65 Z437 65),Z4168,Z7363,(R u65 Z437 65)⟩,⟨(R u58 (R u26 Z1301 26) 58),Z5198,(R u58 (R u26 Z1301 26) 58),(R u58 (R u26 Z1301 26) 58)⟩,⟨Z2135,(R Z6084 u108 108),Z2135,Z2135⟩,⟨(R u127 Z3051 127),Z6925,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z702,Z4628,(R Z7616 u118 118),Z702⟩,⟨Z1500,Z5374,Z1500,Z1500⟩,⟨Z2315,(R Z6216 u108 108),Z2315,Z2315⟩,⟨(R u127 Z3258 127),Z7040,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z902,(R Z4791 u72 72),(R Z7710 u118 118),Z902⟩,⟨Z1814,Z5504,Z1814,Z1814⟩,⟨Z2467,(R Z6486 u118 118),Z2467,Z2467⟩,⟨Z3589,Z7145,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u72 72),Z3847,Z7261,(R (R u68 Z190 68) u72 72)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5073,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨(R u38 Z2034 38),Z5851,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2775,(R Z6667 u118 118),Z2775,Z2775⟩⟩,⟨⟨(R u76 Z498 76),Z4256,Z7423,(R u76 Z498 76)⟩,⟨Z1369,Z5243,Z1369,Z1369⟩,⟨(R u58 Z2152 58),Z6124,(R u58 Z2152 58),(R u58 Z2152 58)⟩,⟨(R (R Z3120 u108 108) u122 122),Z6972,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z719,Z4676,Z7646,Z719⟩,⟨Z1535,Z5405,Z1535,Z1535⟩,⟨Z2348,Z6256,Z2348,Z2348⟩,⟨(R u127 Z3292 127),Z7059,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z952,(R Z4810 u72 72),(R Z7738 u116 116),Z952⟩,⟨Z1845,Z5692,Z1845,Z1845⟩,⟨(R u49 Z2524 49),Z6536,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3639,(R (R Z7164 u108 108) u116 116),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3701,Z7192,(R u65 Z24 65)⟩,⟨(R u68 Z999 68),(R Z4863 u72 72),(R Z7763 u116 116),(R u68 Z999 68)⟩,⟨(R u38 Z1928 38),Z5775,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u49 Z2545 49),(R Z6564 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z290,(R Z3986 u72 72),(R Z7287 u116 116),Z290⟩,⟨(R u32 (R u24 Z1193 24) 32),Z5135,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2064,Z5872,Z2064,Z2064⟩,⟨(R (R Z2906 u116 116) u118 118),Z6888,(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩⟩,⟨⟨(R u76 (R u68 Z605 68) 76),Z4358,Z7567,(R u76 (R u68 Z605 68) 76)⟩,⟨(R u32 Z1412 32),Z5299,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2214,(R Z6158 u116 116),Z2214,Z2214⟩,⟨(R u58 Z3194 58),(R Z6996 u108 108),(R u58 Z3194 58),(R u58 Z3194 58)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4751 u72 72),(R Z7673 u108 108),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5450,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2371,(R Z6332 u108 108),Z2371,Z2371⟩,⟨Z3456,Z7109,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3745,Z7227,(R u68 (R u65 Z62 65) 68)⟩,⟨Z1075,(R Z4887 u72 72),(R Z7806 u118 118),Z1075⟩,⟨(R u38 Z1944 38),Z5820,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u113 Z2635 113),Z6604,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4036 u72 72),Z7343,(R u79 Z344 79)⟩,⟨(R Z1285 u90 90),Z5179,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2112,Z6062,Z2112,Z2112⟩,⟨(R Z2961 u122 122),Z6907,(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨Z669,Z4564,(R Z7592 u108 108),Z669⟩,⟨Z1480,Z5317,Z1480,Z1480⟩,⟨Z2254,Z6199,Z2254,Z2254⟩,⟨(R u63 Z3238 63),Z7018,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4774 u72 72),(R Z7695 u118 118),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1783,Z5490,Z1783,Z1783⟩,⟨(R Z2400 u102 102),(R Z6442 u118 118),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3510,(R Z7126 u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3795,(R Z7246 u118 118),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u24 Z1091 24),(R Z4903 u72 72),(R (R (R Z7846 u108 108) u116 116) u118 118),(R u24 Z1091 24)⟩,⟨Z2013,Z5838,Z2013,Z2013⟩,⟨(R u49 Z2707 49),(R Z6636 u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z447 65),Z4180,(R Z7374 u116 116),(R u65 Z447 65)⟩,⟨(R u26 Z1305 26),Z5206,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨(R u58 Z2139 58),(R Z6091 u116 116),(R u58 Z2139 58),(R u58 Z2139 58)⟩,⟨(R u127 Z3062 127),Z6935,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z706,Z4638,(R (R Z7630 u116 116) u118 118),Z706⟩,⟨(R u32 Z1504 32),Z5379,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2326,(R Z6223 u116 116),Z2326,Z2326⟩,⟨(R u127 Z3262 127),Z7044,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R Z911 u90 90),(R Z4795 u72 72),(R Z7716 u118 118),(R Z911 u90 90)⟩,⟨Z1819,Z5508,Z1819,Z1819⟩,⟨Z2479,Z6496,Z2479,Z2479⟩,⟨Z3596,(R Z7149 u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,Z7266,(R u65 Z221 65)⟩,⟨Z1129,Z5080,Z1129,Z1129⟩,⟨Z2038,Z5855,Z2038,Z2038⟩,⟨(R u127 Z2834 127),(R Z6676 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z529 15),Z4288,(R Z7432 u118 118),(R u15 Z529 15)⟩,⟨Z1376,Z5255,Z1376,Z1376⟩,⟨Z2167,Z6131,Z2167,Z2167⟩,⟨Z3124,Z6978,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z726 15),Z4684,(R Z7650 u118 118),(R u15 Z726 15)⟩,⟨(R (R Z1548 u90 90) u96 96),Z5412,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨Z2352,Z6272,Z2352,Z2352⟩,⟨(R u127 Z3298 127),(R Z7066 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z966,(R Z4828 u72 72),(R Z7743 u108 108),Z966⟩,⟨(R (R Z1865 u108 108) u116 116),Z5700,(R (R Z1865 u108 108) u116 116),(R (R Z1865 u108 108) u116 116)⟩,⟨(R u113 Z2528 113),Z6542,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3647,(R (R Z7170 u116 116) u118 118),Z3647,Z3647⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3665,Z7179,(R u1 Z6 1)⟩,⟨Z972,(R Z4837 u72 72),(R Z7749 u108 108),Z972⟩,⟨Z1911,Z5762,Z1911,Z1911⟩,⟨(R u113 Z2533 113),Z6548,(R u113 Z2533 113),(R u113 Z2533 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3879,Z7272,(R u65 Z233 65)⟩,⟨(R Z1176 u88 88),Z5085,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u38 Z2043 38),Z5860,(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R u127 Z2847 127),(R (R Z6683 u108 108) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4304,Z7446,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1392,Z5274,Z1392,Z1392⟩,⟨(R Z2184 u108 108),Z6140,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3151 127),Z6984,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4694,(R Z7658 u118 118),(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5417,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2358,(R Z6284 u116 116),Z2358,Z2358⟩,⟨Z3324,Z7097,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3719,Z7215,(R u65 Z30 65)⟩,⟨Z1046,(R Z4876 u72 72),(R Z7774 u118 118),Z1046⟩,⟨(R u38 Z1933 38),Z5780,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u58 (R u49 Z2550 49) 58),Z6580,(R u58 (R u49 Z2550 49) 58),(R u58 (R u49 Z2550 49) 58)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4002 u72 72),(R Z7305 u118 118),(R Z298 u102 102)⟩,⟨(R u24 Z1201 24),Z5153,(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2080 u72 72) u102 102),Z6035,(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),Z6893,(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4444,(R Z7576 u118 118),(R u15 Z622 15)⟩,⟨(R (R Z1442 u90 90) u96 96),Z5304,(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2237 u108 108),Z6170,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3219,Z7002,Z3219,Z3219⟩⟩,⟨⟨(R u79 Z755 79),(R Z4758 u72 72),(R (R Z7680 u108 108) u118 118),(R u79 Z755 79)⟩,⟨Z1752,Z5469,Z1752,Z1752⟩,⟨Z2381,Z6406,Z2381,Z2381⟩,⟨Z3465,Z7114,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,Z7232,(R u65 Z67 65)⟩,⟨(R u24 Z1080 24),(R Z4892 u72 72),(R Z7813 u118 118),(R u24 Z1080 24)⟩,⟨Z1989,Z5826,Z1989,Z1989⟩,⟨Z2665,Z6615,Z2665,Z2665⟩⟩,⟨⟨(R u24 Z373 24),Z4142,Z7353,(R u24 Z373 24)⟩,⟨(R u58 (R u26 Z1292 26) 58),Z5188,(R u58 (R u26 Z1292 26) 58),(R u58 (R u26 Z1292 26) 58)⟩,⟨Z2122,Z6071,Z2122,Z2122⟩,⟨(R u58 Z2986 58),(R Z6912 u108 108),(R u58 Z2986 58),(R u58 Z2986 58)⟩⟩,⟨⟨Z691,Z4574,Z7601,Z691⟩,⟨Z1492,Z5324,Z1492,Z1492⟩,⟨(R Z2265 u12 12),Z6207,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨(R u127 Z3251 127),(R Z7027 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z4780 u72 72),(R Z7702 u116 116),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1796,Z5496,Z1796,Z1796⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6460,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3547,(R Z7132 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3811,(R Z7252 u108 108),(R u65 Z130 65)⟩,⟨Z1096,Z5063,Z1096,Z1096⟩,⟨Z2027,Z5843,Z2027,Z2027⟩,⟨(R u113 Z2744 113),(R Z6647 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z459,Z4216,(R (R Z7389 u108 108) u116 116),Z459⟩,⟨Z1341,Z5216,Z1341,Z1341⟩,⟨Z2145,Z6104,Z2145,Z2145⟩,⟨(R u58 Z3086 58),Z6960,(R u58 Z3086 58),(R u58 Z3086 58)⟩⟩,⟨⟨Z712,Z4657,(R Z7638 u108 108),Z712⟩,⟨(R u32 (R u26 Z1512 26) 32),Z5394,(R u32 (R u26 Z1512 26) 32),(R u32 (R u26 Z1512 26) 32)⟩,⟨Z2338,Z6242,Z2338,Z2338⟩,⟨(R u63 Z3269 63),Z7049,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z917,(R Z4801 u72 72),(R Z7727 u116 116),Z917⟩,⟨Z1826,Z5636,Z1826,Z1826⟩,⟨(R Z2503 u108 108),(R Z6515 u108 108),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3618,(R Z7155 u116 116),Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3683,(R Z7183 u108 108),(R u1 Z15 1)⟩,⟨Z979,(R Z4845 u72 72),(R Z7754 u108 108),Z979⟩,⟨(R Z1919 u102 102),Z5766,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2537 113),Z6555,(R u113 Z2537 113),(R u113 Z2537 113)⟩⟩,⟨⟨Z244,Z3883,(R Z7276 u118 118),Z244⟩,⟨Z1181,Z5090,Z1181,Z1181⟩,⟨Z2047,Z5864,Z2047,Z2047⟩,⟨Z2855,(R Z6695 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R u79 Z556 79),Z4338,Z7461,(R u79 Z556 79)⟩,⟨(R u26 Z1396 26),Z5289,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨(R (R Z2188 u108 108) u122 122),Z6147,(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R u127 Z3162 127),Z6988,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4704,(R Z7664 u116 116),(R u79 Z743 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5439,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u38 Z2362 38),Z6304,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3395,Z7101,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z35,Z3726,Z7219,Z35⟩,⟨Z1053,(R Z4880 u72 72),(R (R Z7788 u108 108) u116 116),Z1053⟩,⟨(R u38 Z1937 38),Z5785,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2594,Z6587,Z2594,Z2594⟩⟩,⟨⟨(R u15 Z309 15),(R Z4020 u72 72),Z7334,(R u15 Z309 15)⟩,⟨(R u26 Z1236 26),Z5165,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2084,Z6043,Z2084,Z2084⟩,⟨(R u49 Z2926 49),(R Z6898 u116 116),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z647 79),Z4476,Z7584,(R u79 Z647 79)⟩,⟨Z1465,Z5308,Z1465,Z1465⟩,⟨Z2243,Z6184,Z2243,Z2243⟩,⟨(R Z3227 u118 118),Z7009,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4764 u72 72),Z7688,(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1761 u102 102),Z5481,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2390,Z6412,Z2390,Z2390⟩,⟨Z3491,Z7119,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R Z7236 u118 118),(R u65 Z71 65)⟩,⟨Z1084,(R Z4896 u72 72),(R Z7827 u116 116),Z1084⟩,⟨Z2001,Z5831,Z2001,Z2001⟩,⟨Z2669,(R Z6620 u116 116),Z2669,Z2669⟩⟩,⟨⟨(R u1 Z415 1),Z4158,(R Z7357 u108 108),(R u1 Z415 1)⟩,⟨(R u26 Z1296 26),Z5193,(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2131,Z6080,Z2131,Z2131⟩,⟨(R u127 Z3045 127),Z6920,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z695,Z4586,(R Z7613 u108 108),Z695⟩,⟨Z1496,Z5350,Z1496,Z1496⟩,⟨Z2300,Z6212,Z2300,Z2300⟩,⟨(R u127 Z3255 127),(R Z7032 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z864,(R Z4784 u72 72),(R Z7707 u108 108),Z864⟩,⟨Z1808,Z5500,Z1808,Z1808⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6476 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3575,(R Z7140 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3830,Z7257,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1119,Z5070,Z1119,Z1119⟩,⟨(R u38 Z2031 38),Z5848,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u38 Z2767 38),Z6660,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u76 Z489 76),Z4242,(R (R Z7395 u116 116) u118 118),(R u76 Z489 76)⟩,⟨(R Z1362 u31 31),Z5221,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨Z2149,Z6112,Z2149,Z2149⟩,⟨Z3096,(R Z6968 u116 116),Z3096,Z3096⟩⟩,⟨⟨Z716,Z4668,Z7643,Z716⟩,⟨(R u32 Z1516 32),Z5402,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2344,Z6250,Z2344,Z2344⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7056,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨Z949,(R Z4807 u72 72),Z7734,Z949⟩,⟨Z1835,Z5650,Z1835,Z1835⟩,⟨(R u49 Z2510 49),(R Z6528 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3633,(R Z7160 u116 116),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3691,Z7189,(R u65 Z21 65)⟩,⟨(R u24 Z988 24),(R Z4860 u72 72),(R Z7759 u108 108),(R u24 Z988 24)⟩,⟨(R u38 Z1925 38),Z5772,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2542 49),(R Z6560 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩⟩,⟨⟨(R u38 Z267 38),(R Z3978 u72 72),(R Z7281 u118 118),(R u38 Z267 38)⟩,⟨(R u32 (R u24 Z1190 24) 32),Z5121,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2055,Z5869,Z2055,Z2055⟩,⟨(R u24 Z2875 24),(R (R Z6704 u116 116) u118 118),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u76 (R u68 Z599 68) 76),Z4350,(R Z7472 u118 118),(R u76 (R u68 Z599 68) 76)⟩,⟨(R u32 (R u26 Z1405 26) 32),Z5295,(R u32 (R u26 Z1405 26) 32),(R u32 (R u26 Z1405 26) 32)⟩,⟨Z2197,(R Z6152 u108 108),Z2197,Z2197⟩,⟨(R u127 Z3166 127),Z6993,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z747 79),Z4716,Z7669,(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5444,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u38 Z2366 38),Z6312,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨Z3451,(R Z7105 u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z7223,(R u1 Z43 1)⟩,⟨Z1070,(R Z4884 u72 72),(R Z7800 u116 116),Z1070⟩,⟨(R u38 Z1941 38),Z5817,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u113 Z2632 113),(R Z6595 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4028 u72 72),Z7339,(R u79 Z340 79)⟩,⟨Z1280,Z5175,Z1280,Z1280⟩,⟨Z2107,Z6056,Z2107,Z2107⟩,⟨(R u113 Z2955 113),Z6904,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z658 79),Z4502,Z7589,(R u79 Z658 79)⟩,⟨(R Z1471 u31 31),Z5312,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2248,Z6194,Z2248,Z2248⟩,⟨(R u63 Z3233 63),(R Z7013 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),(R Z4768 u72 72),(R Z7692 u108 108),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1770,Z5486,Z1770,Z1770⟩,⟨Z2397,Z6434,Z2397,Z2397⟩,⟨Z3498,(R Z7123 u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3774,(R Z7243 u108 108),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u24 Z1088 24),(R Z4900 u72 72),(R (R Z7835 u108 108) u118 118),(R u24 Z1088 24)⟩,⟨Z2007,Z5835,Z2007,Z2007⟩,⟨Z2673,Z6632,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z440 65),Z4170,(R Z7365 u108 108),(R u65 Z440 65)⟩,⟨(R u26 Z1302 26),Z5200,(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2136,Z6087,Z2136,Z2136⟩,⟨(R u127 Z3056 127),(R Z6927 u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z703,Z4630,Z7619,Z703⟩,⟨(R u32 (R u26 Z1501 26) 32),Z5375,(R u32 (R u26 Z1501 26) 32),(R u32 (R u26 Z1501 26) 32)⟩,⟨Z2317,Z6219,Z2317,Z2317⟩,⟨(R u127 Z3259 127),Z7041,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z903,(R Z4792 u72 72),(R Z7713 u108 108),Z903⟩,⟨Z1815,Z5505,Z1815,Z1815⟩,⟨Z2476,(R Z6488 u118 118),Z2476,Z2476⟩,⟨Z3591,Z7146,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z194,Z3854,(R Z7262 u116 116),Z194⟩,⟨(R (R Z1126 u88 88) u118 118),Z5075,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2035,Z5852,Z2035,Z2035⟩,⟨Z2806,(R Z6668 u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u76 Z500 76),Z4274,Z7424,(R u76 Z500 76)⟩,⟨Z1370,Z5244,Z1370,Z1370⟩,⟨(R u58 Z2153 58),Z6126,(R u58 Z2153 58),(R u58 Z2153 58)⟩,⟨(R (R (R Z3121 u108 108) u116 116) u122 122),Z6974,(R (R (R Z3121 u108 108) u116 116) u122 122),(R (R (R Z3121 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z720,Z4678,(R Z7647 u108 108),Z720⟩,⟨Z1536,Z5406,Z1536,Z1536⟩,⟨Z2349,Z6260,Z2349,Z2349⟩,⟨(R u127 Z3293 127),Z7061,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z960,(R Z4811 u72 72),(R Z7739 u118 118),Z960⟩,⟨(R u68 Z1848 68),Z5693,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u113 Z2525 113),Z6538,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3641,(R (R Z7165 u108 108) u118 118),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3703,Z7195,(R u65 Z25 65)⟩,⟨(R u68 Z1004 68),(R Z4864 u72 72),(R Z7764 u118 118),(R u68 Z1004 68)⟩,⟨(R u38 Z1929 38),Z5776,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u58 (R u49 Z2546 49) 58),Z6571,(R u58 (R u49 Z2546 49) 58),(R u58 (R u49 Z2546 49) 58)⟩⟩,⟨⟨(R Z294 u72 72),(R Z3988 u72 72),(R Z7288 u118 118),(R Z294 u72 72)⟩,⟨(R u32 (R u24 Z1196 24) 32),Z5136,(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2073,Z6030,Z2073,Z2073⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z6889,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R u76 (R u68 Z608 68) 76),Z4360,Z7568,(R u76 (R u68 Z608 68) 76)⟩,⟨(R u76 Z1428 76),Z5300,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2229,(R Z6159 u116 116),Z2229,Z2229⟩,⟨(R u58 Z3195 58),Z6997,(R u58 Z3195 58),(R u58 Z3195 58)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4752 u72 72),Z7674,(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5451,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2375,Z6336,Z2375,Z2375⟩,⟨Z3458,Z7110,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3756,Z7228,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1076,(R Z4888 u72 72),(R Z7808 u108 108),Z1076⟩,⟨(R u38 Z1946 38),Z5821,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u113 Z2636 113),Z6608,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4038 u72 72),Z7346,(R u79 Z346 79)⟩,⟨(R Z1286 u90 90),Z5180,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2113,Z6063,Z2113,Z2113⟩,⟨(R u58 Z2977 58),Z6908,(R u58 Z2977 58),(R u58 Z2977 58)⟩⟩,⟨⟨Z671,Z4565,Z7593,Z671⟩,⟨Z1481,Z5319,Z1481,Z1481⟩,⟨Z2256,Z6200,Z2256,Z2256⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7019 u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4776 u72 72),Z7697,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1786,Z5491,Z1786,Z1786⟩,⟨Z2401,(R Z6444 u118 118),Z2401,Z2401⟩,⟨Z3517,Z7128,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3797,Z7248,(R u65 Z126 65)⟩,⟨(R u24 Z1092 24),Z5057,(R (R Z7849 u116 116) u118 118),(R u24 Z1092 24)⟩,⟨Z2015,Z5839,Z2015,Z2015⟩,⟨(R u49 Z2719 49),Z6639,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z449 65),Z4182,(R Z7375 u118 118),(R u65 Z449 65)⟩,⟨(R u58 (R u26 Z1306 26) 58),Z5207,(R u58 (R u26 Z1306 26) 58),(R u58 (R u26 Z1306 26) 58)⟩,⟨Z2140,(R Z6092 u116 116),Z2140,Z2140⟩,⟨(R u127 Z3063 127),Z6936,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z707,Z4640,Z7633,Z707⟩,⟨(R u26 Z1506 26),Z5380,(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2327,(R Z6226 u118 118),Z2327,Z2327⟩,⟨(R u127 Z3263 127),Z7045,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z912 u90 90),(R Z4796 u72 72),(R Z7718 u108 108),(R Z912 u90 90)⟩,⟨Z1820,Z5596,Z1820,Z1820⟩,⟨Z2494,Z6500,Z2494,Z2494⟩,⟨Z3613,(R Z7150 u118 118),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3866,(R Z7267 u108 108),(R u65 Z225 65)⟩,⟨(R u24 Z1130 24),Z5081,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2039,Z5856,Z2039,Z2039⟩,⟨(R u127 Z2837 127),(R (R Z6678 u108 108) u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4298,Z7437,(R u15 Z531 15)⟩,⟨Z1381,Z5256,Z1381,Z1381⟩,⟨Z2169,Z6132,Z2169,Z2169⟩,⟨(R u63 Z3127 63),(R Z6979 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4685,Z7652,(R u15 Z728 15)⟩,⟨(R (R Z1549 u90 90) u96 96),Z5413,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u38 Z2353 38),(R Z6276 u108 108),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3316 u96 96),Z7071,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩,⟨⟨Z967,(R Z4831 u72 72),Z7744,Z967⟩,⟨Z1871,Z5701,Z1871,Z1871⟩,⟨(R u113 Z2529 113),Z6543,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3649,Z7175,Z3649,Z3649⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3671,Z7180,(R u1 Z7 1)⟩,⟨Z974,(R Z4839 u72 72),Z7750,Z974⟩,⟨Z1912,Z5763,Z1912,Z1912⟩,⟨(R u113 Z2534 113),(R Z6551 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3880,(R Z7273 u108 108),(R u65 Z237 65)⟩,⟨(R Z1177 u88 88),Z5086,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u38 Z2044 38),Z5861,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨(R u127 Z2849 127),(R (R Z6684 u108 108) u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z550 79),Z4306,(R Z7450 u116 116),(R u79 Z550 79)⟩,⟨Z1393,Z5275,Z1393,Z1393⟩,⟨(R (R Z2185 u108 108) u122 122),Z6143,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R u127 Z3152 127),Z6985,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z737 15),Z4696,Z7660,(R u15 Z737 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5431,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u38 Z2359 38),(R Z6286 u118 118),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3326,Z7098,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3721,Z7216,(R u65 Z31 65)⟩,⟨Z1048,(R Z4877 u72 72),(R Z7777 u108 108),Z1048⟩,⟨(R u38 Z1934 38),Z5781,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u49 Z2551 49),(R Z6582 u108 108),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R (R Z299 u72 72) u102 102),(R Z4010 u72 72),Z7322,(R (R Z299 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1202 24) 32),Z5154,(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R Z2081 u72 72),Z6036,(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨Z2912,Z6894,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z634 15),Z4448,Z7578,(R u15 Z634 15)⟩,⟨Z1447,Z5305,Z1447,Z1447⟩,⟨(R Z2238 u108 108),Z6172,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3224 u118 118) u122 122),(R Z7004 u108 108),(R (R Z3224 u118 118) u122 122),(R (R Z3224 u118 118) u122 122)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4760 u72 72),(R Z7682 u116 116),(R u79 Z757 79)⟩,⟨Z1753,Z5470,Z1753,Z1753⟩,⟨Z2384,Z6408,Z2384,Z2384⟩,⟨Z3467,(R Z7115 u116 116),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R Z7233 u108 108),(R u65 Z68 65)⟩,⟨Z1081,(R Z4893 u72 72),(R (R Z7815 u116 116) u118 118),Z1081⟩,⟨Z1990,Z5827,Z1990,Z1990⟩,⟨Z2666,Z6616,Z2666,Z2666⟩⟩,⟨⟨(R Z375 u4 4),Z4144,Z7354,(R Z375 u4 4)⟩,⟨(R u26 Z1293 26),Z5189,(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2125,Z6072,Z2125,Z2125⟩,⟨(R u63 Z3024 63),Z6913,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z692,Z4576,Z7605,Z692⟩,⟨Z1493,Z5325,Z1493,Z1493⟩,⟨(R Z2266 u12 12),Z6208,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R u127 Z3252 127),(R (R Z7028 u108 108) u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4781 u72 72),(R Z7703 u118 118),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1797,Z5497,Z1797,Z1797⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6464,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3566,Z7133,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z175 68) 76),Z3813,Z7253,(R u76 (R u68 Z175 68) 76)⟩,⟨Z1107,Z5066,Z1107,Z1107⟩,⟨Z2028,Z5844,Z2028,Z2028⟩,⟨(R u113 Z2745 113),(R Z6648 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u26 Z478 26),Z4228,(R (R Z7390 u108 108) u118 118),(R u26 Z478 26)⟩,⟨Z1343,Z5218,Z1343,Z1343⟩,⟨(R u58 Z2146 58),Z6106,(R u58 Z2146 58),(R u58 Z2146 58)⟩,⟨(R u58 Z3087 58),Z6961,(R u58 Z3087 58),(R u58 Z3087 58)⟩⟩,⟨⟨Z713,Z4658,Z7639,Z713⟩,⟨(R u32 (R u26 Z1513 26) 32),Z5399,(R u32 (R u26 Z1513 26) 32),(R u32 (R u26 Z1513 26) 32)⟩,⟨Z2339,Z6244,Z2339,Z2339⟩,⟨(R u63 Z3270 63),(R Z7050 u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z939,(R Z4803 u72 72),(R Z7728 u118 118),Z939⟩,⟨Z1829,Z5641,Z1829,Z1829⟩,⟨Z2504,Z6518,Z2504,Z2504⟩,⟨Z3619,(R Z7156 u118 118),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3684,Z7184,(R u1 Z18 1)⟩,⟨(R u24 Z981 24),(R Z4846 u72 72),Z7755,(R u24 Z981 24)⟩,⟨(R Z1920 u102 102),Z5768,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2538 113),Z6556,(R u113 Z2538 113),(R u113 Z2538 113)⟩⟩,⟨⟨Z247,Z3884,(R Z7278 u108 108),Z247⟩,⟨(R u32 (R u24 Z1184 24) 32),Z5096,(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2048,Z5865,Z2048,Z2048⟩,⟨Z2859,(R Z6696 u118 118),Z2859,Z2859⟩⟩,⟨⟨(R u79 Z557 79),Z4342,(R Z7466 u118 118),(R u79 Z557 79)⟩,⟨(R u26 Z1398 26),Z5290,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2189,Z6148,Z2189,Z2189⟩,⟨(R u127 Z3163 127),(R Z6989 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4708,(R Z7665 u118 118),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5440,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2363 38),Z6308,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3397,(R Z7102 u108 108),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z7220,(R u1 Z40 1)⟩,⟨Z1057,(R Z4881 u72 72),(R (R Z7794 u116 116) u118 118),Z1057⟩,⟨(R u38 Z1938 38),Z5786,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u49 Z2597 49),Z6588,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4022 u72 72),Z7335,(R u15 Z315 15)⟩,⟨Z1273,Z5166,Z1273,Z1273⟩,⟨Z2096,Z6044,Z2096,Z2096⟩,⟨(R u49 Z2932 49),(R Z6899 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z648 79),Z4488,(R Z7585 u116 116),(R u79 Z648 79)⟩,⟨(R Z1468 u31 31),Z5309,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2244,Z6186,Z2244,Z2244⟩,⟨(R (R Z3228 u118 118) u122 122),Z7010,(R (R Z3228 u118 118) u122 122),(R (R Z3228 u118 118) u122 122)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4765 u72 72),Z7689,(R u15 Z762 15)⟩,⟨Z1762,Z5482,Z1762,Z1762⟩,⟨Z2393,Z6414,Z2393,Z2393⟩,⟨Z3493,Z7120,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7238,Z88⟩,⟨Z1085,(R Z4897 u72 72),(R Z7828 u118 118),Z1085⟩,⟨Z2002,Z5832,Z2002,Z2002⟩,⟨Z2670,(R Z6623 u118 118),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z426 1),Z4160,(R Z7359 u116 116),(R u1 Z426 1)⟩,⟨(R u58 (R u26 Z1297 26) 58),Z5195,(R u58 (R u26 Z1297 26) 58),(R u58 (R u26 Z1297 26) 58)⟩,⟨Z2133,(R Z6082 u108 108),Z2133,Z2133⟩,⟨(R u127 Z3049 127),Z6922,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z696,Z4588,Z7614,Z696⟩,⟨Z1497,Z5360,Z1497,Z1497⟩,⟨Z2303,(R Z6214 u108 108),Z2303,Z2303⟩,⟨(R u127 Z3256 127),(R (R Z7034 u116 116) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u26 Z875 26),(R Z4786 u72 72),Z7708,(R u26 Z875 26)⟩,⟨Z1812,Z5502,Z1812,Z1812⟩,⟨Z2454,Z6480,Z2454,Z2454⟩,⟨Z3578,Z7141,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u68 Z183 68),Z3831,Z7258,(R u68 Z183 68)⟩,⟨(R Z1123 u88 88),Z5071,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R u38 Z2032 38),Z5849,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u38 Z2769 38),(R Z6663 u116 116),(R u38 Z2769 38),(R u38 Z2769 38)⟩⟩,⟨⟨Z492,Z4246,Z7413,Z492⟩,⟨(R Z1363 u31 31),Z5237,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u58 Z2150 58),Z6118,(R u58 Z2150 58),(R u58 Z2150 58)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R Z6969 u118 118),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩⟩,⟨⟨Z717,Z4672,Z7644,Z717⟩,⟨(R u26 Z1519 26),Z5403,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2345,Z6254,Z2345,Z2345⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7057,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨Z950,(R Z4808 u72 72),(R Z7736 u108 108),Z950⟩,⟨(R Z1843 u4 4),Z5669,(R Z1843 u4 4),(R Z1843 u4 4)⟩,⟨(R u49 Z2514 49),Z6534,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3635,(R Z7161 u118 118),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3697,Z7190,(R u65 Z22 65)⟩,⟨(R Z994 u4 4),(R Z4861 u72 72),(R (R Z7760 u108 108) u116 116),(R Z994 u4 4)⟩,⟨(R u38 Z1926 38),Z5773,(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u58 (R u49 Z2543 49) 58),(R Z6562 u118 118),(R u58 (R u49 Z2543 49) 58),(R u58 (R u49 Z2543 49) 58)⟩⟩,⟨⟨Z268,(R Z3980 u72 72),(R (R Z7284 u108 108) u116 116),Z268⟩,⟨(R u32 (R u24 Z1191 24) 32),Z5125,(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2061,Z5870,Z2061,Z2061⟩,⟨(R u24 Z2878 24),Z6884,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u76 (R u68 Z602 68) 76),Z4354,(R (R Z7481 u108 108) u118 118),(R u76 (R u68 Z602 68) 76)⟩,⟨(R u32 (R u26 Z1407 26) 32),Z5296,(R u32 (R u26 Z1407 26) 32),(R u32 (R u26 Z1407 26) 32)⟩,⟨Z2198,Z6155,Z2198,Z2198⟩,⟨Z3175,Z6994,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z748 79),Z4720,(R Z7670 u116 116),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5446,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2367,Z6323,Z2367,Z2367⟩,⟨Z3452,Z7107,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,(R Z7224 u116 116),(R u1 Z44 1)⟩,⟨Z1072,(R Z4885 u72 72),(R Z7801 u118 118),Z1072⟩,⟨(R u38 Z1942 38),Z5818,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u113 Z2633 113),(R Z6596 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4030 u72 72),(R Z7340 u116 116),(R u79 Z341 79)⟩,⟨(R Z1282 u90 90),Z5177,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2108,Z6059,Z2108,Z2108⟩,⟨(R u113 Z2956 113),Z6905,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z659 79),Z4558,Z7590,(R u79 Z659 79)⟩,⟨Z1478,Z5314,Z1478,Z1478⟩,⟨Z2250,Z6195,Z2250,Z2250⟩,⟨(R u63 Z3234 63),(R Z7014 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4769 u72 72),Z7693,(R u79 (R u76 Z785 76) 79)⟩,⟨Z1771,Z5487,Z1771,Z1771⟩,⟨(R Z2398 u102 102),Z6436,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3500,Z7124,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3793,Z7244,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u24 Z1089 24),(R Z4901 u72 72),(R (R Z7840 u116 116) u118 118),(R u24 Z1089 24)⟩,⟨Z2009,Z5836,Z2009,Z2009⟩,⟨Z2700,(R Z6634 u108 108),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z441 65),Z4172,(R Z7367 u116 116),(R u65 Z441 65)⟩,⟨(R u58 (R u26 Z1303 26) 58),Z5204,(R u58 (R u26 Z1303 26) 58),(R u58 (R u26 Z1303 26) 58)⟩,⟨Z2137,Z6088,Z2137,Z2137⟩,⟨(R u127 Z3057 127),(R Z6929 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z704,Z4634,(R Z7623 u108 108),Z704⟩,⟨(R u32 Z1502 32),Z5376,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2318,Z6220,Z2318,Z2318⟩,⟨(R u127 Z3260 127),Z7042,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z906,(R Z4793 u72 72),Z7714,Z906⟩,⟨Z1817,Z5506,Z1817,Z1817⟩,⟨Z2477,Z6494,Z2477,Z2477⟩,⟨Z3593,(R Z7147 u108 108),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3860,(R Z7263 u118 118),(R u1 Z200 1)⟩,⟨(R Z1127 u118 118),Z5076,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2036,Z5853,Z2036,Z2036⟩,⟨(R u63 Z2814 63),(R Z6674 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z510 u90 90),Z4276,Z7427,(R Z510 u90 90)⟩,⟨Z1371,Z5245,Z1371,Z1371⟩,⟨(R u58 Z2155 58),Z6128,(R u58 Z2155 58),(R u58 Z2155 58)⟩,⟨(R (R Z3122 u108 108) u116 116),Z6975,(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩⟩,⟨⟨Z722,Z4680,Z7648,Z722⟩,⟨Z1546,Z5409,Z1546,Z1546⟩,⟨(R u38 Z2350 38),Z6264,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u127 Z3295 127),(R Z7063 u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z961,(R Z4812 u72 72),Z7741,Z961⟩,⟨(R u68 Z1851 68),Z5694,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u113 Z2526 113),Z6539,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3642,(R Z7167 u116 116),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3704,(R Z7197 u108 108),(R u65 Z26 65)⟩,⟨(R u68 Z1010 68),(R Z4865 u72 72),(R (R Z7766 u116 116) u118 118),(R u68 Z1010 68)⟩,⟨(R u38 Z1930 38),Z5777,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u49 Z2547 49),Z6572,(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z3990 u72 72),(R (R Z7290 u116 116) u118 118),(R (R Z295 u72 72) u102 102)⟩,⟨(R u32 (R u24 Z1197 24) 32),Z5137,(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R Z2077 u102 102),Z6031,(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),Z6890,(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),Z4362,Z7569,(R (R u76 Z614 76) u108 108)⟩,⟨Z1429,Z5301,Z1429,Z1429⟩,⟨Z2231,(R Z6162 u118 118),Z2231,Z2231⟩,⟨(R u58 Z3196 58),(R Z6998 u116 116),(R u58 Z3196 58),(R u58 Z3196 58)⟩⟩,⟨⟨(R u79 Z752 79),(R Z4753 u72 72),(R Z7676 u118 118),(R u79 Z752 79)⟩,⟨Z1712,Z5452,Z1712,Z1712⟩,⟨Z2377,(R Z6338 u116 116),Z2377,Z2377⟩,⟨Z3460,Z7111,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3758,Z7229,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u24 Z1077 24),(R Z4889 u72 72),(R (R Z7809 u108 108) u116 116),(R u24 Z1077 24)⟩,⟨Z1977,Z5823,Z1977,Z1977⟩,⟨(R Z2645 u116 116),(R Z6610 u108 108),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R Z349 u72 72),(R Z4040 u72 72),(R Z7348 u108 108),(R Z349 u72 72)⟩,⟨Z1287,Z5182,Z1287,Z1287⟩,⟨Z2115,Z6064,Z2115,Z2115⟩,⟨(R u58 (R u26 Z2978 26) 58),Z6909,(R u58 (R u26 Z2978 26) 58),(R u58 (R u26 Z2978 26) 58)⟩⟩,⟨⟨Z688,Z4568,(R Z7594 u116 116),Z688⟩,⟨Z1482,Z5320,Z1482,Z1482⟩,⟨Z2259,Z6202,Z2259,Z2259⟩,⟨(R u127 Z3248 127),(R Z7020 u118 118),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4777 u72 72),Z7699,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1788,Z5492,Z1788,Z1788⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6450,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3519,Z7129,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3799,Z7249,(R u65 Z127 65)⟩,⟨Z1093,Z5058,Z1093,Z1093⟩,⟨Z2016,Z5840,Z2016,Z2016⟩,⟨(R u113 Z2738 113),Z6640,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4186,(R Z7378 u108 108),(R u65 Z450 65)⟩,⟨(R u58 (R u26 Z1307 26) 58),Z5212,(R u58 (R u26 Z1307 26) 58),(R u58 (R u26 Z1307 26) 58)⟩,⟨Z2141,(R Z6095 u118 118),Z2141,Z2141⟩,⟨Z3068,Z6939,Z3068,Z3068⟩⟩,⟨⟨Z708,Z4648,Z7634,Z708⟩,⟨(R u26 Z1507 26),Z5381,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2328,(R Z6227 u118 118),Z2328,Z2328⟩,⟨Z3264,Z7046,Z3264,Z3264⟩⟩,⟨⟨Z913,(R Z4797 u72 72),(R Z7723 u108 108),Z913⟩,⟨Z1821,Z5614,Z1821,Z1821⟩,⟨Z2495,Z6507,Z2495,Z2495⟩,⟨Z3614,Z7152,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3868,Z7268,(R u65 Z226 65)⟩,⟨Z1167,Z5082,Z1167,Z1167⟩,⟨Z2040,Z5857,Z2040,Z2040⟩,⟨(R u127 Z2840 127),(R (R Z6679 u108 108) u116 116),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4300,(R Z7441 u116 116),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1388,Z5270,Z1388,Z1388⟩,⟨Z2171,Z6135,Z2171,Z2171⟩,⟨(R u63 Z3128 63),(R Z6980 u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4688,Z7653,(R u15 Z730 15)⟩,⟨(R Z1550 u96 96),Z5414,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨Z2355,Z6278,Z2355,Z2355⟩,⟨Z3317,(R Z7079 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z969,(R Z4834 u72 72),(R Z7745 u116 116),Z969⟩,⟨(R u38 Z1873 38),Z5704,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2530 113),Z6544,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3656,Z7176,Z3656,Z3656⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37048 ok37048)
