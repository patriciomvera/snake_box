import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1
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
private def s18271 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1117009268035223606) (lf 57349) (lf 57349)) (node (lf 15906218155) (lf 115461069619256) (lf 15906218155) (lf 15906218155)) (lf 16712016103) (lf 3162467)) (node (node (lf 11476770955) (lf 1098983323848310826) (lf 11476770955) (lf 11476770955)) (lf 1531963) (lf 132507192107217) (lf 1135009370342899728)) (node (node (lf 7748434236364146507923) (lf 5460866824533992112136) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1053962173196812426) (lf 17249018089) (lf 1117024657037197336)) (node (node (lf 10805813393) (lf 8560117989505461846028) (lf 10805813393) (lf 10805813393)) (lf 1126021967331868874) (lf 3522833) (lf 9150404808059149271080))) (node (node (node (lf 1597579) (lf 138554572144704) (lf 1597579) (lf 1597579)) (node (lf 12550856883) (lf 129755526299716) (lf 12550856883) (lf 12550856883)) (lf 16040960235) (lf 3195253)) (node (node (lf 95118293049477) (lf 15839518828) (lf 95118293049477) (lf 95118293049477)) (lf 11806492703664705601568) (lf 16443662547) (lf 14631010328)) (node (node (lf 14429642899) (lf 9002776794681489833992) (lf 14429642899) (lf 14429642899)) (lf 114912858300615) (lf 140754468946164) (lf 927836091707932716)) (node (node (lf 96218610196615) (lf 9932603412) (lf 96218610196615) (lf 96218610196615)) (lf 1925351) (lf 3359023) (lf 783720897457799212))) (node (node (node (lf 1220741) (lf 1044940126038065160) (lf 1220741) (lf 1220741)) (node (lf 1499191) (lf 134156257230956) (lf 1499191) (lf 1499191)) (lf 139104127639725) (lf 16913031324)) (node (node (lf 13892706443) (lf 945860937456959544) (lf 13892706443) (lf 13892706443)) (lf 12027736550504384708614) (lf 16980549875) (lf 927836086473162776)) (node (node (lf 14698111115) (lf 8707745983091911983112) (lf 14698111115) (lf 14698111115)) (lf 120410819158163) (lf 2023647) (lf 116560716070970)) (node (node (lf 57727112241161) (lf 107763280150566) (lf 57727112241161) (lf 57727112241161)) (lf 16443613413) (lf 3506497) (lf 1080958476085624876))) (node (node (node (lf 13745036271621) (lf 860285395295158292) (lf 13745036271621) (lf 13745036271621)) (node (lf 1515577) (lf 9003074065242245660740) (lf 1515577) (lf 1515577)) (lf 16175194343) (lf 783712106733486096)) (node (node (lf 936828446616682632) (lf 1062972120894373958) (lf 936828446616682632) (lf 936828446616682632)) (lf 15637995657) (lf 16712130743) (lf 1116992771199516696)) (node (node (lf 1564833) (lf 91268860657676) (lf 1564833) (lf 1564833)) (lf 1540295949585891350) (lf 3162371) (lf 138554572505200)) (node (node (lf 129204361732267) (lf 8707746001783609655338) (lf 129204361732267) (lf 129204361732267)) (lf 16577781959) (lf 3490127) (lf 138550142566446)))) (node (node (node (node (lf 548869) (lf 1135039059707428918) (lf 548869) (lf 548869)) (node (lf 1433647) (lf 13153894460) (lf 1433647) (lf 1433647)) (lf 132506789388457) (lf 3178857)) (node (node (lf 11476885643) (lf 13154902084) (lf 11476885643) (lf 11476885643)) (lf 1126004372998078634) (lf 141303419314385) (lf 1116971880478670864)) (node (node (lf 151734215417860) (lf 7453115184498247565320) (lf 151734215417860) (lf 151734215417860)) (lf 5033730061) (lf 16980599019) (lf 783718704608559144)) (node (node (lf 417827) (lf 8707745985290935238668) (lf 417827) (lf 417827)) (lf 9224371956382669815962) (lf 3293461) (lf 1135009371953512488))) (node (node (node (lf 1409359877) (lf 138554572963952) (lf 1409359877) (lf 1409359877)) (node (lf 16308920467) (lf 127556637229126) (lf 16308920467) (lf 16308920467)) (lf 16040943819) (lf 3375481)) (node (node (lf 774704907479523466) (lf 891817741525762098) (lf 774704907479523466) (lf 774704907479523466)) (lf 614467) (lf 16846315731) (lf 774711497837576216)) (node (node (lf 963870385950048390) (lf 107761266884616) (lf 963870385950048390) (lf 963870385950048390)) (lf 8781650092566125297806) (lf 1056879) (lf 138550009102380)) (node (node (lf 127004935774343) (lf 127553281785876) (lf 127004935774343) (lf 127004935774343)) (lf 1990851) (lf 3227955) (lf 1135002775152082988))) (node (node (node (lf 2617319431) (lf 14966423564) (lf 2617319431) (lf 2617319431)) (node (lf 101717107957911) (lf 882806686598266936) (lf 101717107957911) (lf 101717107957911)) (lf 139104127590573) (lf 136352529055808)) (node (node (lf 1187857) (lf 122608700391484) (lf 1187857) (lf 1187857)) (lf 15503909063) (lf 16980582645) (lf 819750793317302296)) (node (node (lf 88521223348365) (lf 9002956938666584981512) (lf 88521223348365) (lf 88521223348365)) (lf 8929188018558074372242) (lf 9445859000902036996286) (lf 113260167282752)) (node (node (lf 15637749927) (lf 129753513033766) (lf 15637749927) (lf 15637749927)) (lf 2007269) (lf 3195205) (lf 1080980470345105452))) (node (node (node (lf 9740061028098481635332) (lf 1044940126843371540) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 31339772715033) (lf 16040943791) (lf 6346436645261274316816)) (node (node (lf 3422724115) (lf 1099000918181838922) (lf 3422724115) (lf 3422724115)) (lf 1908933) (lf 16577781943) (lf 1116994970222805016)) (node (node (lf 1564827) (lf 9395732492) (lf 1564827) (lf 1564827)) (lf 14430134423) (lf 3260675) (lf 774711499179786280)) (node (node (lf 837765199746654346) (lf 11945869362) (lf 837765199746654346) (lf 837765199746654346)) (lf 1908841) (lf 3293523) (lf 1117009267498352686)))) (node (node (node (node (lf 1106053) (lf 116562057609280) (lf 1106053) (lf 1106053)) (node (lf 131403384971431) (lf 14093533244) (lf 131403384971431) (lf 131403384971431)) (lf 136905372803241) (lf 3178861)) (node (node (lf 1155085) (lf 14966931530) (lf 1155085) (lf 1155085)) (lf 35738222026797) (lf 1153054011731804368) (lf 9150666003643397701648)) (node (node (lf 10537312389) (lf 9002641686692668473352) (lf 10537312389) (lf 10537312389)) (lf 892997) (lf 16846315707) (lf 927833892684677160)) (node (node (lf 1417349) (lf 1062963870664851468) (lf 1417349) (lf 1417349)) (lf 23623368736) (lf 3211559) (lf 1116985074618204200))) (node (node (node (lf 4630683653) (lf 860280996443275272) (lf 4630683653) (lf 4630683653)) (node (lf 16443187379) (lf 129755928952906) (lf 16443187379) (lf 16443187379)) (lf 15772246187) (lf 3187075)) (node (node (lf 3154255887) (lf 1062972119552196658) (lf 3154255887) (lf 3154255887)) (lf 1663171) (lf 2007157) (lf 116559507161112)) (node (node (lf 10330428900450345598984) (lf 129751499767816) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 14027448465) (lf 2105583) (lf 1116988375569465390)) (node (node (lf 819750800968704134) (lf 7453286327881157722132) (lf 819750800968704134) (lf 819750800968704134)) (lf 7852597349) (lf 3522871) (lf 9150404810258172526636))) (node (node (node (lf 10134560903) (lf 1004410478438940684) (lf 10134560903) (lf 10134560903)) (node (lf 100617327796375) (lf 8707746009480191049784) (lf 100617327796375) (lf 100617327796375)) (lf 1135039063399415980) (lf 756683904919994384)) (node (node (lf 1224996691971768328) (lf 909834889686761540) (lf 1224996691971768328) (lf 1224996691971768328)) (lf 14027382981) (lf 16980549861) (lf 1080959575597105176)) (node (node (lf 87971467575436) (lf 81373255860236) (lf 87971467575436) (lf 87971467575436)) (lf 16443416787) (lf 8658034753) (lf 136349911810112)) (node (node (lf 15637749897) (lf 11408998442) (lf 15637749897) (lf 15637749897)) (lf 7047274535) (lf 3162439) (lf 1135043457082916908))) (node (node (node (lf 92918464454789) (lf 1062972118746890278) (lf 92918464454789) (lf 92918464454789)) (lf 66524816023593) (lf 8855513644349823500462) (lf 774698305040252944)) (node (node (lf 10403094675) (lf 129757339058284) (lf 10403094675) (lf 10403094675)) (lf 15638077577) (lf 66528306077753) (lf 131948912050200)) (node (node (lf 8191210140627507527822) (lf 13959790604) (lf 8191210140627507527822) (lf 8191210140627507527822)) (lf 9076798001593970114710) (lf 3178761) (lf 1135001675372003368)) (node (node (lf 1053944579064422538) (lf 127555295051826) (lf 1053944579064422538) (lf 1053944579064422538)) (lf 66528037642281) (lf 3318163) (lf 9150422830154240180278)))) (node (node (node (node (lf 1138823) (lf 131955623329856) (lf 1138823) (lf 1138823)) (node (lf 1071961176664227982) (lf 108864805060676) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 1925227) (lf 3482023)) (node (node (lf 95118293049483) (lf 14966997074) (lf 95118293049483) (lf 95118293049483)) (lf 516143) (lf 7852679219) (lf 100066027552792)) (node (node (lf 1237015) (lf 93467615510536) (lf 1237015) (lf 1237015)) (lf 1495254454881517580) (lf 139105067245805) (lf 1080956280015552552)) (node (node (lf 30239724199943) (lf 7231889370199221420052) (lf 30239724199943) (lf 30239724199943)) (lf 106994141370981130044981282) (lf 3195179) (lf 138553096208424))) (node (node (node (lf 13221568645) (lf 105012487749640) (lf 13221568645) (lf 13221568645)) (node (lf 1515669) (lf 16376266868) (lf 1515669) (lf 1515669)) (lf 7584194605) (lf 107213658325016)) (node (node (lf 9731956871) (lf 891817741928415288) (lf 9731956871) (lf 9731956871)) (lf 14295801989) (lf 204517216788580) (lf 783720896249823256)) (node (node (lf 14698127515) (lf 8707664918298619166728) (lf 14698127515) (lf 14698127515)) (lf 63227757748243) (lf 2056431) (lf 116560447635510)) (node (node (lf 1035927981531652230) (lf 93469628776486) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 7852564549) (lf 3350935) (lf 9150422824656682041388))) (node (node (node (lf 11208417415) (lf 1099000914021089292) (lf 11208417415) (lf 11208417415)) (node (lf 9076653869361651925158) (lf 8707773037675025088580) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7584211023) (lf 116557896417296)) (node (node (lf 114908697043081) (lf 1098986074036666436) (lf 114908697043081) (lf 114908697043081)) (lf 15638077639) (lf 8121147479) (lf 100059853537304)) (node (node (lf 188431) (lf 7453151215494289850380) (lf 188431) (lf 188431)) (lf 16443416725) (lf 17249050873) (lf 131955623690352)) (node (node (lf 32438747488267) (lf 127554758180906) (lf 32438747488267) (lf 32438747488267)) (lf 15638257863) (lf 3342663) (lf 954865387261345838))) (node (node (node (lf 1138699) (lf 882810541734133802) (lf 1138699) (lf 1138699)) (lf 12416639145) (lf 1657395039200723052) (lf 1135002773273034768)) (node (node (lf 14161207443) (lf 1098993770618060882) (lf 14161207443) (lf 14161207443)) (lf 129206509461643) (lf 16712130793) (lf 131955623329816)) (node (node (lf 270361) (lf 828739301277106188) (lf 270361) (lf 270361)) (lf 16644751572) (lf 3326217) (lf 9150368779262130241576)) (node (node (lf 59926403964941) (lf 107764488110136) (lf 59926403964941) (lf 59926403964941)) (lf 13282196226605860028456) (lf 3473761) (lf 1080963973643763766))))) (node (node (node (node (node (lf 90117) (lf 138552693669942) (lf 90117) (lf 90117)) (node (lf 130303739125901) (lf 127555697705016) (lf 130303739125901) (lf 130303739125901)) (lf 136904835915945) (lf 3195235)) (node (node (lf 13624254603) (lf 12819251250) (lf 13624254603) (lf 13624254603)) (lf 33539064487979) (lf 141303419347177) (lf 116557896744976)) (node (node (lf 151734215417874) (lf 6124949611188743929864) (lf 151734215417874) (lf 151734215417874)) (lf 8634058124478159274122) (lf 16712016057) (lf 138554572144664)) (node (node (lf 10805805200) (lf 8707691942095406694412) (lf 10805805200) (lf 10805805200)) (lf 999919527894007962) (lf 3178773) (lf 1135007172930224168))) (node (node (node (lf 873778601320824964) (lf 138555109081152) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 12282388627) (lf 134153572876356) (lf 12282388627) (lf 12282388627)) (lf 16846266603) (lf 3277173)) (node (node (lf 6346382602072256233604) (lf 16376127604) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 11806492703664705568800) (lf 16443662515) (lf 131951865233432)) (node (node (lf 12282159239) (lf 97865662087176) (lf 12282159239) (lf 12282159239)) (lf 131405666967755) (lf 140754468946156) (lf 116559776546860)) (node (node (lf 127005338443943) (lf 107762072190996) (lf 127005338443943) (lf 127005338443943)) (lf 1990887) (lf 3506479) (lf 7600842279266732589100))) (node (node (node (lf 13221666949) (lf 1098983321566609416) (lf 13221666949) (lf 13221666949)) (node (lf 31339772796967) (lf 936856486578520114) (lf 31339772796967) (lf 31339772796967)) (lf 139104396091621) (lf 107213658521640)) (node (node (lf 11745222791) (lf 1044940129259290680) (lf 11745222791) (lf 11745222791)) (lf 14430101703) (lf 16443662549) (lf 116559775629336)) (node (node (lf 14698373275) (lf 9002893888271801679880) (lf 14698373275) (lf 14698373275)) (lf 133605092909203) (lf 2023615) (lf 1080966175620202554)) (node (node (lf 57728185999369) (lf 108862791794726) (lf 57728185999369) (lf 57728185999369)) (lf 15906676933) (lf 3522881) (lf 1116987273641459756))) (node (node (node (lf 22541129293829) (lf 860288693830090772) (lf 22541129293829) (lf 22541129293829)) (node (lf 35737953558569) (lf 1062963874825601098) (lf 35737953558569) (lf 35737953558569)) (lf 16175194319) (lf 837755302262030352)) (node (node (lf 936836693155233932) (lf 1098987173548294214) (lf 936836693155233932) (lf 936836693155233932)) (lf 1712325) (lf 16577880279) (lf 138550679355416)) (node (node (lf 1826977) (lf 8560036924712169029644) (lf 1826977) (lf 1826977)) (lf 1540295949585793046) (lf 3187075) (lf 138555109376120)) (node (node (lf 129204227498123) (lf 8707809052178392956970) (lf 129204227498123) (lf 129204227498123)) (lf 16577781927) (lf 3162451) (lf 954876382377787438)))) (node (node (node (node (lf 155655) (lf 1135020368277913658) (lf 155655) (lf 155655)) (node (lf 11142328850567594852366) (lf 13288128572) (lf 11142328850567594852366) (lf 11142328850567594852366)) (lf 16712016101) (lf 3211625)) (node (node (lf 13624369291) (lf 14966882372) (lf 13624369291) (lf 13624369291)) (lf 1126004372998078618) (lf 1153054011731837160) (lf 138548129300496)) (node (node (lf 10537312403) (lf 7748263089678137262088) (lf 10537312403) (lf 10537312403)) (lf 893003) (lf 16980599003) (lf 819747501627588648)) (node (node (lf 1417385) (lf 8707754992490189996044) (lf 1417385) (lf 1417385)) (lf 1827035) (lf 3326229) (lf 927833887450071080))) (node (node (node (lf 4630585349) (lf 138555109884024) (lf 4630585349) (lf 4630585349)) (node (lf 133602945163411) (lf 129755660517446) (lf 133602945163411) (lf 133602945163411)) (lf 16040943787) (lf 3424633)) (node (node (lf 774704907278172292) (lf 909832140035276850) (lf 774704907278172292) (lf 774704907278172292)) (lf 680003) (lf 16846315699) (lf 783718697226534936)) (node (node (lf 18143619751945) (lf 111059801817096) (lf 18143619751945) (lf 18143619751945)) (lf 8781650092566125265038) (lf 974959) (lf 95667981123630)) (node (node (lf 100617059360903) (lf 129752305074196) (lf 100617059360903) (lf 100617059360903)) (lf 1089999768121016514) (lf 3309875) (lf 6863008545114027376684))) (node (node (node (lf 4764803079) (lf 1004400582834143244) (lf 4764803079) (lf 4764803079)) (node (lf 135802102669491) (lf 7453367412465659838520) (lf 135802102669491) (lf 135802102669491)) (lf 1135039063399416036) (lf 14631469251)) (node (node (lf 1224988445433233416) (lf 127556167467068) (lf 1224988445433233416) (lf 1224988445433233416)) (lf 14430036103) (lf 16712114405) (lf 837765192095219736)) (node (node (lf 720662262378037388) (lf 8707908112678497615880) (lf 720662262378037388) (lf 720662262378037388)) (lf 8929206032956583854226) (lf 2105473) (lf 14228357184)) (node (node (lf 128104447402121) (lf 134151559610406) (lf 128104447402121) (lf 128104447402121)) (lf 1876165) (lf 3260741) (lf 1117009267364134956))) (node (node (node (lf 92918464454791) (lf 1062972117538930708) (lf 92918464454791) (lf 92918464454791)) (lf 66524279136297) (lf 16040911055) (lf 756683906530738192)) (node (node (lf 5570207763) (lf 115462681124946) (lf 5570207763) (lf 5570207763)) (lf 1613961) (lf 16577650871) (lf 138550947823640)) (node (node (lf 1826971) (lf 107761535320076) (lf 1826971) (lf 1826971)) (lf 16577650887) (lf 3285391) (lf 7600833269868454576168)) (node (node (lf 1053944579064430763) (lf 107764085456946) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 66528037642343) (lf 3342675) (lf 138552693604398)))) (node (node (node (node (lf 1138821) (lf 1117005965339246656) (lf 1138821) (lf 1138821)) (node (lf 855780147877691534) (lf 15570108476) (lf 855780147877691534) (lf 855780147877691534)) (lf 16175145129) (lf 3285391)) (node (node (lf 3020038157) (lf 1704127) (lf 3020038157) (lf 3020038157)) (lf 173726931304492) (lf 1153054011597586640) (lf 92369446043672)) (node (node (lf 117108525670533) (lf 81372987424776) (lf 117108525670533) (lf 117108525670533)) (lf 565261) (lf 16846250203) (lf 116559508111400)) (node (node (lf 1876141) (lf 8560235083095773691916) (lf 1876141) (lf 1876141)) (lf 843877) (lf 3309863) (lf 138549739913256))) (node (node (node (lf 9463472261) (lf 12818907144) (lf 9463472261) (lf 9463472261)) (node (lf 1466517) (lf 14094565458) (lf 1466517) (lf 1466517)) (lf 9224444023324234301610) (lf 3219847)) (node (node (lf 5301739535) (lf 105015708975160) (lf 5301739535) (lf 5301739535)) (lf 1728707) (lf 1675405039932162148) (lf 1080956277062172696)) (node (node (lf 10537361555) (lf 134149546344456) (lf 10537361555) (lf 10537361555)) (lf 132505178595473) (lf 2105567) (lf 138550143320110)) (node (node (lf 1035927981531660455) (lf 7453367392674450538516) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 7047258181) (lf 3178809) (lf 1135007173198659628))) (node (node (node (lf 11208302727) (lf 114362028228620) (lf 11208302727) (lf 11208302727)) (node (lf 135801968418983) (lf 8707773031077955321912) (lf 135801968418983) (lf 135801968418983)) (lf 1135037413930598572) (lf 774698303697911824)) (node (node (lf 79724190736521) (lf 122609506746436) (lf 79724190736521) (lf 79724190736521)) (lf 1630405) (lf 16980549845) (lf 1116988373152940056)) (node (node (lf 86321998758028) (lf 6567707499954620760076) (lf 86321998758028) (lf 86321998758028)) (lf 14295916693) (lf 1056881) (lf 16912711744)) (node (node (lf 1044936279962468488) (lf 107763548586026) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 6912794663) (lf 3211591) (lf 819750793988456494))) (node (node (node (lf 9731907717) (lf 12819185706) (lf 9731907717) (lf 9731907717)) (lf 66524816023577) (lf 1974385) (lf 954857688666570768)) (node (node (lf 12013707411) (lf 134154378797172) (lf 12013707411) (lf 12013707411)) (lf 1908873) (lf 13872528070710259515448) (lf 136347495432216)) (node (node (lf 1318945) (lf 127552744914956) (lf 1318945) (lf 1318945)) (lf 1761493) (lf 3211529) (lf 783718698434543656)) (node (node (lf 1417261) (lf 129754318340146) (lf 1417261) (lf 1417261)) (lf 13282160193960349040680) (lf 3375457) (lf 1135009372893036598)))) (node (node (node (node (lf 1204359) (lf 136353669906496) (lf 1204359) (lf 1204359)) (node (lf 32439284424723) (lf 111063828348996) (lf 32439284424723) (lf 32439284424723)) (lf 7315742795) (lf 3506545)) (node (node (lf 86321394720901) (lf 15570821224) (lf 86321394720901) (lf 86321394720901)) (lf 1564859) (lf 7718199347) (lf 102265050841112)) (node (node (lf 3691192343) (lf 7231889363602151653384) (lf 3691192343) (lf 3691192343)) (lf 1695823) (lf 141304224719085) (lf 1116985077034582056)) (node (node (lf 88859811084653856798556166) (lf 7453250299084138692628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1892581) (lf 3244331) (lf 9150666016837537234984))) (node (node (node (lf 10000375941) (lf 882810539452432392) (lf 10000375941) (lf 10000375941)) (node (lf 2007225) (lf 129756465823826) (lf 2007225) (lf 2007225)) (lf 13429734148749317144620) (lf 13086752792)) (node (node (lf 11745239183) (lf 909832140437930040) (lf 11745239183) (lf 11745239183)) (lf 1026937276495052932) (lf 139104933028083) (lf 819749693805658136)) (node (node (lf 12550627475) (lf 9002812823478508863496) (lf 12550627475) (lf 12550627475)) (lf 12470512451469747699730) (lf 2056415) (lf 1116992773615976502)) (node (node (lf 1384489) (lf 97867675353126) (lf 1384489) (lf 1384489)) (lf 15906709733) (lf 3375425) (lf 927836086473326636))) (node (node (node (lf 13356032135) (lf 860280997248581652) (lf 13356032135) (lf 13356032135)) (node (lf 9076653869361651925142) (lf 1062963874422947908) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 7584210991) (lf 1116971880478343184)) (node (node (lf 114909770817677) (lf 1099000917779185732) (lf 114909770817677) (lf 114909770817677)) (lf 14027382921) (lf 8121147447) (lf 927841584031383576)) (node (node (lf 1319067) (lf 936830095748923404) (lf 1319067) (lf 1319067)) (lf 134704470204565) (lf 17249050865) (lf 136353670201464)) (node (node (lf 90068884478223274941366282) (lf 129753781469226) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15638257831) (lf 3391821) (lf 9150422825756193669166))) (node (node (node (lf 5033517067) (lf 1004410480452206634) (lf 5033517067) (lf 5033517067)) (lf 16711622839) (lf 1657395039200723048) (lf 819734301314039824)) (node (node (lf 12013756563) (lf 1062977068226936936) (lf 12013756563) (lf 12013756563)) (lf 1053962173398212802) (lf 17249018101) (lf 136353669906456)) (node (node (lf 4362346513) (lf 7231952416195958210572) (lf 4362346513) (lf 4362346513)) (lf 138003407855819) (lf 3375377) (lf 1135002774883647528)) (node (node (lf 59927477723149) (lf 108863999754296) (lf 59927477723149) (lf 59927477723149)) (lf 136905372803303) (lf 3490145) (lf 1116992771199598646))))) (node (node (node (node (node (lf 155653) (lf 138553096323126) (lf 155653) (lf 155653)) (node (lf 15906218125) (lf 129754720993336) (lf 15906218125) (lf 15906218125)) (lf 15638257833) (lf 3309923)) (node (node (lf 11476787339) (lf 12819300408) (lf 11476787339) (lf 11476787339)) (lf 138001260044443) (lf 132507057856721) (lf 963849490866372624)) (node (node (lf 1243006692703223812) (lf 76974940848136) (lf 1243006692703223812) (lf 1243006692703223812)) (lf 614469) (lf 9445854497302812360888) (lf 138555109081112)) (node (node (lf 319523) (lf 7453367388276404027404) (lf 319523) (lf 319523)) (lf 1126021967331868826) (lf 3195157) (lf 837761893963087912))) (node (node (node (lf 1089541) (lf 136354073313400) (lf 1089541) (lf 1089541)) (node (lf 16308953267) (lf 13960265798) (lf 16308953267) (lf 16308953267)) (lf 15906726091) (lf 3309941)) (node (node (lf 702640716170477700) (lf 882810542271004722) (lf 702640716170477700) (lf 702640716170477700)) (lf 565315) (lf 16577880275) (lf 136349911810072)) (node (node (lf 14429642887) (lf 101164197019656) (lf 14429642887) (lf 14429642887)) (lf 114912858300559) (lf 139105000128748) (lf 1080958479038808108)) (node (node (lf 100616656707719) (lf 111060607123476) (lf 100616656707719) (lf 100616656707719)) (lf 1892547) (lf 3162419) (lf 954858790057263148))) (node (node (node (lf 1613957) (lf 1004396184787566604) (lf 1613957) (lf 1613957)) (node (lf 93696104730989123407757334) (lf 945870282903142450) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 132507057823917) (lf 1116999921246863400)) (node (node (lf 13892706439) (lf 1098983324787834936) (lf 13892706439) (lf 13892706439)) (lf 15503843527) (lf 139104933028069) (lf 1116987273641295896)) (node (node (lf 8043618171440365453450) (lf 9002920909869565952008) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 8929206034056162730178) (lf 1958111) (lf 1116994972639232058)) (node (node (lf 12416524455) (lf 13960003622) (lf 12416524455) (lf 12416524455)) (lf 1941733) (lf 3547567) (lf 138550008348716))) (node (node (node (lf 22541666230281) (lf 882810540257738772) (lf 22541666230281) (lf 22541666230281)) (node (lf 35737953558553) (lf 8707908153360427843666) (lf 35737953558553) (lf 35737953558553)) (lf 16175194287) (lf 116558702706704)) (node (node (lf 936836693155233928) (lf 114362766843978) (lf 936836693155233928) (lf 936836693155233928)) (lf 15638077637) (lf 16577880247) (lf 102258876825624)) (node (node (lf 1269911) (lf 93467883945996) (lf 1269911) (lf 1269911)) (lf 14430134471) (lf 3219847) (lf 6420241649148895789096)) (node (node (lf 102816082649227) (lf 8707908131370195288106) (lf 102816082649227) (lf 102816082649227)) (lf 15503777959) (lf 3195219) (lf 963886880167477294)))) (node (node (node (node (lf 155659) (lf 119860996030522) (lf 155659) (lf 155659)) (node (lf 11142328850567594819598) (lf 13556596796) (lf 11142328850567594819598) (lf 11142328850567594819598)) (lf 136904835899561) (lf 3309929)) (node (node (lf 13624500363) (lf 13289119814) (lf 13624500363) (lf 13624500363)) (lf 1126004372998013082) (lf 1085498367919587536) (lf 1117009265485086736)) (node (node (lf 117108525670547) (lf 8559919828922833928200) (lf 117108525670547) (lf 117108525670547)) (lf 614413) (lf 16980598971) (lf 837761900137103400)) (node (node (lf 1384581) (lf 936859782563315724) (lf 1384581) (lf 1384581)) (lf 1827031) (lf 3424537) (lf 116559507357736))) (node (node (node (lf 1409392645) (lf 1135043461646319728) (lf 1409392645) (lf 1409392645)) (node (lf 1089973376620322962) (lf 13960298570) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 16846250187) (lf 3449251)) (node (node (lf 774704907479523460) (lf 945860937054306354) (lf 774704907479523460) (lf 774704907479523460)) (lf 1614019) (lf 16309182643) (lf 819747494782369816)) (node (node (lf 31337759285257) (lf 13959757832) (lf 31337759285257) (lf 31337759285257)) (lf 8781650092016033906830) (lf 2105595) (lf 927837191219560494)) (node (node (lf 127005875364007) (lf 134150351650836) (lf 127005875364007) (lf 127005875364007)) (lf 1876069) (lf 3326259) (lf 819749694476828716))) (node (node (node (lf 4765048839) (lf 1004403881369075724) (lf 4765048839) (lf 4765048839)) (node (lf 101717107859607) (lf 936856486981173304) (lf 101717107859607) (lf 101717107859607)) (lf 9298240007368016167084) (lf 16913219779)) (node (node (lf 1224996691971784716) (lf 134153237332028) (lf 1224996691971784716) (lf 1224996691971784716)) (lf 15503777927) (lf 16712114389) (lf 95661806960664)) (node (node (lf 720662262378037388) (lf 9003074032256896827400) (lf 720662262378037388) (lf 720662262378037388)) (lf 8929206034056095482002) (lf 8658034801) (lf 117658213859392)) (node (node (lf 12416524425) (lf 97867943788586) (lf 12416524425) (lf 12416524425)) (lf 1892455) (lf 3293509) (lf 138552693588012))) (node (node (node (lf 9731907719) (lf 1098983322371915796) (lf 9731907719) (lf 9731907719)) (lf 66524279136281) (lf 16040911023) (lf 9150341744470226436112)) (node (node (lf 5570453523) (lf 122609641062482) (lf 5570453523) (lf 5570453523)) (lf 1908945) (lf 9150697582724241866934) (lf 113254932676632)) (node (node (lf 1237135) (lf 108861046964236) (lf 1237135) (lf 1237135)) (lf 14430036119) (lf 3293443) (lf 954857690277183528)) (node (node (lf 1053937981860438154) (lf 13960101938) (lf 1053937981860438154) (lf 1053937981860438154)) (lf 62129454243881) (lf 3359063) (lf 1135043457217134638)))) (node (node (node (node (lf 1204357) (lf 138552290164800) (lf 1204357) (lf 1204357)) (node (lf 1071961176664260774) (lf 15838576700) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 16712016041) (lf 3375473)) (node (node (lf 86321394720907) (lf 1827024) (lf 86321394720907) (lf 86321394720907)) (lf 532543) (lf 1990771) (lf 94568469331992)) (node (node (lf 14295474325) (lf 8707529810309797806088) (lf 14295474325) (lf 14295474325)) (lf 7315431437) (lf 16846250171) (lf 963862689703706664)) (node (node (lf 125355869667460) (lf 91269397528596) (lf 125355869667460) (lf 125355869667460)) (lf 942181) (lf 3326247) (lf 1117009267095699496))) (node (node (node (lf 10000343173) (lf 860285394489851912) (lf 10000343173) (lf 10000343173)) (node (lf 2007219) (lf 15570960488) (lf 2007219) (lf 2007219)) (lf 1941613) (lf 3416479)) (node (node (lf 5301985295) (lf 882810542673657912) (lf 5301985295) (lf 5301985295)) (lf 1613893) (lf 1675405039932162148) (lf 1116985074618007576)) (node (node (lf 10537361547) (lf 936846588155150344) (lf 10537361547) (lf 10537361547)) (lf 16174948497) (lf 2105535) (lf 837769596718497846)) (node (node (lf 1035923583082487942) (lf 8707745989688981749780) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7852630117) (lf 3326265) (lf 837764092986343468))) (node (node (node (lf 11208351879) (lf 122609506287628) (lf 11208351879) (lf 11208351879)) (node (lf 135801968320663) (lf 8707908139066776682552) (lf 135801968320663) (lf 135801968320663)) (lf 1135039063399366828) (lf 819734300642705424)) (node (node (lf 114908697059469) (lf 1044942878508122180) (lf 114908697059469) (lf 114908697059469)) (lf 15637995717) (lf 16443547861) (lf 138550142418968)) (node (node (lf 87971467526284) (lf 7231790286609372577804) (lf 87971467526284) (lf 87971467526284)) (lf 16443416773) (lf 8657969217) (lf 117661972529238)) (node (node (lf 1400875) (lf 111062083518506) (lf 1400875) (lf 1400875)) (lf 16040927463) (lf 3260743) (lf 954863188238057518))) (node (node (node (lf 11342520453) (lf 860285396771553322) (lf 11342520453) (lf 11342520453)) (lf 66524279021593) (lf 13577380161132323242088) (lf 9150359758868735950864)) (node (node (lf 14161191059) (lf 134155385569396) (lf 14161191059) (lf 14161191059)) (lf 1044949476048404616) (lf 13872528070710259417144) (lf 16911958040)) (node (node (lf 2214797329) (lf 129751768203276) (lf 2214797329) (lf 2214797329)) (lf 2040023) (lf 3260681) (lf 7600842277067709333544)) (node (node (lf 33538124898317) (lf 134152364916786) (lf 33538124898317) (lf 33538124898317)) (lf 13282196222757368004648) (lf 3408225) (lf 927841584031465526)))) (node (node (node (node (lf 1597575) (lf 16913170496) (lf 1597575) (lf 1597575)) (node (lf 11289920813158002606098) (lf 13960249412) (lf 11289920813158002606098) (lf 11289920813158002606098)) (lf 7315742763) (lf 3539313)) (node (node (lf 95117487743109) (lf 15571083368) (lf 95117487743109) (lf 95117487743109)) (lf 1564855) (lf 16577896691) (lf 10469507096)) (node (node (lf 5838675991) (lf 936842190108573704) (lf 5838675991) (lf 5838675991)) (lf 61028197556295) (lf 1153060609606975724) (lf 138549740666920)) (node (node (lf 88859811120682653817520134) (lf 97866467393556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1925349) (lf 3326251) (lf 1135039058767904808))) (node (node (node (lf 1155205) (lf 114362028195848) (lf 1155205) (lf 1155205)) (node (lf 2007189) (lf 129757942218856) (lf 2007189) (lf 2007189)) (lf 139104396091627) (lf 136352529055768)) (node (node (lf 13892722831) (lf 1004413779926663224) (lf 13892722831) (lf 13892722831)) (lf 1630279) (lf 16712114419) (lf 837764092583575576)) (node (node (lf 14698111123) (lf 1062924286098374664) (lf 14698111123) (lf 14698111123)) (lf 1522279351784587282) (lf 2056383) (lf 138550680191030)) (node (node (lf 31338833174537) (lf 101166210285606) (lf 31338833174537) (lf 31338833174537)) (lf 16443580645) (lf 3440961) (lf 116559775793196))) (node (node (node (lf 7305658333200028598407) (lf 12819005460) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651826838) (lf 8707908145663846449220) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 7449731119) (lf 138548128972816)) (node (node (lf 720655664502898824) (lf 114362498408518) (lf 720655664502898824) (lf 720655664502898824)) (lf 1908935) (lf 16712130803) (lf 116560446799896)) (node (node (lf 1319063) (lf 8559955859918876213260) (lf 1319063) (lf 1319063)) (lf 1098995421161226388) (lf 17249018097) (lf 16913170588)) (node (node (lf 90068884532266470469812234) (lf 134151828045866) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 16040911047) (lf 3359055) (lf 116559910010926))) (node (node (node (lf 9597722763) (lf 1044940128319766570) (lf 9597722763) (lf 9597722763)) (lf 16711622825) (lf 1657395039200706664) (lf 954863186224791568)) (node (node (lf 14161240211) (lf 1099005865245966440) (lf 14161240211) (lf 14161240211)) (lf 981897982089117834) (lf 16712114409) (lf 16913170456)) (node (node (lf 270353) (lf 7453313345080875483148) (lf 270353) (lf 270353)) (lf 120410684874907) (lf 3457297) (lf 6863008542915004121128)) (node (node (lf 1351139265865949196) (lf 111063023042616) (lf 1351139265865949196) (lf 1351139265865949196)) (lf 16175145191) (lf 3514795) (lf 138550679437366))))) (node (node (node (node (node (lf 286725) (lf 9150666024534118629430) (lf 286725) (lf 286725)) (node (lf 129753983303820) (lf 134152767569976) (lf 129753983303820) (lf 129753983303820)) (lf 16175145189) (lf 3342691)) (node (node (lf 13624270987) (lf 1564732) (lf 13624270987) (lf 13624270987)) (lf 855786745484361882) (lf 141303419347153) (lf 1080943082922835984)) (node (node (lf 151734014066692) (lf 6789032397843495747592) (lf 151734014066692) (lf 151734014066692)) (lf 7315480645) (lf 16980599027) (lf 774711505353801768)) (node (node (lf 352291) (lf 936856484028383244) (lf 352291) (lf 352291)) (lf 1126021967331803290) (lf 3277077) (lf 954865386858692648))) (node (node (node (lf 872488965) (lf 16913219796) (lf 872488965) (lf 872488965)) (node (lf 16308986035) (lf 115462009143366) (lf 16308986035) (lf 16308986035)) (lf 15906726059) (lf 3252619)) (node (node (lf 774698310208405636) (lf 1004410480989077554) (lf 774698310208405636) (lf 774698310208405636)) (lf 581699) (lf 16577880243) (lf 16912711704)) (node (node (lf 14429905047) (lf 9127297032) (lf 14429905047) (lf 14429905047)) (lf 8781650092566125297862) (lf 140754468897004) (lf 1116987276057837612)) (node (node (lf 127005875314855) (lf 13959856148) (lf 127005875314855) (lf 127005875314855)) (lf 1990891) (lf 3195187) (lf 9150368781461153497132))) (node (node (node (lf 1105927) (lf 12818939916) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 1062963873214988338) (lf 101717107957927) (lf 101717107957927)) (lf 139104396091565) (lf 138550008373292)) (node (node (lf 13892968591) (lf 107764957872188) (lf 13892968591) (lf 13892968591)) (lf 13893165191) (lf 139104933028053) (lf 138550008184856)) (node (node (lf 86322065875085) (lf 1062963870396416008) (lf 86322065875085) (lf 86322065875085)) (lf 8043744303020015894674) (lf 1958079) (lf 138550948626490)) (node (node (lf 11342766217) (lf 127554489745446) (lf 11342766217) (lf 11342766217)) (lf 16443547845) (lf 3178821) (lf 9150512896649229615148))) (node (node (node (lf 9740061023700435124228) (lf 114362028294164) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 66524816023607) (lf 9003074085033454960744) (lf 66524816023607) (lf 66524816023607)) (lf 16040943823) (lf 138548935262224)) (node (node (lf 936836693155217544) (lf 122609506795594) (lf 936836693155217544) (lf 936836693155217544)) (lf 14027366537) (lf 16577781975) (lf 116560715268120)) (node (node (lf 1269903) (lf 101164465455116) (lf 1269903) (lf 1269903)) (lf 16577650899) (lf 3252619) (lf 6715389554328785485864)) (node (node (lf 129205167055019) (lf 101167015591986) (lf 129205167055019) (lf 129205167055019)) (lf 9076870068535266164902) (lf 3277139) (lf 1080980470479323182)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135043458022441018) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 91277957943849737030778894) (lf 1703996) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 16712081641) (lf 3342697)) (node (node (lf 7453250302387237781643) (lf 13557555274) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 9224227823600260169882) (lf 1153054011731837136) (lf 138553096011792)) (node (node (lf 14295408787) (lf 8707493781512778776584) (lf 14295408787) (lf 14295408787)) (lf 7315480589) (lf 16846315739) (lf 92369446240296)) (node (node (lf 1876137) (lf 8707773006888699510796) (lf 1876137) (lf 1876137)) (lf 1827023) (lf 3162407) (lf 1080956277062369320))) (node (node (node (lf 4630618117) (lf 860268901815189512) (lf 4630618117) (lf 4630618117)) (node (lf 1515699) (lf 127556905664586) (lf 1515699) (lf 1515699)) (lf 16846250155) (lf 3539321)) (node (node (lf 1171471) (lf 1044940128856637490) (lf 1171471) (lf 1171471)) (lf 1630403) (lf 9224480056519836713138) (lf 92363272028184)) (node (node (lf 10330428900450345598996) (lf 127552476479496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16174948559) (lf 2105591) (lf 116559910764590)) (node (node (lf 127005875298439) (lf 7231925398996240449556) (lf 127005875298439) (lf 127005875298439)) (lf 7315726437) (lf 3424567) (lf 954863188103839788))) (node (node (node (lf 9597689991) (lf 122604942229516) (lf 9597689991) (lf 9597689991)) (node (lf 135802102669479) (lf 8560172056890246201400) (lf 135802102669479) (lf 135802102669479)) (lf 1080994218402152620) (lf 85771570839568)) (node (node (lf 1224996691971784712) (lf 891820491177246788) (lf 1224996691971784712) (lf 1224996691971784712)) (lf 8486466157489704943750) (lf 139104664461525) (lf 116559909863448)) (node (node (lf 87971467575444) (lf 6272559594774731063308) (lf 87971467575444) (lf 87971467575444)) (lf 14295916741) (lf 1056889) (lf 131951865233472)) (node (node (lf 15637881001) (lf 101166478721066) (lf 15637881001) (lf 15637881001)) (lf 7047274567) (lf 3342661) (lf 1135039059036340268))) (node (node (node (lf 11342520455) (lf 12819152934) (lf 11342520455) (lf 11342520455)) (lf 35737953443865) (lf 16040714415) (lf 1134999474738102288)) (node (node (lf 10134659219) (lf 127557309030504) (lf 10134659219) (lf 10134659219)) (lf 1712265) (lf 2039929) (lf 14227603480)) (node (node (lf 1564815) (lf 111060070252556) (lf 1564815) (lf 1564815)) (lf 16577650839) (lf 3350935) (lf 9150359772062875484200)) (node (node (lf 1053944578930204810) (lf 115460666966066) (lf 1053944578930204810) (lf 1053944578930204810)) (lf 66528037642341) (lf 3424599) (lf 837769590544482358)))) (node (node (node (node (lf 1597573) (lf 117661971955776) (lf 1597573) (lf 1597573)) (node (lf 1071961176664260750) (lf 16375513148) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 9150666052579048063144) (lf 3457393)) (node (node (lf 95117487743115) (lf 14094426194) (lf 95117487743115) (lf 95117487743115)) (lf 516151) (lf 7852679251) (lf 95667980976152)) (node (node (lf 954848892909928580) (lf 91268592222216) (lf 954848892909928580) (lf 954848892909928580)) (lf 892941) (lf 16846119099) (lf 119858042994728)) (node (node (lf 1368103) (lf 93468420816916) (lf 1368103) (lf 1368103)) (lf 942183) (lf 3162411) (lf 138552693555240))) (node (node (node (lf 1122437) (lf 860288693024784392) (lf 1122437) (lf 1122437)) (node (lf 16443138197) (lf 15839395948) (lf 16443138197) (lf 16443138197)) (lf 7584194667) (lf 3383707)) (node (node (lf 9731956875) (lf 1004410481391730744) (lf 9731956875) (lf 9731956875)) (lf 1459221259480481796) (lf 204517015437412) (lf 138549739716632)) (node (node (lf 12550643867) (lf 7748434226463977652232) (lf 12550643867) (lf 12550643867)) (lf 131955422773392) (lf 2056439) (lf 100066027634742)) (node (node (lf 1035927981128999046) (lf 8707773011286746021908) (lf 1035927981128999046) (lf 1035927981128999046)) (lf 7315693637) (lf 3178813) (lf 8855274919476792344620))) (node (node (node (lf 13355835527) (lf 1062972117002059788) (lf 13355835527) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 936859786321412164) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 1957999) (lf 79169132363792)) (node (node (lf 88520417976457) (lf 1062972120760156228) (lf 88520417976457) (lf 88520417976457)) (lf 1712327) (lf 9298276040563618513108) (lf 837769590141796376)) (node (node (lf 270351) (lf 7305577262904345001996) (lf 270351) (lf 270351)) (lf 14295802005) (lf 1056833) (lf 14631469212)) (node (node (lf 58827026571307) (lf 13960036394) (lf 58827026571307) (lf 58827026571307)) (lf 16577798375) (lf 3293511) (lf 9150404811357684154414))) (node (node (node (lf 11342585993) (lf 860288695306485802) (lf 11342585993) (lf 11342585993)) (lf 11511308765289750265880) (lf 1657386792662171752) (lf 954858788178214928)) (node (node (lf 12013723795) (lf 1062972121699680338) (lf 12013723795) (lf 12013723795)) (lf 1663051) (lf 16712130805) (lf 1117005965339246616)) (node (node (lf 4362346521) (lf 134149814779916) (lf 4362346521) (lf 4362346521)) (lf 2040021) (lf 3293449) (lf 954858789788827688)) (node (node (lf 59927477723179) (lf 12348522552) (lf 59927477723179) (lf 59927477723179)) (lf 13282196226605860044840) (lf 3440993) (lf 116560446881846)))) (node (node (node (node (lf 1204363) (lf 1117024657037197376) (lf 1204363) (lf 1204363)) (node (lf 11289920815357025861650) (lf 127556503011396) (lf 11289920815357025861650) (lf 11289920815357025861650)) (lf 7181262891) (lf 3178869)) (node (node (lf 95118293082253) (lf 15839256684) (lf 95118293082253) (lf 95118293082253)) (lf 1564847) (lf 16846332147) (lf 14228357144)) (node (node (lf 12282159251) (lf 8707628889501600137224) (lf 12282159251) (lf 12282159251)) (lf 1504262753983479822) (lf 1153060609606975724) (lf 94568469495852)) (node (node (lf 100617059377319) (lf 101165002326036) (lf 100617059377319) (lf 100617059377319)) (lf 1990885) (lf 3391789) (lf 1135043456814481448))) (node (node (node (lf 13221601413) (lf 122609506254856) (lf 13221601413) (lf 13221601413)) (node (lf 134152768077972) (lf 134155988795496) (lf 134152768077972) (lf 134152768077972)) (lf 132507057873069) (lf 14631329948)) (node (node (lf 11745222795) (lf 114362028589112) (lf 11745222795) (lf 11745222795)) (lf 12027736546106338197510) (lf 139104664576213) (lf 94562295316504)) (node (node (lf 12550627467) (lf 7453367386077380771848) (lf 12550627467) (lf 12550627467)) (lf 133605361361107) (lf 2023663) (lf 927843788289327162)) (node (node (lf 57728185999399) (lf 11140562982) (lf 57728185999399) (lf 57728185999399)) (lf 1908965) (lf 3473729) (lf 119858310676524))) (node (node (node (lf 1122313) (lf 14966489108) (lf 1122313) (lf 1122313)) (node (lf 9076653868811560468630) (lf 9003056050843736145988) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 16175194347) (lf 756690508969213968)) (node (node (lf 7674566190327676371080) (lf 1044943978019749958) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 1630345) (lf 16712130791) (lf 1080963973643681816)) (node (node (lf 1319055) (lf 8707529812508821061644) (lf 1319055) (lf 1319055)) (lf 1761367) (lf 141304157634800) (lf 16913219740)) (node (node (lf 96218878664843) (lf 7453367404769078444074) (lf 96218878664843) (lf 96218878664843)) (lf 16040911015) (lf 3457359) (lf 1116988373153087534))) (node (node (node (lf 10403029131) (lf 1062972119015325738) (lf 10403029131) (lf 10403029131)) (lf 136351858475176) (lf 132507192107241) (lf 9150404794865009737744)) (node (node (lf 14161436819) (lf 1099008066416705644) (lf 14161436819) (lf 14161436819)) (lf 1053955576127045770) (lf 16712114361) (lf 16913219608)) (node (node (lf 532513) (lf 936849886958518284) (lf 532513) (lf 532513)) (lf 138003407790235) (lf 3490065) (lf 819747495453573160)) (node (node (lf 11611234445) (lf 13960151096) (lf 11611234445) (lf 11611234445)) (lf 132506789404841) (lf 3539297) (lf 9150512902146787754038))))))
set_option maxRecDepth 524288 in
private def p18271 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xacc1a5438987160e221c2c38b07090e0e1c58382870f0e2c1c34abf855e2afa1d2c3c507490d1615983448b230a742c8435b80860d6a56cc2e301c12b5e54a810695ab039402a81b495a717dc2c6c62d0b192b4601882b68b17041c2c582b68b5f18b42d74acf88ca122a566c06512492b2e25a8ac9856e17343124ac78b121892562c3e307b61412561c3c305752b0621e844307552afe02d83e5059d2af606180bf00450ade15282b695330a7c05d84928ff70e6c0ca479187b62a1400881b68eff143414446d988c2117c1d546438bee18ae316862a8c7718ec32186af04ce1ab2321c27304da1dfa31dc27504d609c436c46398c7618e413986428c7709d4138863a8f030f6c20b474587962a62379c2a5006204142c582b68d6b1e0435a46e98ea21d1414887268c93156c223851e8c8b1bcc37482910d8918f6322864904de18f21d2c03d040a065200ec3a5003a06da145c29b051516762dc859c8f031e4413782650f011e463c882690ff51b8602282ba8d6b1b8435a82630de52aee07a834a95732ad455bc053036d0d161c5838d06892ad61f183df0a9108760c4821c9567143414541558ab605521a4c2b306912ac61e2819508820eaa557c3cf00960fd40348aad8c1a15de2f885768c2b0f6c0d945a18c2a1682555c0b104190a3614d828c95530a6c286828c954f10c404681ee954b060404f80e284330a7c10c496592ca25a40fb897495470ecc1fa4aa1842a263e2368469075526164c2898f060a262254fc3b3056d2a760e2825b0371263e1858985931e0c444c24a9b830e01ec0ee45cd8be217322c4c5f10b11162e2e785b90b152a66022819494a70f945294a9787760f6c056420b88b60a64058820a85ab027c04c82d500aa008a54ac0e70b05169605685590a91076e03d81da81cf18c42d240e181ce057c0704a9381fe0d32544c5730b912a161df81948b670a542d94a83855e015c06382ce94ff008c53b822b04b529b61df8a6383fe296e01e819494af020c17e4a29827204d417e4a19871a1154011813302e1277e31b85a0815b142428383aa815302a400980ac9323020c17f498d946e0c1c5164987931a296c4c38a56931b263418483071321263653183151319261e1878307130d270622d847a8d97143c19f83848c670eec2fdc425089d174e2e085d18bfa17ea2d9c17f0545009601d8025004516a614d851502ab117c2a4415382a6056c0aa459981d2041a2b9c6330ae516562ad851c8ad715ac31184b68b2313ac093825a8b1f120c23f85488b0f03ac083456f8c26161a280c15f02ba086429f825c8927119410c448d8a160e12051c08101450ca627c85010a9103be15880ee8427093402c81b681e31234298849281df10c404682fe80c70eac238849f0a91009607880ef02e1000605780c900c202c40008a890052018c012820505c628da012c02507960ab415d80ad022a0ca2031c063005600a44d180250426029c0408a0913a608f41198239144627ac4fc83b109322a3427884b30acf1694318861e8acb29fc2c740638056084c5418062842708145104063805600a401289a3032a02b40538233028e02044e98a1f111228244f581c9050e0a0c10986ca800302c403180610166032405780011511085e14f82168a4f0e3c237832c85ab051c0a4809902e203bc16a45258a4a14b429342d5814a008c0a3814914d90006014800105aa2a54194c2e3134d0b560158029134600ac0128a9903e607fc444888b13a6277c2cc85650b22174c54b8a93138216cc50c814702920264157805b02e203bc0114009871e0ca2000c0290ace00044d482e5134d00060008566800f15bc2ca400187960ab421a802b004a174415d82d50002001c51a89c5039204543494007855a0b942d4889b113a271c0a38149013204340b8805900450006004800700020f4c0cd82bf0b26175e2f885d685ab0b545144567953210d401581f303fe2a142b389d2953300ac01280a701061a8e1858a1a8c2b18dc30a45d187960ab415d835b0d45158e2b185d0952f001c00083d103352a36003800515191a8e08a86a294ff18c430446a3886a1a5421c86a30d4e156c293435b855a0d6a2cbc6310b2d277e0038003083a076a2d9c02b0052001c00189a3138229fc0f9820503fe28844e9841d03b6165c2cc85630aca16cc2e98a931432277c11e8a2293bf0f940c58a53047209044fc84f104ed16d62b785b48837107420d89de9513009c0148a8912a22a561e582ad004a0d5c15d45e78ad6179a549c00900022a461e782be951f0fd4305c5650c1516a617280a5147a020c2cdc30b145d159e0158029000e00140018a21134610740ed859b047a08cc2b38a2313d616a4546c2830932087a545c5650ba52a26015802712d52a1e51e82e5146d0b5617282d5144928a65148a1e950b282450782e514252a0e1df83cb078a29721adc3c706b60aea514ca2905a228d2540c29f042529fe01280ac94fb18c42c746278b52189c2cd4a7b87a20fd253cc5f90afb18642be445582420494011445188aa0e742284a778246047c0114a758162033a539c48f07761242529c05b036d0a8614a82a080d701ac038802294a305740b2815094972944529831514952946187830914a129c60af816702a129be02a8a6d80b205c2535c03f057529a60fd81f712c9) (ReplayFast.packedGroup 6 0x22bc0158832915f15e42e782b690fb0e84229486985360a7414f857783d62d9c0f4439591d623541dc83b711fa23ec11d839510fa08045ae439591d623541dc88fd16da237c472884100560e54461884105360a7411a823d115e232c4348283025a03a437286d7043e098c2d585770c6123ae1d9888891cb071c5aa48dd8742112a45fc3c109ae0e9c225486784c62002429c425132118c602580688baf175c31882fe863b0a6c14e829f036206cc00d831c907b012c09680688c630c6c15f45eb8c160fca2f2c431011a07c2095c3cb02550c761d1822c825721bc3708b6905d60b8c14e812b06ee166413f88be82572db446e883d009605bc2a3832b10a606ec174834f06ae0d545b788ef11d6219c4798a57079e03ac24b802907622394185833d0bd617942bc8a8b0c1601a403382c107e60fd409580b3063a15343184b6990de2da437046558caa099c32b4b6996da151c0b782e316de0cac5b4830d11c92dbe29e8169069e0e125b6c29d053e2dae1f2805b03712da614e829f05f60bf45b3c3a1003206e25b2c29b053a2d8e07f84ad0459189e212844a8007000c00281dd0c4e087a3fcc81f04da1fe25b0c29b053e2d625afc29d0f631f0c13287b096bb0a6c14f8afa958f041456384b496b70a0c10f4b59810207a25abc3cf0096091219dc49b01da0cea01cc3c706aa00e415d4b55853a0a7c02981b08c5b0ccc316434386860dc25a9c55d0822122a253c4ab094d2c8e0118abd16452c1e05a8b0696a314bc29f848a8b1b136408e8362863f05f4059831f072104be0bc812f0b1a17dc1c84b4f816e02e40114b1982fa2c621b0c11d09b20d8223ac5f70bf218ac30384f50a5611d22d8c391033a16c42ff4b4d94ee008c111825a804b02040124b4784da2d1a0cec26d0236136c0ce4a7f87e229fa5a5c12706e12d2626c84f2968f046c5a040f981fa03e40b84b4588721f42381c4390e052d0e19880ee9683153c098c17902612cfe008801901552bf6062846315f92cf609b828c967711bc063832a9673020459bc42703d92cd609b8ab2962b154c0be8b149667030c0d58218966305f457b80ce965f01240c24b2588de2c92596c16d04bd177e16b832c863f0c7c2ef85f896570d341ae4b29957a0862593c2b305620e0a592c0c70431003e02483d1001d2c8e0ef82168c7b031c31e4b2180be065c1f481d2806b054c538815101be00d40368b0e963f00fc5614b1d82ce039258dc447091d26364c68a1c8bdf17bc2fb4afd858e0caa53cca7915f92c6605980cc962f020401e80a6962b1164589c0b30c612c462f685f3072101ae099813500d5286604d8a18961f04cc09a8022960704dc554420b88b602c42f985f913be15f4303820b16060332586c52f0a6e148a585c413091525be4b5830512dd2c262718548960f117418f44a7894e1522582c427078a113a581c1f908f12c0617781d294370c4c1868a1a95ff02c422d863095fb02c40664afb884e07aa569c17f0aae0e42150c17b01260a82098c39115a604c257cca81043211a40f74af794f20e4257ac9df0af501c6038809d01c12bce53b825c95e3104c2484aef888a0eaa2bfc09d012e008a150c2a10afe0332576c0b901c92bae03b80e095d3104c0784ae780a606d2572c0bd06561244170c2e101c92b8e1ed81b495c304e41c34adf82ce037a294ca9108f111f60a18517070d11de23e852908ed2aae5558add8b8217441c8457f8afe170256dc0bb042d2aae2ab82a08d6b02ec35a4aa18c0e11ea54fc08301552a7628583868c3b170c30e4a9194ea0e4253fc45908f529d62e8861a8d6b119410b463d88de085a31cc45d041916762ce86048c6f28142b6c9f9062a259a028c2cf05e9013e027805102e1003e007856c8c6b0eec20b4631819a11e42c0c5810c3918b6231832a8c470ee456546198166033a30bc33501e1184e232821485ab00ec16a45fd953a06d22f8c29d14fd178614f8aa08a1300ac54f41558a1205522e2c6390c790a6614c8aaa8b3318ec35a41db883e076a280c1610a010b061538a90854700c42cc4295852a0a8a0eec18703b90a5e0bd8a74848b0a9c160419d852e09120c2c1850339066e0c2819a841b0a64106420f8532083a10fc189043d0cee155833a857f0a9c15f45c38b8a170a2d8c5c50b6116062e285808b7317f42f0457f8bfa15fa2bcc5b90af116b62dc85ac801f17c400745e98be217a2303c6190c2d177e30c85de8bdf18b42f745db8c6a176a2cfc6350b3d17b631b85ec8bbb18dc2ee46038c26188a300c6310c01158631885608bc718c42f143998c060e62300c6010731181630383988adb18141cc400f8ada003a2b4c569001d15862b0800e867b0aac19e4ac3855a2b0a3c8c1c90f211dfe14d877e891b0e2c2464a6b855a29aa370c2ad0dc12ace14d8ab295770acc55d45b38aae16ca54dc41f153528a61588a2894af0ac452b4a93895a2a4a4c8c2b113211b2e1c586ca89270a7c2494215853e0852196c38f06590e061c5838085770ab415d430385620c0a17ec2b105f90bee15882fa864f0e3c193432b871e0caa12cc29d04b1097614e825c84bf0a7412f428f85360a3a144c29b05110a1e14d8286869b0acc1a6434785660d1a1b8c38d06e1095e14e825684b70a7412d42cf855e0b3a17fc2b105fd0c0615883008697)) (q (ReplayFast.packedGroup 6 0x21de1d98ad0909b048c42644e388c621da1a1c4e306851426152850883b7061c0ed4859806e2162458c203167118b605e862c914f0cbc57e48a1802e1b6244cc03f153d225657c81e8806b060401a487f87aa0f5c2a4487b877e074a438c08100fa085a42cc1d11509213e29f8539095e1b620a6c16502ba0532426c1a504b9212e0c080b902e1212623383aa8c53128c26b4575810207ba1b0c54f02f22c441b0456f8406029a1a2c2e311290c2e2ba856f0209058e185888b047a0e340b1816b06aa0de4264814f0eb90c2e1a283b307d20c2c01880eb0b1517b62f68628868b0d1444c483d805220f2422c5730b0918061d3839f08a5176604081ec8a6715e42ec430b8a6618041c5838f109222841858a5711211506448830b114114ce300885f047a14ca29dc2e310a914ce29d85330a42213c182889d0a820e2c11c8505108a2164425884c908b0f14102845108a6109c43d8845163e0cd408a80a8909f229444e853b0a6615041c5823d047214844748505117a212e278882a868b0d441a2484582d614ec146889d0a66150411e823304721414290887f108a213c42c884b10e2213243fc5450a660814248845090f705ac29d828d113a14cc2a0887b119208f4119823911b6141429088a7116e21c614184f1101d180646588a5062e1802435c2170bf91806465889d10d618041d988b111ad180644e88cb10d6230c47b88c110fe21c41c5838f05f6106445888d7005e17540c3860091630d5c45d4871871a0e3c1e883cf10e1180615586010936125c458823711fd1b861e586e0919f03b410f43ed87da18020cdc3d1009207040cd487191c22afc43848cd884e07ba465c8cb061a0b8c47348cb8626222a463c0b3166115a6154860501da15a2021c0431585179e213844c8ad3179c2b448c58c8613d243ec39b10f9230e1c6838b071e0bf417d801f074e0d32460c38b071e0234218830291770e2c1c782fd05f6004c1ce82ba9173096c12e8225116b069c1d548b389920de2457c335092116fe2df8294915b29d423d45bf954216fa454c5cf0af222a4318434589420d121a3c0f5068d22ae1598a929153172430585cf0af2171c2b183cf057e012c1f9806708b205d458948a587160e3c446c42505f5220628b8143051921e650d896e90ef0cbc195487582b62b7a2f4c5e90b5521be285838090db109c2274865884a0bfa431c43106010afe1e7804b057d21861e783f490b7134428f483b89d62d2a41bc01f015520be00f80a68c0b03b424d833c801b003410f45ad843e16b4302462f81ce16da279c55109e618bc2e182948ff70e741d384d68de703a40188105152a0872003c0070b9d1ab609686ac8baf0e5c10e45618ac2160a281c2330bae2d9411785030ff622d443186f311811fee28182330bae2d94444885d112e03ac018831d0c4a1624082812d10660bbc44947db83fe2d823c2c4f10dd11bce01885878b0e125c364c5890c4a12da319c12d0de5175e28183b91111140e11a88a2872b006405343398a0609fa18ec497096d091613382730d91086e27884b480070a0c00141d9879e0fca095c86f053a0a7c0ec812a83e3121431941d9839218520ebc02b056e2a24033412b825621bc0ec81d7038a22120ebc1d903ae226c1ca88e516da0a7414f81b103660c74023801907420f340f8883b106e20d411c823b105e210c01887fa83e30a6c14f829d03660e840d8801903e20f34023831d03b2075c0f9839516da086c46788b5114a21e415382390476062443288d9118e03a424c82830c76087c46885d70b55086e14f829d03660e840d88019079a0e8c00d8047063a07640eb81f311360e545b6802b06721f6c3fd885b0936091445c821b1181091614f829d03660e840d88019079a0e8c00d804716da08ec47188f904371e1429e8169057e091418d835f05fe086a42dc189054a0a6c14f829d03660e840d8801903e20f340238b6d056e171c2b180e70c02216c11d886d110223340748b5a90b70a6c14f81f1117221dc15f841f06360bfc45d47fb83e61f6c14e84990ff609fc2778aca8ff712c411f47db83120a9414d829f03e208e411e88b910ee23144598499050618ec45d82ff06360b043c2c5630bab171c15b456b8ad6175231dc41f0b3a2a6a19cc02b16da0a9414d829f053a06cc1d081b1003207c41e683a30036011c18e83950a7a05a44548875030e0adc2e38563057e091418d835f05fe22ac20f807b0c02158419c88ad04370e1c1a641d991360e544728b6d0a6a0a742a1829f04c222243fd81b103660c74023801907420f340ec88a9106a00ac0e1821b155e04b42cc87db10c1086e14e863a83b30a6c14f81f1053a20cc01581c3115e22340e1802b03120a94130829b0a6a0a742a1829f025a09b4132859915461dcc3c285050c12086c11e856103b2216a457c2610a6a0a742a185990a0a13243c1488d80d215e4307863b154521a60e1802b0b9e17242bc860b00d209b455147fb8316075a3edc23d0a09075e44d839511121fec0e2888516da22bc3fd81c5118606ec43481d6873309b413987ac83af00ac152829b0a6a150c14f888d10e60f3c3188187025a217411e8505114613c41198aa316be220c443860b09320a0c1cc81d70fb51fee14e829f036200443fd48c391ca20ca3fdc29d053e1fec0d948af91ca) (q (ReplayFast.packedGroup 6 0x2e7c2348a8b09a213041d585c513fd2a2e29c853113a2147a25cca39146a13c425c49d1802e0e9400e8231130201cc17780e3151627fa4c0c2f3171d25fe189897e806f00dc2b6490d88520bea25cca39143a12e44d348b78776113a2cec08b06fa051224ac179172908c600b853f092a2b7c264823089730ee40188ac909711516117825e892b007403680170a72151429888b7173e09ec24a85208adb0f140ca45298626287224ac4d10982134c590401d803a2744238c33501c1107e1f88980879f02ec06e401d91f2007429c85310992148200ec9d10ada14a40c888e301c20cc41008b5f121a005c545844907aa07cc17182d70039076e0c08150803b10844e7892513f6280c4fc818703820a9c1e783b3137a0f7c0db801d08e200644c7820910ca12544fe841f0b3a076a486c5390a6214fc12d82350a4108c62698231121914a629885390a46005c4e8843508ae2b7c11e81530a512a2e29f85990b8a2a2c12e83df156108a61148afc974f08843bf4ba390760de2486c27f13060de2481c34f0575201e4928a03038226f230ec90d037e240a2b6cba31752005c3a28ba70c3a274429f80e111c6201c12d85990ad92eae3b486a904e61dba5d3c61d17462ea44e880170a7e0384471880704b62e9a5d4c5390a6208d428f4ba78b322812403c2ed171d18765d18806845318741144ba58e4a1f025d1c3c5152914a634985290e312e864fc8a05060e27f24e8c5310a7227442914b9f87be06d25cec02b0c450d4e1a98b80926f125c24c893694d316644ff49d1802e0e9241bc015106d270e26884c10db11b6e13386da8423084421544ad809601244e140ff895a03fa0fcc9d103f228524edc1f514d2276a1ccc3990d7d005e29880170a72148a456c55311592e6e0c6802291d309b43fa473b873223a436246998d321cea5cac553172914a62a981790a511d0e0bb827315f91c9639282910e851a661398698972b10e42944b5f8a7214c411d8520802f108400b8465172d2bf62aa829492ef25cc278897688f328b41828a1c8453155423c4017972a110c240847f08c611842a38545002e060457e8077163a190c070884b16be026c58f82f504520b3a00bcb950886111c24085390a6201dc07080170db213042904785941e28e451a878513fd2e6656e85b2972f063c0c5844e972b062c210818f089d2e4e2a98528972305fc555c55715552e3e298853f171b132428248b984f222e245ac279024e23ec54588b495731dfc55c8ab281bf05740b680de8e771cec13286a481eb03d42574a5984ca1fc24c2c985061a0c5c1898a5882530da40944b8b809a06125c4c11502a52e1e210844a943705f450d4b5788920eaa42dc5390c92111c42d86d8918b153c46240ff81fe0d2a33fc22116ae0a2a32ac67f0caa09cc136867a8cff1a2432d82650cfd233e24c88ce970b042c0a5420f816a083a34cc69d04ce1a625c1c6e504ce1b5a527c3c10895260652a8981062a293a5c0c0f5022d2dfe1e182f495fb14e42988afc96fb23440474b7b87ba0b3a5bcc3091369201e29c85310476147a05cc0b900b91b7e36f82670de11fe640387f896ef05fc0bc869c96eb21345a64b738302027c06e48e382ba238a5b8c0b9024601725b7c0190022069453b805c8bfb17f40e94649898219225b6c3ab045615fa321c15d0c852da610280e096cf10a417f4b5f8a8e151459cc07f00fa05c2215c42b03d90b2e0448170855f051c0554229855e104c23085470a7e0d94165836d0db2008c11485fd1672213a5aec33515d12c760ad8b1c96b708845598b5782ca096a5aac03b01562d2e00f811681c7057407148df817a01dc46f4af98032030c57c4b4788ca2a5259cc23b03a5028e01e80a291b7089c46d44db84da136a462ca1b09b22312590c379164220ec157898e96430acc4c74b1382fa0e423d1c0b10f452c4617980e095fb134c290462f8c5e0a4a56fc5390a62148256aca5b032a00dc0704acb84b6096409181b4958716441bc4ab9827e07b2321c16d01c9038e0b680e289b705e450d86430a9e136a557c2d706e12a8e210844c954304dc110828a953701dc0e943d587aa105a54ac421089d212623588488043089c1454017802e008405547b384ca1eca3d8c279033e1ec2549c5390a62147a3d8c22504b116c6298853f04fa12f4282439987321ec2280c19f0a01136e2d88b471642136a545c22504b513d626c84f4950705941b84a75802200640c080aa94972b9c56a4a1b8a9e0e424c1c12704bd0fce1f98af88a67012c5ab853300cd201e1398265100d25f62a785b182f216c24bdc553072125be02588e103b123fe2ab813091fb292c4c1897b060e25f235cc7a104e61ae247dc12704b923e629c85310a45216e29c853110b523de55f8a83150123ce17780e291df09d437848e58106029a2b2c05b03690fce05f88e483370f440cd856507e523ae2b8806690ef153c0bc8390800f001c43b48e984ce1aea472c0811501238e0b680dc91c32ab403348df8662039226dc4db09e9236e09b828a91b302ec54048d58176060407245618ac2041a468c15b02ce0372465c28d167a04fc05548c98302052a461c11d0261230624c80e9043d22f6117828a9177060406e4569831215a231dc3b30c6517c6154863a87530ea42f8421b8762086a45bcb551571) (ReplayFast.packedGroup 6 0x131615684c496af0ab45ab4bb3855a3032594c2ad16512ea61568bf08a2f0ab428b4033855a00ca289c2ad0a250876156821c827b0ab409e4b9b855a2eca1ffc2ad07fd28661568a18961f0ab45874ac9855a2b22205c2ad08152e161568b8489bb0ab426e4b75855a2ea2579c2ad15e5274615689d090c70ab443149c3855a270a45cc2ad117122d615688b496df0ab45cd485b855a216a035c2ad00d52db61568b6e969f0ab45ba4b4d855a2db2424c2ad1091213e156884e806b0ab401a4b23855a2c8a560c2ad169d2ac61568b4c804b0ab4012498f855a263a2bfc2ad0afd2a5e1568ac08db30ab436c45e1855a178253bc2ad15610b5615682d493830ab454b45a5855a1692056c2ad0159018e1568062921b0ab453b4455855a1152011c2ad00450eae15683aa817f03bc5f5890d017d16862d089c08b5b03a424c85ac978b14e4248416b82d205aa21dc1bd0875119e0bf8bc4823f047c5e642f988ce0be255ec2ad157917c60c385f0875313941d448f78c7a23da612c0bd00112bfe2a98afe97fb27b414189d691b32ff446c4ab7855a21d404d8b0e82830ab40a045ed87b6072c55b45d985160a1c21785d88b1b05fc22c85be89eb13d42f6858c984713dc27d8548984312042438bac9823137c1f3493b82be059c0a74937926e24ec24d89488b7f15542df4b9987720ada57fc17d15fd2e361778af491f7155c47d417b82f6155c5cc4b278ab22e3257ac41503a50a5e14b8af5053129e62e88b128c9714dc290464188b22e52158c017091d0ab632082b1055918fe0bb8afc8ad705f450d809314f10ab6156864a8583005c5fc42ad855a1904158863e85670ec42b582c0855b190415682b309a63042105c17d04151936110823e8c831904593864c82d705ac2a44c1f89c2096260ec01715b52f760e481b69717088412c82570a6e2f721e9c3d31715306e11e8152983305f40664aa596e60bbc5524c178a7e085260ac37309d90ac615882b310dd304e22c8b92982304541ae4c0f82ca05740a74b2782722c9a293c0c70a4d30361cd83a307f60872605c1330216053a1bdc27504e21bd21a5c54906f612941a54c09866603c2603c4210846152246ec39b11b92afe2328abe980b263c1d58427042d300e210842715b530065928b6701de08525ffc4a106950be606082f8898b12ec26283aa97fb2c940774bfb8aba2eca042c42701092fc61d38bf0957f156c24841eb90e202aa0eec52f0a7e1242006c283001a0772042c8cd03d6021410c42f985f20022529c34314a618f42c88abe96f7118c5bd4bf9817608625fbc0bd08c60ccc0044203884e080c2ba4bf58ab62b3a005c4990015276e4ed8964930713ac4c14bf385860cc45de428f8a2a0a3a5f8c1e10bc12fbe11d82350b212fb61e4819497d720bc31e82fc97d306dc30a8055042d2c262b182be84530994114438d871a2c225f3c4a704592f961cf844a97c70f042274ac7892e03ac5634be1878e0aea5efc9cf13ce0a0c4fb41578302053a068c7f90e01032e065815701a12f760b2828a97b71394112825e804314440104bd980922f5e1d981d6859707a404282ca8b6709c42d9420b8aa6082c589486981fe20ea076c0ed10d12f564b88a1d061228b239dc42506010e6639d839894cf0edc1d983b914cd2f4e1dd8bcf089523be13888ee97a31c04137881e8e0b09bc382482d968a20b25e7c3a1073a105a5e6c22304ad182629c828a843b1b64245400b87a2090c0df83f50c1229f40738185001608725e5c04115092f26075849706792f1e1e18626978b2c4c2e98afc9787060404f815097671b64248414195922a9209ec141027900ce0198bb2978308d414545178a2611ac1c341438286145c1454bb9877a135a235c2b107822ee209ec13d00450b16162846b0655144e287851307552efe2318008977b02f41954b4b80262d2a5ddc423084a0e025dcc42507552ede212844f08a600f454f808313222b940534bb58742113a08bc01b022d2ece0418022976301f40418008966f081408a80aa95df0d5c0214869893608722f7c201166d10ee1e880490b8e21a453e8b2e86c725ec2f7836288130ed421d40b5816a1022431c43f15dd20be0468862802b00544174a6f94de06e25d7c46509262ebc10a40c3818606da254c0ef017e0bfa252c4a9094a152205fc0bf042d2ebe05f81ee975b127c24e85489753042c0888abc8c7302d431c4b8f888e03c226ec4df09ba0eaa47fc26f11fd2d5e2208b56970b157456084dd0976141247fc06511fd102e200840a9627154c589440b881602b228ec5590a392d7e1618b3a964309cc2d94ae588c60ccc2ad818115c90a8e1dc82a309321b221f0c3e10a91102622e8b0708120832564c15f02ce027c4648b8502222d3a545c42d05f528be29c852d09150ffe29c852d07fe122a4e8c3fd080e02b24c0c9f90622281247dc17f173116e629c852d091d10262dc85a287ff0ffc20480ac82c7058c44e41098822040e2ae8490800b0424002810291b7287c4b98309145d192628386488f6313943d848ad8a22236a2e2c50b15c1159627588fa86870f942b2412182420d0a2d6c1890b5908c6456897a803b09bc13886fa802f00744e882311302005c29f85c5151616645d4825895170074177823113fd171600e82ef04622604036801707be)))) (q (q (ReplayFast.packedGroup 6 0xe243944c7798ee03846228643111608e40708b1d007a055c0554c77866a31dc03b8ca1992e0e243b845238ab6148a17ec08b05f9327e04a809b004532761d280e09937049450c4c9783760cd464b8c99880e2b5264bc3350376185c1e28ad48d7709bc13186ba992b09bc47d4c4389c2310a3b3c10b0222008a362c7670f8609bc362476784e209d435f46a98ed21aa4132876699272e1426f8b269923117c230885b07ed320e0cb81b310af04ac42b438983e60e2464183c5066a2b52647c165011e243255bcab7029d135e1e084d68ffb1e4c13487fc991b15740ee82ad07821412273c4e707cd0b2627382c8991727e418289fc99070cd464180f09913131428f4c878e361c2c133870e8a8b151412e4c8587360e8c26b4303811604f41814ac780522b1a641c1f3071231ac57647478e8e1d4a640c29d0756314c2538aca84f709ec63fc55d17662d44245850508be216a4edcb910f25260e275812704ba08bc4c14965939e28140fb89f691bf259c50281fb13ed07e64ed81f912c91d1e1488746871331bc5ae83c5066a01dc58e803d03e6104c46f8bc518ee214c23c82bb071231f608a815687130d3c1c4875e98f721cc0fb889e97ef25cc0fd8a3c91bf237c5fb8181153d31e621e8443015a316a158c55b056131de2ad8017092131d62ad8443173531ce1d983af144131c656088ba98df01dc23849ef81d203ac4f7433b947227b419d8a3298db314c12d4b798776114a596cb2d09252c4643f8b7895db0cd4588406d80da2bb2635c3bf14b516a644e844e80ff00ec03f4511853615242d485108677233c2f4833a98d31f4c366826d0fbd2b16562850509c206e207cc0f90699286604a8a1898cf2d8c1ae4c65911602aa1a4c4a50691318e0b0816f01b922be2ad8017115d2f162968bc490cf219c0e94c6198ba222c0a24c5f869e1b8262ec0db01aa05c262dcc530a91315e14f8215042e015462b4bdd81362f72479c8bb030223ca62cc4e104f62c9a3c1c2650f05315e42b81b69847152442b8c53036d144628883aa8cf7308c41142c985920f9a32bc67b0d1225f432b4c5582f2195a5bcc4a506b926de07c834892bf2de44db495992aa257c183895898a713a427283aa8a27144c628c13d070d10b62168548989f0e742ba4c4d810a0852625c42707553126234898f115a07ba623c017154531160b0816f01c9310e26685048faf1f5c13286d2988314d42a3848a8d931b240834c3f88a6141c1d54c3d8aba216c61dc4dd0a09002e27883b100150db61b682f4872b0e540564c3985ae02e261bc8d1119130d617680e0851b0a3428a83d2986703bc4c34c31980e14dc59341e9810217640f44c2f811621924e8c55b13a2147a5a9c3f716a5308e3fe826d0de922a6454850898430ddc3704253832e04ac2538253113a0eaa603c4c90a392f9e0f383d3831e0f4a5eec1b7161e24340b84bad8a6e14b42824b2b86e62caa5a7c63d066d2ce621788a491a70f0422987f58886156c46985190fe92c86196833695c700fc0534ad18372219c09b8b3e959f00a42c347f590ae0eaa22ec8130fea09b4376431f88ba0c7a55ac6df04b929ee09e838494df1374513c0170b491ffe04780228ff3144c1c046df8a5e14fc24740d18ff21b7c06842ab902609943ff42a7854e0aac513413f827e24fe09d80229097212c59f4909831e062c22948778aba104456745d390ee174c59040ff910203fa02cc05900aa05c247ac1c3107923c61d88a7a91db0ee456848e78a1a148246bc0c709c50f7613c8b4e82c7058c1ee48d382c63082452c163184522760b18c068697058c1a5432982c60ca2165c163059522460b18be69117058c59c44a582c6129243fc1631759219e0b18a6e9097058c425485f82c621fa253c163094d00960b1802481f3058c07c404f82c6013a0aac16302a9215e0b18ab485ab058c16a45a582c616922c7c1630b1d16a60b185a880c7058c031454982c615220b8c16302e1188649f831312110fe604183f910c912d61d88621096921561ab86e08397014c0e58ae28cb7196c13886568c670ee43194621951e1882428c2710ec50f4e01083aa800f001c1e9443b8876142241fc26d04d618c229dc3db17b90e5616b83e6871709c4433412f823a04ba1a2c3a7073e113a0b1c38b02c60d1417688e6868b0c141a2816305da234a0b1c38b11220c14445816305c60bac41f416382c60e5429d8aef10bd14ee44e839507162244186853b05c600a447a88ed0a830ec42c3453b869e0b8c58f8854872b15041c5c8a507150e3e008839487170e2c1c78a5710a2215c18b853a90af214417188f090a3215c46b831710a1215e188831310ad0b8605e833105c20caa58dc55b163530b60cf87b1031a063c08f898f165129d65258a750369216e26584bd075516c62ad885a8213042420885b10db1216e223885b091d30ae24c83b5083a12dc30f859701ce0032614c1cf0e892b1e0968ac6984f0c5c5104c0d88c60cbc5784c058aa611ea5fdc08d086207b25f8c13702ad2fae1488b9095cb0cc46124899818a008a2b7c09b119114c6040856e87f3020c01f80a711320f0c212845315ca113a19ec0eb06790abe1ed83d900ba008a107c45d041d01fe03f82ae87ef14fc298850487c30fe41c983f687bb0f741f042ad855a2fea5e6c2ad1809) (ReplayFast.packedGroup 6 0x23ec338467582da323a329c6710cea09cc329466991f61e4a18fc76f0eca19a418f876a980708f42924c01967a2204545461d81c6024c30e415184ba059412e815d02a12c6611f80f716dd0db61b683788f47306458c87a28d031a2c14886808dd705f4327431f8a9e0c7a32dc6eb0de9133e25f84cf07550ab6156801d0dde09d440d40e38cb609bc0714be996a61bb25f2c4650d690b5608582d483c7020c0f184328f07016c57946e3808215b20a2c01b0289185e3c186e30c2d28c61828a3097a301d44b244eb913a13ac1674b2185b22c824b1c1c317ed19b6629825c8cd7024c32f451198a61442328c6510cda09cc335461d8c3a070c0de8962976b0f6c5f446eb85221baa0a2c019028a01625d9cc5304b11856565861497570f2452d4a5587660edc52a484581ee08b2002c84500092ea6020819496bf0cc45af4b8f857a0d8a5aec84915c9293622d8b9292ff10e43ce493f92fe2932144c849064d0796144828b03ca24fa07cc0f906b92d3638e876107e21d8a17ec13d05f91cb622d84590e592cde28d851911ed2c8e2af889c962f222442e88a30546220a583ca0f147227b44eb8c2b146d2bb659e822c916b0bac45a4a9b90d20de22c5c0310b1503de07b8a9a95cf014c22847258e4a1d3a2d4c5a908a1257e16480ac916b0bbc45a83a5048d150e2a185350a0925664ac895f061e0c544d9444d8782227428c844c85f710a417d497592ea309c4b5497586220c4c4ba442d8ab21412214c429085908ae115825e956b0dcc38a48b7979e22da54cc29d09c2227245ac2eb116929fe2ac8c3a93fb156429042db85b62c8247bc29d18b51ffe58787fe916b0bbc294c52912e11b8e13782630dc5215e600879a8287050c41742298e721d2c34f875904521cba362cc33040d188617780d28c2f18843c141e183c2185a35dc63d154e149a354c6bb0d511ace42b86b30d8a1e3a42bc8ef17a11c1638288228d771aec3d682690d7d21464d48a3f13e20a8c50f479b905e050c2f244fb89ee13ec44e8a4e8433263c10c472b98062b6c00b844a8d8b09cc3cd46b596662c8a2d4c3c10a3616a2344ca1d13da28e415189a68c5b0e6c5da4617835a0eaa2fecc5315e517ce48682568bdb0e9c5f245e986860f9447b45dd95e61394274886316a116b61d885ac8b6327f44b3830913f1129e110828888eb09e4616422982ee08a2238c053188d0f661ce8ba8871b13ac45a40a383fe028a03ac1ff162d01be03a806f00450e2e0cb8856866b153423a422988b608a2199c54d14fd0b8601e8b36833707040cd426b888a218c36c83e684930a0c2d641b38d4e1d4c137871c81c709d434440d78d8a2eaa04ec38b0fee09ac40d405395ce035c1d2838d0366035c04e809700a60cd436f80e30b62098404f84c4848f28dc107c3111439072e30285e901d905062a7882281c7243412d40d795da014c1c681b3066a038c0ee8b8f04b6050413084c480a70cd402980d71949034e4b88a1d062a28da029c1b301a62b9c316838d08c6035c60483330dbe072c10783431532016c1ec847100a5083e12e815d05c1072e12382490a89034e19a81b300a60e34111857f013a2b0404b890d01ae08bc06981cb055e089404f8ae70b721b7c2d8825d032e06ac20386d90756123c2a5871d13fe2ddc5ae83910be6277c2ee820f0da61caa107c20f160e075417b843281a706cc04b809d121a0a7406c80d3156911c62038b4c8397035c30b4053866a014a039c0190369014e11780d7071a06cc07180e10dbe03c412e81cb00a61ad40ef807315610ab63ca878d04e61ac206bc5ed0559034e06b80d300a617f40b842ad836611141c6843f18a611c42538851115e128c19a82ac894f06cc222843f18a60a7423f8483090a129c071886307b60972428c335036611c42238ae702821c744ff88510ea51b4e138826f0da52d7640a8b5384e209bc37b4471871a06cc14e8b5308fe120c253847096a70e3412382490366111421f8c5317b6218c36c83e7066a0b7c0704ae798de17b45ae45fd81f615fa1c6c38d16ba06cc1028c6f071b0e342fe8598871b0cd41c689fe932326444c64a9b81f605c254cc1b303c21ad22fec40f0bf9227e44f8315108d29d613782630db922be2ae85048ffb2b245b945fd8bfa0e3419a8a688f071ff437a472984de1a9a310c7830d6d17f62ae838d066a31da238c3fd10c50c361868620871b0e342388b5c8bdb08140d94471836608142388077071b06cc1c683350b610e361c6827e898b23ec3a9438d871a0ddc40e438d84c223ea0d9c1b308260cd464c81b28713110c2ad8a97015a0e320d9c8af03650ac62088c930ab631045a88bb316a6055426241b383662a6464b83890562067c3b842b183660ac454c85ed0366325c1c483350826235438342b18366185c6018453078a185a0d9c1b3192e0e24209877083670cd40d981dd1536065c09582b114ea01dc0d381a50c8603842fe8223193e1ca253ac0f115362b9c070887d14e92b9e0788a9b10fa2b9a0d9ca9b01e2065c09581b300ee190c0708b1d10fa212c0dc41b390fa06ca54dc2b115363282652c40f01e1328e2ae8c7799221242158cc771946104c19c829d002e156c19a83fd18f20ac2651c389192e328c13c8770994731dc20983388ed323ec3b44c77915e0cd463b81810e53)) (q (ReplayFast.packedGroup 6 0x14619b8050864f05e4375431d8f5e25f43e54303833e1592061c07b01850b6e27888f085730e8c2728aca8187062c15c8233040a030c08a80431586166419242cd966606ac29f8af28573030c1028152849b2ff4507424b9612171a079c33716420b6c1968b6b03a5030e1e2818b00f610d40c880f3047e09345e980c316ee09645a68a02818717b40618223049509360798205031601ec21a824d16ee09644cf8a0712ce00b415c8a030762161c5008c5f06490ae617682e90a51093603d80f3047e0644100818b0c7a0cdc5348223044a0932079c205078a03cc3138aef10f103ce1198191040208141e2818b00f610d4577818316ee22d41a980f3049e09645038a0313ce2f7c50083b1119e159c18e42598d6629344bd85f90c0e11dc12c83f10da61f7a12cc6ab0ef209cc3b940f381e61b143c08a5305e9093e3bf84170f020f5c12c859917be2494386866300ca1a6a126c4490497263c35a41a9859a06a402e413598a622e2004c16f0a8e0022047c135011d01ee03d8c2101f106be1bb8b1e821b07044ca40c3889623742f683d901862f32080c01f02020d04180407b81f20ba403d40fd81822124004407b81f20f0c07e844b084e2f1c0c5827f053a22d44098801028a0b4c1a78857134e24b44eb8a2d1466093c1258029095a01ec2b489ec81fb204c07c83c3045e03f4169834f07cd03f64098145100203e40c5827f040a054c0c18201174e08bc07e82b907861104629829d086a09841a1824d021a2d5c1a783df035e0cfc19387b30606040219fcb770cd1051617180f8821b0e8c28384af067e051207ec0f90786110462982b9040208bc08681ad069e03f242bcb230895204e37080f887071fe41c181af02790f9e56f83e690032bbc07c43e78c960f9c07e430382ce0cac18147b381820caa07cc0f90eeb073445a407780ee22d225fc51b097d05160a281b48ed72dd408940f981f208141768528800b0014034467d92fa19f23a7c62704551cb64b48a090612283207ac8d101ea232207cc20101f118d63c9879f0ba61ada062c8dd066e08ac06281b48bc313fc45f45df8132028401143358a32146c260863485ab065c09582d48443177c1a140f9840a03e411c83c5086a09843958c3716ee0384198866881f308ec07c822f04721a2207cc0f904720cdc31e843504c2054c332872f02fa23ec526881881fb2d5c05684ae81f308ec11c815303160ddc1e280f90c4e2d3446d40f98a520f140c5837704fe1104629822f0efe060c5bb8239086a098419b82d701fa03e419183e70c32152c47d83910e1e1d3c19a875081fb0a74126835d10f203f411045df84f22daa115c5df066d044e0b3815f0295043660b822a81eb04340898c7081e708542f08a810a7e14e455e80f301e91b9655e8216810f021c432422b8bc22a040b6822b15791b161e78b4e8cd323ec3a7825f8e5a2e4a07cc0f904bd0306060889880ab0154195464b8a5e192a328c45b08b21dd231ac38b16ad187642f86348c3311242f2c0ad0a41177654183828b7314e44af459f87e211da2cec13907050cd61f88334822f004408b40fd81fa167225fc4bf0a32058c5ab40ff81fe2d8a28ac17d09c6145430c80650d3a09c435245158af615f44ef85f90c722b4c50d87de894f145425344e396a6204c13a8be8895723945d044a38032233221dc88101de11f21a5c4f107622b1a192c9f90626259a071c0e30ca10c7e17680d284f72004132881a84c709b413987f682a30d9c1a5402782a2009c2ae8263183e138428284a304f60c7c64682d704d50c7e013815104c6307c2ae84e10a0a128c1e4821c84f7307c2ae84e10a0a128c13d8a9907821b641d58b3710f9098e0a8802703a6098c6488c7f0aba124416b8c11170a185a131c55d1922124463f81d305ae0f141d285b11822109461e4221864a05c20fec5f50b3e07f20f1c6c70f661f120cdc8fb0f8905560aa826f04d21fba0aac6e504c61b5a0a8c40f004d03e60b68191191d009e01381550336074c2cc80f9087e11142238c53074a05440d940f9804e066c0e981550b3203e45a8825d02da124c12c8221040e17944c240f9804e05540cd81d30b3215941bc8b5104ba05b412c822502ba05945178565053a064411982350bba03e404183868337055401384130b32066c1fe840708fe120c21f88631902314c47b84ab1659066e0aa80270b320ff420382ed05ba16e436f825d04b205b411284e30db20eac362859904ba048c0f1803d156105560aa81d3004e014c06b819b0c3a19440498973120a258421d896a833705540e983a502aa074c0138b510b32035c12e816d0926066c4c28bfb03f1066e0aa8b51004e074c2cc825d0aca0de402980a9022a303a0aac41302aa120c1dd847f090a009c1fe819b0b320c7c3098c810a2310945ea431f884e1444042419b874a05560138413080e0bb436f8a5b01ae065400981f90b32097412c816d04422252013c15510ae009c223880703a619a2013c8570ed627fc19782d7100e074c029847313f224944de8a0312ce27ec1d9802712de066c104830901260c7a3b5c85703a61daa42bc155090a27fa3b7c967139e07d44fb476b874a05523b2c08d10ad055631b876503a603c41978b511882201c5d0808305fe0554334476585da27fa34cc6990e6e1a7413687508ce3) (q (ReplayFast.packedGroup 6 0xa443c4416f9232249c49985071245045e041898c818b045c062827d0476001208cc17d18a9045e062827d018a045c209823b038a156c22185210a6e14e41ca8bc4822f045c24380c502de242208bc0430c0203142098117078a2e6a08bc239023212041bc804310fa03141e28909084a045c1b387f9104d048e18e86c28233010c062837304721204300887d04f213b408bc9090846109444e816b070e05840a7875e821f2f1429040c5818a0ddc1308239074a054c08740c58476001408c80c5008610841e089c308a5031608c80c5022e156c260849107fa2a5a08cc8b5022e04641fe847f07ce09fa08cc1170886156c06282f5157e089c248822104fe2f6c11281230231045e45a8117018a010c5bc816f884a11e20a6c0c106b9045e062814d05ea010c08b827e829b031402180a9078a144422941178c0221f414e856d078a0e941178239002222842298c4b029a044c2128bbf022e0b3c297886b13050466427836516f5045e14e887d0ada0f1400884eb08a503161d280c500860d14316800508d621e2062c0c5065e120413f8443087a156c47b850b036503160218451008615b4009832f10ca21e205fc01100360b1a03dc6db0dd901461c581b88087062c0288043047a0814223823b02a622d410084410782132419a823517661dfc1278599100e2f7c3864051808608f403d8051008608140c588bf06ea045a03dc205008601ec1aa80510782189c5ea407b840a062c02184cd05de0d44261807b00a20f045c480bf086a23745c3862718961fe410a871d16ee096408c40bf808601441e08b870c4e1d3c19b80c7018901ee021805101f20d542f040518316010c11e866900860d540c580430986218c1fe8051116a009c1f282f5065e010c2618863074a2e240cb837704d61c740d684c480a308ec021c04300a2111c002405180f6014421f89091169014603d805107fa218c23f82e905ba120c0c8843f12120e94100844500860c3414e8c5311ee0894252850f10760de41a78acb02de235c05f434f853a08e4588430d85d22ed413f80268367223443c41198d1e1a844ff806505c60c34483405180a201ec21f8909074a010c0d9811904d70dcc2cc871d0cce23ec32c41b380f610fc48483a5171201ec028843f12120e9402181198dc2166413f832480a301ec0c8843f00a21d741b981b3178a04641a7875f070a29ec1c0808b114e0bfa08cc43f12121c742228c5304020bd42f4854502321a9c3a988ff0ccd06ce021807b087e242402884450eba1c740d98c53053a121c240832f05c60b5c588886304d606b40cb84c58a2a131232cc7630d4e153c03288c30e99145628a80e2836724241d28aef047206cc192461984662b0a028c07b087e24241d280510466054a028c445087e24241d280510472054a26ec68d0cfa196203dc00500870ddc26e8043088e01ea26ec61909ba19a61d281530eb9186611c804289bb09f4021c0430c7a10042ac86188087010c1ba818b074a045e0a987970cca1d543a5869f023a23fa021c11703160e940218528822f0bb45d684dd03160e941e2804105c619a45a58117170229ec39d88788cd30bb41fb8a710e9d1376222843f081e137445746638d4e0194333463d975a27f22d6c15314e2042c3ff44fb89f622fa1f3c29d07cd15a621e87f48683212c1c742ab86820aaa16dc1bf05b5145e0778c008a0f07dc61544b983022f72225c0db18c110ae14d8ad087cf156c63c43df83022ada1eccc8d01e10f0e624842a851b2f9c14643838782145a1afc5591911089e63a80f083cb089c0f2435385b201721a0c27311d10cee3eb87de858f0b1c3d9424d849a283a193c327072109364b881f513ad05be629816e84570a443a0418395be2a8a087c8fb0e95030e47d87a08183053c0998139069901465288c6c800b001406186e3018200140618b97084a2bbc087805082df19d412d410f972e10941e2886d046611441a281150b8a0de455d835f049a0cea060c0050182030c37140c185da0014061862d068a0cdc1e28b97031a08e454a886d084a18f40b7833705de0b5c060835303a6006c0878ba3037105be0c6810b018103f62138ab915f503ee47d86be801323ec3d6400581860024002862d068a11441e28a770e8a0e942278a95002210945ea82d7066e08ac293816d036a09fc325854481e700540548b030459002600280c3078a07140e7822f172e21b420c80090dc20b4c171834f054e271451a824d13da269c51c83d10b590026002822f00121a22028c0a917a900260618345078a2e5c2128a95031a0cdc060801510f100160618435078a113c54a886d084a001445b83a50e8a002419b8050801318f45ea822b02262ddc12c85b0800b06ec061800510b20bb416e82e913fe24b451289a714722874014883d15122e62002c00905d60b4c17181bb125a28944d389ff009600a40968004801300241778051897227fa004c0c3047e0d04054818d078a113c2128a950c5a0d140c1805100120cdc5ea4009818203ec00480f7018e219a004c29f02de03cc0044051831a0f142278425152a18b41a2822301820cdc17a805106e6260c1b283830ead014602881a503a5030607e80c104550d060618451078a21b4581823f068a0d04116801502a50d061e2844f084a11442e2834504462cac54d82d708f1) (ReplayFast.packedGroup 6 0x8e411e803b04060b5401280230dca020c29f853908da11a41fb838706260da41a343138dc212bc1d5818f055a2e8216ac05915f2182459442b9831607fc11c8233062608f410282d50a4a0ae216ac03b01320b542f94313840a08f40ff82390466149430b89f7140e273c502850713cd0ae645a871d0cc60c3213fc8550a0608f429e85350472148444287db02560a6c14e888310e6221c12182830fe509b602985470a6a09b4245849104fe0e140958197160109fe2a3853504da0e94245426d882604ac0cb829d05e60ba419c802684a304ac14e888304861c2a127c6e9110d0856415826d1009076e46881da83fb02ec21f4199876e075a0c1c22f00122e241bb864b00a60d1421a818303fa16645ad85ef033107f632580530c5a036c1e28233031a07f40568215049e314423e884d16c5060e004807701c22e245bb843500a60cc417182510876060c4bc8313149109461718331111a16c20cccb7700a61acc609818309c60662127c37311550856171835c83fb014c2fd41999722014c15c86ae81b701dc0708009833201dc02980db03fa0f1411c83a5049e14d400441fd83fa051406d41fd81b601dc62282290749036e06d820503320ddc03b8b1d040622c455483c515aa074c0c68643188a192c029862d068206e455880950f09036e1028199012210d403b80530662035406d862d068a214c1e283a5031a21b412780ad03a6232c2a5853504a208fc03f8115153a08545bb80530722060c0fe421596ee014c0c1821484a303dc42283d504a2222a0ccc19902670814099419985da10d4324852f0a6a014c1a283bb10da179c113807704520ba458e86431552072412e827f022a2ddc0cc46498776014c12745e780a6179a2f7c3c5044f014c11345e98536060c44345e786ee22da2f0c077193917666228228835b06b43b842b98f1e1e2c0bc8c12844b089415c458b8776010c5d48413082a00122a2c4c90a4914561e081df114907860ef852108a5077e2118c3e8327064c0c881df07520782203c3950bdd0ff60298042878f0734114435b80a60ba4062424b947a24c41258a2a8143071c45a403583160d6c60782bb161a14940508c31006a08d412d859913ce27e44cf80e914aa162a1adcc030577010c03b8406806b0aec021809f006a2f0c17388d0857714941ad83c706aa0aea1adc15306b614921fac2ed130d02860c580a087ab008c0d2822c826701dc61a40a187fa027c0218c0307ea0ba41fe80a10a4a0ef404c84fd05da2f3c1ea841705e60b746078133029e057c195899087fb054c11e83fc880f1ff402143fd8a4a29c445a88bb00850aee05082ba87eb101c1fe83f50c920eaa1fac45f05da2c6a157c1cf07e904ce0b38133055d14460c585988a1f26c418389ae8a13318c114434f9936294219ec5e306790b061b9834e84070f141d2803d0a1e14241018427010214340f282c1014d07960d081a303ca0eaa287c03d078a143c438845100a6029a287c4651545142601e83c5183a00545a386e4826b10f4221813482b3056459844f3893203a436444eb84de0a52252c17709b209cc27944938d2a129424987268667154c5488332898b17e450d44a58ba61c7a249c3770e45120e2a787d088ab10945f1444d95d6111645a80e0887f22d4072442184e61f121f5c3eb09650fd60e481d1004d0e56100839507cf0f0c3a2805301890f0e1008b04872b08041e2886d038a073c213820100a6124c5d78167070a2f1445e405596d601540dc438585c603121c0c30912550cfe4bf8770858f2abc1bc428780ce2ab443042298472073c0044227889e10945ae4221887220820a2c053028908565c887be825323ec3e140f580a61c0a004c053038a002401e8129086a08141e28279045e11c45fc80f5163a190c2ec8157153e309463281730333283c0c1c72518261c8439f82910e9105be58f847881eb081401e818305c6014c1a280db01aa03d41ae80c105ae05ba07ac83701ea0d720c1c3c5040a11c45fc8435007a060c0ab816518722c3a0c1c053045104a6004818b045e04a458e818303d208520c1c18b038a02ec5fc83f30a7222f2094c22f031e062c004803d038a06ec171812882df025450c8455017104a606a8183019205bc094418381022254055813707862fe42ec416f844e0dd41108bd9061904a617182c681eb2cfc0948c6481870da44db400981c20b8c029800901f20f1421a838101ea03840e2826103062fe4198833e80132b641c08385019206ec0e282c701ea2344130805316ee09e4117885118e6261446c8bfb03f20a1c1108227018600245d28a4d0332075c0b74385840e03845a18984830b0f440c243818dc2062c0c7830100a60dfe2278323884a21e2180c6e112e905ae47083f481170c8c045830102d504364d4810d12250dd64ec8a3f13e2141c51e436593260c5c532434f90d21642182ca09060a283219ac05b00450bfe04582fe86030dfc180431d815a27f2186c16f12610b3e53382cf14be0ed452e42cf875e0ec453042c7924e26fc0248a09124e2f5c50940fd81fa179a13fcc67047d09ae07c856c8497092c28442598a6e14b4226424f88a218b42f240dd8afe037208cc17f0231089e51189d313d6141c5104221937627244e585071371085651b8a0f13ae07dc58341b39412285418a8968835b))))) (q (q (q (ReplayFast.packedGroup 6 0x2304476828101fa181448540fd8eea02ac48d82e3123902ae11d80aa81f300b427940ab81560eda061c0c3045e003c4f982e3062227aa061c22f001e291c1888a4318be08bc11d89f5001a003c3ba8a47076a24d45678a44811318bc4604079927224f448f849909e612dc2b38a8c806f0a8c27980291251003e03c800f039a00da007c0c300f208ec07c874504fa17640028079047603e43a281c5011206ec614800f001a08bc23989331232249c4918917125e0a0c1e883b1118217ac2d340f9818608ec07c85d9018903e60618079078a2b5406240c3870a0c3403c800f0472030c1d28037186e241448c835d124d030e11d8079070a030c1868053001e0f14006822f039e07341e3844f0256210c4448841107220c441a841907a20a941dc82488187014c173813d0e8901e602e8145070901760c582050525003e00780c5001e08bc11d823900ba0e9458b83c680bb017402f8239186d017600783c500ba031402980f906fd01761d2803d040a2a7c1e2823b01520f1c23880a900a610d45728b770bd1003e11d80fd0316040400780c30151003e11783c501fa062c0078101008a07140c3800d0052017c11c893b181e0b4c171890300ba0f7c5718079095a0a9c4f78560820303f400781d500be08ec11c8509070a054c0c5824d0925003e00780fd874a0404086400f80be08ec044800f0a120e144eb400f811207140c580fd078a0034117823b001e030e02980c2801f0fe458f827d00522b8c00280790066114c20c89cd13aa27744dc818901d2126415483b1001d03f6109810f039e2764044c1cf03160f14117830d080e0e541c2808901fa2bec5e2828a821f084c1d2810f04022762109c26b0402084c11d82b3050e09ae109823b040a09ac61482b3893228fa109c213056608146148a12856708045094293888a010a109c21304d60a1e117820113e109ae1178205185227c2109c00d005203a41418ad7043d08060e782e5088a0432087c20107cd02360258286801b08e400689ab011a08ec11c810f018a21741e3410f811a1dd411d810f00a604f61e380c318c5043e11c8385134d023604680c5021b010c3a2408d874a0f143ba808d0472014c1868c37060a043c07c826b0c5a00444d0899712a206d40fa810d0e0d043e1d2810185c61112055c1ff189d023617680ab001a08e408082e9136a023406241018472003408040ab84720034055810186b626aa055c2b5015603144d540ab85da0ad44d5808d877e073c07c8ad4801b023418a8239001a2542046c2930156003411d8239135a0dd4117831712aa254c283894f011a0b4417380ef12ae240418d82e500960acc4ae408d862e08e40068955047626b41ba822f12a6141c4a780ab08621b84022822f04720234077882f0f361d94087846f017e2cec09e81c5066a084c0804293801a08ec11c89ad045e126418b89528157003411c843512b2003411c80ab061e0b8c4ad40ab84722692006c23b047226b41ba822f06920e1c11d8239135a0dd41b7822f0156073c1df83c30a1e0a4c20e828309320ed400686110c3e1024259847309de105c1e685f113490a4e4cd8307133102ae1c3803d047608e44d6837506de0ed4117859b0a1e062424c83d503fe020403a8b61076e02ac02983c7073a15d41408b3505261dc432387cf0b6e10dc1f643d589320ed41ea89b31332106c141800d0be2184430f83eb08110f5618389a4801b165c073800c8787073c536400d893200321a4c3cb06920ede0ff807516c20f1c5314387845e050c1ba823b047226b41a4c3491339050e0ff8431028615d21bac23913410dbe11c89a103e60dbc3a282390622268a1b7c23b047207ec1b781cd10ba2544114807486df08e44d081f7132d0db648a8939129a0a8c4a043698ca22e4a1aec1f50925083622d820c8693141c4cb40f581ea1b1a182c053060907f60fe8a4a868f05dc2754203840a080a1a0c531061b014c1e1415182a20d22182c3c30e550ae6263851c84db13841ee424589220e1424542158cd6124a05cc125017107a603b8c6283c3010c03b8ad882931004537412389a60022067c0cf0b02301208bc17d15ee3062087cb2507ca2cea061cb1f040a0024228403389a6156c60680c3006614842858a8b10f1030e1aa82e30ab6104c087403384da111c221843d0ab600cc23080c28067156c209803305c61242019c373088e014c01280a9071e0054221843d0ab62c4406283ab00660d34269835c8067156c28585c5071600cc01340c3899e078203ec59104a6159201dc4a10185009615c80a9057208f401d802505d2162c1768117014d013e10a86fe804b00ec01282b9014d009615c823d047208cc0a38115004a013c370808303d201f40e983a50a4a0c143cb8375061a070c403407d804a0ae413f823d0472052408a804f0246222c041807d048a0e8c31680c30a4a16744134245804a0064122823d047208cc08a80830076144c0dc859106f20c744134313862228c2091c6e10032009c09182458736063c0da412380321b840138245032e222c0418a5b06260b5c09142458aba2b12091c37906d20dbc2ee883b104a048c26e8c8b0ad609143ee431382120db2027c1470216052413f82ef009e00cc175847885ab200c132881c82e3196c36340258572052413f814716ea05c408581150466) (ReplayFast.packedGroup 6 0x65c0d1819f03420674011809511e5008e0c08767004609340358228804706043b3856f010a03dc011419d8eba08ac28680530eb21a7c39c855502ee099414a8c1d0b7a0c340f385af06be06743ad422b84561c8a138c0bb17f22a041868a92847f0b5437e41318262062c3d2413182622e4408d41318fd61cbc11f813102360a443ec827d186214341868b3c847f1b3c08d85d30fd1086609d850b045d04c63f586cf023604c413982650fd21f54201840d09c208fa098c01707d2046c02987e70d9e16343f18415066208643f4411b8262206c3ee8271023620443778053103205e4320411b8dde05e40298819103a2e5421c897b0a5617e4303847707d231643fb811b16be0cc440b8b8f167509c63ee80bb0f7a2a943a54219817a014c3f3854d06562fcc15e84f50fc904c63ee84ef04e2205c09882ad0f1a1bbc029881907e205e4462413180ee014c40c80bb09de1bbc06481bb043204be0bc811d09b215344bd8363026217dc025862b025d0866130807b033e1ec443d8218825f04741b0854d169204bc098849700520cf447542718006014c40c8b5f10221bbc138878d02f20cca138c6ef0606136c3fb426b84fa2c9a017c9ad09e226a2007c02f001d0526017814884cf00bc422403b805e00ea131c02f069d08a6017822884b300bc27d4251805e1872127c02f097d05460178150849b00bc58c40f7805e03da124c02f04b108fe0178a26847700bc214422f805e0bea10fc02f0b51084e0178388842300bc2254201805e12e20f8c02f18b907b6017856883d300bc4694059805e01620b1c02f02c5079601788a483ab00bc44e41cf805e0b2a0c4c02f1121061e017888a82d700bc43f4169805e16920b2c02f0b1d018e0178062827700bc2a440fd805e308a051c80b05222052036c13717810086017802103fe020403681d304222ce40f681a310b501b601081ff010232143fd857503da063c0c683d3050a07940e9402189fa2ee424e849f077a18a43fd816503fe02042ba8021115a19fc0ad813b0f2206345b780a301fa01b20b2c3bd14c505863a3849282bf0d0c5cf8bbc829f0ddc3ae414b931e2b6a0a2c931025a26aa0a1c02f065104fe213830d0086114a09ec02f0a2a22ba095c4c109a20eaa087c55b161501e60e984ff00f104360808107837622d2080c1070202070c0de89c6820f245c49781bf0203000c40340fd851604fc0b2816705e20d4a07cc02f007a2b040b6815f18163192044c931147a290451d834b13550216001823e80f701ec13186dd04ce1bba03dc27b0df501e601783c703a500de155807b0ded00be0178003110900be01b889b05d200ba01bc037110608d401b888316ca225c09581bf07a2228c2788497096900de03c823d006d01e6042812a806f04ac121803700f2021600588a2806f217409581bf07d2098401b4079807200be095829b02c205a414e8079110a00bc2818847110609fc3ed824310e6221c141814f0e6900de0cb829d03a61ab4419402f805e228c11e812b00f2221401788a3046a02240488037037e05840b4814b010a062c128402f911200bc03c8885006e0ecc09582db0c1a030e2e682b6811301e44428037025607cc06188a30112002c11988828187024403c888502560a6c0b08169053a08d411e88830296221c121873705221cd2044c09100f2221401b83e9053605840b488a30a8613c40a5824e810b02440b08169018501e603c8888806f226c443808502560a6c14e808904fe1f6c2818873110600dc141888504861fbc0c5823f0efa09c427e87f081130214444889f03d2010a042c8870256065c14d85470112021444d80f90a0604ac14d829d10e6211c441827f0506217401b8859110a20cc121812d0dad03e64448309111e07c4449408985360a7c07c8b590a0631ec44d812b05360a7401b88731106022444240f9913e2222061c14b092500de0e780368157012401583b307a205aa044c24305061eaa01bc29d067100b61ed8614801f0f0436c88a4801b13c40e18860800700b400780791442003406180fd000600a4044402d85d203f401b802d007a03f407c800d000600a4061800f047602ac1e583b702020a0c4f283b11206161c4f14101818603f4080800c815702ac03cc0c300f203f2055c00d01fa030c01680ab020323040738101000502ae07c80c3001e0a0414180ab13c1040601480e90b06041a016c0fd001e08ec08082cf005904061e5804501fa00340018029018603a40078903020e160c2f184f307622f241b240fd801e08ec52080fd04760c4451140fd84760b8c51c40f98476285c0078037142902261da84f280f30a8c0064037876a00b60068003005213cc0614003801e1dd4001823b129a030c006822f04720db41e5802d076e243c07c83b112960b944a3402d801e1dd449e823b129a030c006822f123e01e414183b10112252c0f98c2880071dd4493802d00060ed40618775006e0032001cc5f000500b63ba823b1265000e00680c301d21dd4117823b126e03f44a48003122200b408385830bc61812001c77504760034061822f0202000c49083b702860f2c4a283071285000e074821f0b5616240fb841d0006041a080c0c30eea08ec14082830156248207ec0c3001a0ed407c83b504761dd411789370186003428384b70c3e189407385e30b9a)) (q (ReplayFast.packedGroup 6 0x2be016806f04c2328c0f48087916a0984037802d004e0b8c651406f803a04243828634805b00b402982e9008601ba016c41304c2103c2cc88b505d2009c1ed802d08ca117c11283bf075500b62098261116a0ba401383db005a06d40088a84805b104c45a8261081e1664174802707b600b429784e505da29cc2478bcd05d200b429782ed091e031c0438478805b104c207802d00a6040410b80af01c6044a084c37b0d6e09cc3c940e3803a038c2ab814081c7038c04881168203104c207859905d204040b2813b15421224553898c8203104c45a8261081e166401682e9004e0f6c296842f029219340f78013150900b62078261082622d417480270b322f2c0298043005a0bb436f402d8222042c2098be5046600b207cc6a3144103ce609871081770c3456d4081946a070c496406380a602f405d8062803300643c140518a9e019413a81591681008e0588116803b007407980231756306a00ec0f3004600740288519047a054c01e82030992134c0368003046a23942e28081116203e2040c4d309922fbc1bc40518046134c47c810f004613240288279010208dc561408184f22c34047802280df0bb412340518006008c264808101e60e640378051003a00f4255408180460204286806c8103000c5868023010208f4047c235181e096a040c023099203cc0408b91052223ec0478a590c89023e2e98b828103000c047805100461324079801d0202065c0848965010208f449d88948213024406886550416154c08b80af07e631a2080c4c90122195c5e880d10416154c08b80b308ba0b5c35d833b0fa625f4366408f961a008c264823d000608d460789ff04b601ea037c0510046134453540519836008a020c015071e2ec45b7402381e6008a01ac38d06f1008e2928041004600d4037801d15be054c01e808500a2156c00a818880df2c0c4588152804714940208023003a303c09a806e80831494020800300460074080406f8c960014135840b13f9010601a8023003a156c473841315be2bc4245844315f60104012832f0c9614840858a7114a20864056808f0b5a01bc0d4403595be008c084803507fe165201ac003006a04242ad88e700460ac40198c4d0346084c1bc4147878a2f32084c0030046007429281018c96001420a842c81e7000c01a40e585d6188206acc8307c606dc2518c568047000c01a80e5022215b40728115000603540118c3101e60de207ec0d70ed103ce11987450b22166431b40e58046054a06ac003116a03542ad82e9150a0efc4e88027002210f423f89c101f9035601180d501b30ba418f40d5803a0eec080800480a30d041a280f280470e94292401d80a6060402880c5013e036404d809501aa302c64f802317e2055c60781390006007429280850c960d1413383dd0749007626084c909a6007410481cf021203945f6410984ce03e603d8bdf101903960d28b6d05b2074a011c003018a01440a381f103020354131811506f20bb401140c580ee076a028c44d013e03e40c0807701c9003e02880c50976146400740c587fa01441e0855d09ee0754229405180a20b8c0d780c4820714145d684e115d903160848053020603141fb410988fe050c1fd83bb07fa077a028c55d00a60f141028203074a000c08482af0a0a2eb4270838f00a22e320a4c3bd02d60eaa098c35517c1046e2408a94820313e43168a9502d10306226804281130ee45cc86230b920e5c547405b80122c7a025c18100a606ec13088b500961ff408d809b012a1d146358bab074a296c486810107360e7c0fe80d503e2080409c807f0a4a016c160814d018220a43e684390111046e0dd88b503b5012e0dd85990096046c58184c90ab21434186851e823706ec30b404b8376185c0dd88b50b320984025803503b631ac1d28c3081ef06ec1d28a368097012c134826f0e6d012e0dd815500961aa45f5869c809706ec2cc82610a8a112422081490047132431e4021803a19dc36781750042008c3ee826504de1f543bb84e101ee1f9c02583e9080610343f5816908ae08c2025c7dd00461b3c13287d50096008207bc7dd00421b3c01182650faa09bc3bb8411009731643f5402391f61f72010c7dd11f61fa436782730fb9007608d8053003a012c367826f0fce18fc2e085d10aaa05dc1c8401d8096008c08d8021183a0c3407b8545003903de60e830d01ee03bc37081ff000623f207bcc1d061a15145af83788043008c05d8021116a2dcc3ae404b804600843bb80bb116a2dcc38940238042046c011804b0d621e5c07b82910e261e1c2868b03061a301c2e9879481ef1ac40bb8aaa8097012c08d8c950df9012e098811b004603dc0a5826114ea09bc025414b82fe155456e8afc8263046c01082ad11f503de029811b192a1be2025c4e116b62fac3734023823600843b680530f92155436183470b8217445694021823604c40c58023000601dc01080bb03760324492804b150226f418686e1009228140cc89f8809701dc01081a3033e068429d89250376032450186e113f22f5c02589fb05ae235458e89f7051a08aa010c077004203dc1e7402188ea098403d84bd09961324010814a81ef0984280807b099208fa011c11b0262062c0118b9080d71ebc13286c28047008c5fc827108da11a43ae806b026e0f4a035c75d01760fcc47940238176) (q (ReplayFast.packedGroup 6 0x2d52011c061003a1e5c030807d0cde1e4c011879d02f61adc3c9826104e600b430b80810aba310a011c7930aae19bc31a89db08ce098430b8115099a2e2432680850122015c11180230bbe0264055877a80fb01843cb8799027231f2030c71d0e2e1c4c285869300c205e4291871912f617fc2e182b901021d0c38740618a160184029843d0ab6110c22382150152001c242811b06ee23dc1228c8712cd01863498061156a032438c83770e1e0204139812e80c31c642a984350d2605e432f8043042a124c58a8aff0e221c2423780c706e61c5408e8495064e14ac2fa85f906c6176c2be8607057a032c23b8b3b065a018415f807d05ee158c1d685d506310066629801901a20f941d580e1012e0ea2068c5fd0cda025c06f40cf91ea2ab40ec40af80a602a4029803d0006239401f800f191502ae00882cc81430704055400d87620032027c09f009d0066008801880770d4401d409d8aaa0d1a049c003015d022e11d808a807705b401d408f842a25dc4b3408995922a92040c71b003a1e7a03dc2e3000d01ce171808e80d30bbc003404f80a601ea024c8e304b500e6232846108c601cc5b3400b8aa215343e040078016317c0038069146a0efc123852908f208145db400b8072012451c8355143a002c18880f70a51002e01c8007009228e41aa8069146a000c16e892d06b2269c4ff812d146603ac014830b001501262588039000e012450e8069146a013c4d38311146e11e4294808305c101261748007125a00e41ab89a7005228cc2a08a34807300e451c8049134e001c0408a33143a01a451a823913fe24b4015849705ba28945cc8b9d0b8e173c0738579107e03b40444081809221544d3404980720124174804e8073000c01c8a33000e24b44ff8081047a13f417489a7143a04b411a823d134e27fc4f6849b0de6090404e4039807208f44d34049800e28d43708068807328cc0758007125a00a400189ff025a04142c28573009228d431d863100722872024c00705ba002e024892c800f0bac50e800b134e0bcc51a8031020e001a005c00b047a28e2005c2f3146a22d405081cd138a27fc0058089846627b2034c00307d227fc4968a1d010200ac003ca1d00d2269c00189ff011228e411a89ed01d218ec49688b50142001c4e2408989e20222034ca1d07660adc2e58603046608f44f68a390932000c10d89fe809f0bcc51c8003143a28cc075892d0c6627fa024c631144900e61698a24800f27b407481bb0486001c4968029025a0124027857100d1001e0e88a3513da001c0058a38800f0fa4130819703a627b412181bb0072287400382df144900d628c8034810f024c249403781a2021c22c8036816701dc113833105862dfa057c1ab0325029e31b8a571741028e35c87a6811f00fc17580e0807f0bac1718003007e04c4174885518be269c4ff8a35125a28e41a58a32810f0e645ca80d080fb113c19b84250a4d01ee00e845080df014c5b4845080db2aec0424057835a1e4a027ca7d01ce175c597404182fa033a01ac51b027500be3e386c104e61eea007c06f0316003a00ac565034e01f2007c015003a013c00787c504e600ba007c00f002a00743e8402f82e22e4435f4015805e005450b802d005e015c2788a12805f0054016805700de00d400e804f08ea014c0b8806d008207d44bb8025005e04b403d84f1125e0bbc51a407b92660bbc51c406d95f62d644bb8bf703f613c45204057809e003c00e805702e2021c411405780ae01bc0168015006a09040dd8473142e284c4d083e10c1a183c2e685b511da09dc504812d05d6249a02bc261001e00d408a8618809f00d4016804f145e2a82027c137006a01bc1308aa11716108c0d383d28083276427889dc806b00b401a80f100de0074020845f12110106029800f0caa0e64049802d006a2f140378af10a96013c0208970806b0cbc00780530caa00dc059801d006a0e640498116806b155c33d4015801e00b4029803500f60e6432a801501e228bc245854b065e013e01b80b3003a19ec02782a115c2145c043865a802b003c03d839900a61954037801d078221f4300845308d6024c036832f00a60a244b882f9177e015c00a8b6e80db007443e80530782077c300800f09ae045403d8655006a01bc01b808f15e2152c036408f801e007443e860108a6121c60a81d480db00744d3806d141e05c409688c680f701ec08a8261046e003c561407b98360074007807b005a2d4427484e500a611ac29b8aa103ba01bc0c68bef046a11d412082610122029c00a8ae1069a303c12b8187032e05cc04780a31422072c4f440a380a605c43408087065e028c0598c190af6277c31c87e0811f120c1c885f90afa014c329832f0f45021e1488273101d01ee130808e806b00d426184d50db100d601a800f00f500d6037800f08be00d41e486d8806b0e7c2618034801f0074043800f074e0e7c22980530086021a007c08700a6010c0078087003a21f2007c02d010e218c13083d9090204f403780af09c213dc1e28c4b001e0bbc0e980d5003606e43b58bcc81ab15740818084815f09840168087001e157411e88af03ba0b8c1e283231875021e016826118fd01be130802d00de31fc029804300de15740168261010e32440578a9903aa108c2138b3d01a902be037802d04c2157405783c51875) (ReplayFast.packedGroup 6 0x2bc1e28487090221e42128c2f111a2194229848d003e00cc0a84011800e00b41e280af032a004c0088485000621942d888db038624a41c08904802300b41e28195002600440578007005a1214001802700a6219401b8c93003a07b40478080806f000c2438481004e180443e813f08a606d40db8bcd04a6059c14780570e5900ae20981d280130024003401b81160bfa00bc01d0ea100260048003008e00dc26484d309a200ac00b837914b62fbc025859911bd005e023803709a613241bc83310056005c5f785990076006c0d881b7074212a402c401b806e011c26984c906f22fbc023803709a613241bc8125003600ac2cc82d7161a0dc45ff805906fa015202cc2e3174100ee023803709a613241bc82d700ee02e4023803705ae134c264837900560bb400b84e7025613442dc8bef0b320b8c01d85b114c610ca01dc047005600dc26484d306f22fbc2cc819106620b8c17e805502ba00ec24680a680ab011c01580370992166417181f10649013e17189848097014c17682e300c2035c03180fc80570bb403b802b0006074a015c047001200ac2924037808e0024292402b831a062c001802b008e2ddc19881bb002e12c426984c9046a08f41bc8591009630740f580ef066200241718053006e23f2025c047001200ac03b805301921a645b5804b133e1dfc5ef89fb140624944b286bd0f6e1ee43da83ef0052016a025c57715662ae40ad88d1074210aa023c0470316012a023c047009700ac38e86a7192a1d4a023c02b16ee011c025875300a6114435385d30ec609f40278a4d0e65013e353847500aa2812025c02b00a61d82023c02b00a61d8421c80f50f8a174c5a2841500b900ae001801d0112011c01586c7009e0074023802b018a026c04a804b00ee02240c0806d0d520e64033807f0ece016457a406d812a026c00e8047011201dc48681f100fe0512025c08900a6018400e804b01ea0cfc0f1826d08422d12033c0770289011e0448ae6805701dc0ed804f012a026c00e804b0112014c015833f01ea08842e98265105a09b421c88088057012c0c082e300ee03246058c9f008e2884498802317ae28f40e489c90056075c0338393077215c45208a7d046a2cbc12189f2809f031402782e31301012e02580c480c7107c094404b8112000c0258053009e007450288fb04421f1202ec05d00c601b406280950662060417180710ece01ba038c05914520062037c05d018a026c587815680bb01740a7406d80ba2b9a031c05d09de0b8c03b80530192043403c806d08a2018a036c053067d018e51e893113920284510405d80121512017c0a3016a00ba005c55500161f0a02dc533094a023202ac2650e790126176800680871d6400e8828806b0cbc003402d8012010a00cc31301f1005601e8a9e8013014c004801508a2087c22a801d09ee00641bc836710de1d5a00cc00900a600542698450802b0024029801907820c3400a835106ee0dcc01688dd0bda293c5c38bbb0176062c2af81d509da00d40da82550036012404f84a704210126029802d00120f04313807310f100d6029802d11ba000c00c801506e617b41bb8009149e157c0ea84ed05ae01dc08f8b710afe000c03b823511c6095a016c01509a6002200ac00900a6005412c851b0a3200b45ab88b30716005c164402d8012014c00c82590882146c16b83c100ee0e8c24e84bb0942018c1bc82c70242057403e401980e6002400a807700a60bd400c802d04b2146c28c844102c604aa016c019001201cc00a807705ea093c03740198012014c039801500ee0bd41e0824908a2087c54a81e506d6134c1bc4009805a081401681e1005a002402983c50c4e081443c4009805a000c00a80770892110401a8331017a2b7c16280bb177a00240e9807100320152004c331017a0b145ab800315be02fc5f980bb0892110400a8a7f02be002402d80c08013000c03b83790012037c49f8bdb0b3100d6016805d000600b42248015006a156428284df063900d6016803515be02ec0c580530d660aec5bb843500da0da201ac035005a2b7c05d805305762ddc21a825f0eb100d600182e300120c92016c05308a2007403b805308a200b400480030c962ddc1bb80350662021401b818300910216001830d0ede124a01ac02d00a6036c228402d802a000c029802d0c7a1142016c05308a200b400e8492805b014c22880030c96025c1a28379002a02cc316830d078a06345cb80ad084a0264465801d005a20dc59f8085045a314401a8006813301dc0298099003a2ddc01b876e813306341ee80b716f9025e029834506f200540598435012e0f141d28ba902a62ddc0798718812f000c0298435078a0e945d486e1089e054c2128b770b621acc036cc1309c500d61bc812705ae0b1c54d806c802b000c17680970132005c1dd80150802050c29b8168802b02641768077002a0f5c01a84d3003a1304235816f10ea0e0c3ab40358132192c00ac2ed089a02ac04c8017006a0054176830d001201dc16e8379003a190c1b8818d01fe2e0404240ab802a0bb4534401580a622dc00a809905da01dc055852f01a2049c06f800906f103460e4825c8157101400a80990776179200ac099002e0eec029851b09a61464128801506f10266029813308a1025e0c585e080fb049406e4061892600743e7402d8246)))) (q (q (ReplayFast.packedGroup 5 0x2412023c03b124e0bac0d9403b801a00ec02580471425012e01d800d17ee011e1d780458872033a021c9a103f6254201dc05f12c6015201cc96d03f6282a007c377001d00de21a8032806b01ec069403380f625d2007c00f008500c60078060805f003c477402b801e1b42014c00f0e01009e0078066804b003c40f4021801e017200fc00f0de1006600788208023062c0084013801e0162008c03f040a22d40068011062224a450f80230386000c4fc401185da083a006c01112620bac006800901a6004417789308023003442a8010801b000c0098931140a00340e18a3d05d20042006c013126228140088a87008a26ac0098931025a00a41698a2b0c6215e4307800d02622902009c8b505d628844d582f3147a31cc0098a41006207340e38a0513920b7c51580190186164a00cc04d046a27ca009c8ed0b92182c45a81cd038e281416d89c88023003c510805f000e0b5c176824b06360162007c019001e004400f801307e9007e01982e30032003c00f4019806a000c00c80ef001e00da00cc0490031006e06b80208033006c3a28069004e00e400c806e804324943b4808500ca03ea00cc021001e00442ae80190c6d00860108011001e07e2010c03501dd003e001800e8033006c06b400f807e003c0088019007a01fa007c011001e260200dc01b031602ba00dc0990036004401a802b01de184c0e28637003600d401580ef0c26067c0e28099004a104c047804b004200440078511007606ca015c0110132261200dc0030035007e00889848037007c008804f003e0b8c00d855d006a03bc17b80470056065c0088083031607e4017401b8826007c01a804b003608bc04d818f08261b2c04a409b80220c02041c0110c6d01fe041807e81330b8c00f409789920014292404d837e013200dc23b0035002e239800a812b004410e408f80222fd2037c01109150096008887680430044517401380920b8c019400580260094269801300220ddc0024013805a004c00e802d002218b41a2808f008601bc1058007004201640638146811f00740168492804b00b4009400980120092046c0090231022e0048662800b002400240898012194a042c0090ce101d6004807481030024472407f8012029203ec009015101e6004867280ef00243304073801219e2038c0090cb901be004866480db0024341406780121a1a031c0090c9d0176004869080b70024342405980120cda02bc0090d15015650981c3124d0136121804d0309014e1378acc809700445a8404785e60bbc019403b82c219fc34c40378022081a019c01101e1007e0088ae880271144008c03500d201ec01680070022) (ReplayFast.packedGroup 4 0x6ec009801b000a0054137802a802b23ec0094005800a004c00f801b08ce09bc36a4005803a001400a401f80e6007403b401b8e1200743bd401980d61ef200bc07b0c6d004e00b80970025005e00b802300ae019437a40178032015c58985f90afa032c048875317122072009c0130046006c00b805100d9006e3778013802e0234009802300360fc413a8051118a0dcc02d401b8d3a007437a40158066004403e4013804a009c011802f003e0194001803a8017025c03d800d00d2006c00580051742005431b400b8062001e0448b130ba202241cc8031001611d402180a2800300d400686c7003a000421c84928003011403e8087000e001435086a70a161a7c15c86a500020b8c4c44001808a001c0098005056a2614190898b098a05f42a9857d0c0e033406584770b3e00041f788a8808b018c00e80708087116c2d1861b053211ec0cb83e9007f01a40e9403d8aaa116c14b82990386168201dc069124900e645a8924806f00441034017802e208a01ac031001b00d4004c005001a002401b4035806a000c00288df00ea259201ac0050092003401c81f7006a00f40f9803f010201d44e9830713a900e601c800d1342282c0348a13075e249c02a804480730b5c0034035801a00ec01c82d7006900ee006804301b200ec02381fb01ca)) (q (ReplayFast.packedGroup 3 0x3a002c01704c2006c01680050a21006e01f801a800b001401b4017800600b40088016801f0824007400581260012010c4750009007e04587291249003e001800f0026008c00f8045011a004c04e85c10ba225ea00fc005001e116c04680230162007c2df8afd007207042dd89df0419007e058845b007a06f40df8040801f007c01188b50026000c007802100a600a200fc08d0046153c1c885ff0b8616cc009401b821a008a00aca79008500160028015003d001604b800d000a006c0c587a8803f007c3f64015802a009400e8730804b00742e98696803f1f842e986d4802b0054002818b0035005600687a0800b) (q (ReplayFast.packedGroup 2 0x4c029826f0011000600280008013001404240078006001c006800b001d001e002800d0062001c006837700120ddc002800d0062154c008400980420022008c005001a00c400a80788017001400e800a801f00140cd40098032001602480090022054c002800300d2062c0118013012e007a002c0050316) (ReplayFast.packedGroup 0 0x18069000e008c0008007001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18271 : (runProg 6 (evenMask 217) (s18271,get4 s18271 0) p18271).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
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
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h46 h48 h76 h82 h88 h90 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u45 := (R u48 (R u46 (R u38 Z2350 38) 46) 48)
  have u42 := (R u48 (R u46 (R u38 Z2359 38) 46) 48)
  have u62 := (R u48 (R u46 (R u38 Z2362 38) 46) 48)
  have u14 := (R u48 (R u46 (R u38 Z2363 38) 46) 48)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s18271 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5636 u42 42),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u82 Z1109 82),(R (R Z7506 u24 24) u88 88),(R u82 Z1109 82),(R u82 Z1109 82)⟩,(R u100 Z2681 100),Z3765⟩,⟨⟨(R u65 Z226 65),Z6346,(R u65 Z226 65),(R u65 Z226 65)⟩,Z1447,Z2888,(R Z4848 u62 62)⟩,⟨⟨Z455,Z6713,Z455,Z455⟩,(R Z1922 u102 102),(R u108 Z3114 108),(R Z5054 u76 76)⟩,⟨⟨(R u79 Z786 79),Z6979,(R u79 Z786 79),(R u79 Z786 79)⟩,(R Z2342 u110 110),Z3399,Z5245⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5751 u62 62) u96 96),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1262 90),(R (R Z7529 u24 24) u88 88),(R u90 Z1262 90),(R u90 Z1262 90)⟩,(R u113 Z2727 113),Z3843⟩,⟨⟨Z290,(R (R Z6396 u24 24) u88 88),Z290,Z290⟩,(R Z1630 u24 24),(R u113 Z2946 113),(R (R (R Z4916 u14 14) u45 45) u76 76)⟩,⟨⟨(R u79 Z551 79),Z6792,(R u79 Z551 79),(R u79 Z551 79)⟩,Z2004,(R (R Z3226 u94 94) u110 110),(R Z5080 u14 14)⟩,⟨⟨Z949,(R (R (R Z7084 u24 24) u88 88) u94 94),Z949,Z949⟩,(R u113 Z2530 113),Z3536,(R Z5316 u96 96)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z6018,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1341,(R (R Z7566 u24 24) u88 88),Z1341,Z1341⟩,Z2788,(R (R Z4188 u14 14) u62 62)⟩,⟨⟨(R u79 Z341 79),Z6470,(R u79 Z341 79),(R u79 Z341 79)⟩,(R Z1789 u36 36),(R u90 Z2998 90),(R Z4944 u76 76)⟩,⟨⟨(R u79 Z659 79),Z6846,(R u79 Z659 79),(R u79 Z659 79)⟩,Z2116,(R u127 Z3258 127),(R (R Z5131 u14 14) u42 42)⟩,⟨⟨Z980,(R (R Z7310 u24 24) u88 88),Z980,Z980⟩,(R u113 Z2572 113),Z3618,(R Z5370 u96 96)⟩⟩,⟨⟨⟨Z152,Z6118,Z152,Z152⟩,⟨Z1394,Z7768,Z1394,Z1394⟩,(R u127 Z2837 127),(R Z4753 u14 14)⟩,⟨⟨(R Z402 u88 88),Z6596,(R Z402 u88 88),(R Z402 u88 88)⟩,(R u100 Z1854 100),(R u127 Z3051 127),(R Z4989 u76 76)⟩,⟨⟨(R u79 Z745 79),(R (R Z6918 u24 24) u88 88),(R u79 Z745 79),(R u79 Z745 79)⟩,(R (R Z2212 u44 44) u47 47),Z3317,(R (R Z5191 u14 14) u62 62)⟩,⟨⟨Z1053,Z7451,Z1053,Z1053⟩,(R u113 Z2634 113),Z3686,(R (R Z5463 u62 62) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5651 u62 62),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1129,(R (R (R Z7512 u24 24) u88 88) u94 94),Z1129,Z1129⟩,Z2686,Z3793⟩,⟨⟨(R u65 Z237 65),(R (R Z6362 u24 24) u88 88),(R u65 Z237 65),(R u65 Z237 65)⟩,(R Z1495 u94 94),Z2902,(R Z4857 u96 96)⟩,⟨⟨(R (R (R Z485 u14 14) u26 26) u42 42),Z6723,(R (R (R Z485 u14 14) u26 26) u42 42),(R (R (R Z485 u14 14) u26 26) u42 42)⟩,(R u38 Z1931 38),(R u127 Z3152 127),(R Z5058 u14 14)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z6999,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,Z2347,Z3418,(R Z5257 u62 62)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5851 u42 42) u62 62),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z1271 90),(R (R Z7536 u24 24) u88 88),(R u90 Z1271 90),(R u90 Z1271 90)⟩,(R u113 Z2738 113),Z3858⟩,⟨⟨(R Z297 u102 102),Z6414,(R Z297 u102 102),(R Z297 u102 102)⟩,(R u49 (R u1 Z1678 1) 49),(R u113 Z2955 113),(R Z4921 u76 76)⟩,⟨⟨(R Z562 u76 76),(R (R Z6796 u24 24) u88 88),(R Z562 u76 76),(R Z562 u76 76)⟩,Z2027,(R u63 Z3234 63),(R (R Z5087 u14 14) u62 62)⟩,⟨⟨Z953,(R (R Z7092 u24 24) u88 88),Z953,Z953⟩,(R u113 Z2537 113),Z3557,(R Z5326 u62 62)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z6048 u24 24) u88 88),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1370,(R Z7633 u94 94),Z1370,Z1370⟩,Z2797,(R Z4548 u96 96)⟩,⟨⟨Z353,(R Z6496 u94 94),Z353,Z353⟩,(R u100 Z1799 100),(R u90 Z3004 90),(R Z4953 u76 76)⟩,⟨⟨Z708,Z6873,Z708,Z708⟩,Z2133,(R u127 Z3263 127),(R (R Z5140 u14 14) u96 96)⟩,⟨⟨(R u82 Z1000 82),(R (R Z7318 u24 24) u88 88),(R u82 Z1000 82),(R u82 Z1000 82)⟩,(R u113 (R u82 Z2576 82) 113),Z3633,(R Z5400 u42 42)⟩⟩,⟨⟨⟨(R Z165 u36 36),Z6158,(R Z165 u36 36),(R Z165 u36 36)⟩,Z1402,(R u127 Z2847 127),Z4768⟩,⟨⟨(R u1 Z414 1),Z6628,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u108 (R u100 Z1858 100) 108),(R u127 Z3062 127),(R Z5000 u76 76)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u79 Z749 79),(R u79 Z749 79)⟩,(R u108 Z2219 108),Z3323,(R Z5197 u96 96)⟩,⟨⟨(R Z1070 u81 81),(R (R (R Z7490 u24 24) u88 88) u94 94),(R Z1070 u81 81),(R Z1070 u81 81)⟩,Z2647,Z3704,(R Z5492 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5725 u42 42) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1168,(R (R (R Z7516 u24 24) u88 88) u94 94),Z1168,Z1168⟩,Z2691,Z3810⟩,⟨⟨Z247,(R (R Z6372 u24 24) u88 88),Z247,Z247⟩,Z1502,(R Z2910 u88 88),Z4901⟩,⟨⟨(R u90 Z502 90),Z6730,(R u90 Z502 90),(R u90 Z502 90)⟩,(R u46 (R u38 Z1941 38) 46),(R u127 Z3163 127),(R Z5065 u14 14)⟩,⟨⟨(R u90 (R u82 Z907 82) 90),(R Z7020 u40 40),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z3500,(R Z5266 u96 96)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5970,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1318 90),(R (R Z7544 u24 24) u88 88),(R u90 Z1318 90),(R u90 Z1318 90)⟩,(R u113 Z2745 113),Z3866⟩,⟨⟨(R u15 Z308 15),Z6444,(R u15 Z308 15),(R u15 Z308 15)⟩,(R u113 (R u65 Z1704 65) 113),Z2965,(R (R Z4930 u42 42) u76 76)⟩,⟨⟨(R Z590 u44 44),(R (R Z6804 u24 24) u88 88),(R Z590 u44 44),(R Z590 u44 44)⟩,(R u100 Z2063 100),(R u127 Z3250 127),(R Z5100 u14 14)⟩,⟨⟨(R Z964 u81 81),Z7099,(R Z964 u81 81),(R Z964 u81 81)⟩,(R u49 Z2543 49),Z3579,Z5350⟩⟩,⟨⟨⟨(R u65 Z116 65),Z6064,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1381,Z7650,Z1381,Z1381⟩,(R Z2803 u102 102),(R Z4734 u76 76)⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z6538,(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,(R u100 Z1845 100),(R u90 Z3009 90),(R Z4963 u76 76)⟩,⟨⟨(R (R Z721 u94 94) u110 110),(R (R Z6887 u24 24) u88 88),(R (R Z721 u94 94) u110 110),(R (R Z721 u94 94) u110 110)⟩,(R u108 Z2165 108),(R u63 Z3271 63),(R (R Z5146 u14 14) u96 96)⟩,⟨⟨(R u82 Z1012 82),(R (R (R Z7400 u24 24) u88 88) u94 94),(R u82 Z1012 82),(R u82 Z1012 82)⟩,(R u49 Z2598 49),Z3642,(R Z5417 u62 62)⟩⟩,⟨⟨⟨Z179,Z6288,Z179,Z179⟩,Z1412,Z2855,(R Z4788 u96 96)⟩,⟨⟨(R u65 Z437 65),(R Z6648 u40 40),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u100 Z1863 100),Z3086,(R (R Z5009 u76 76) u96 96)⟩,⟨⟨(R u79 Z757 79),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u79 Z757 79),(R u79 Z757 79)⟩,Z2241,Z3351,(R Z5207 u62 62)⟩,⟨⟨(R Z1075 u81 81),(R (R Z7498 u24 24) u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,Z2665,Z3756,Z5596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5735 u42 42) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1180 u88 88),(R (R Z7522 u24 24) u88 88),(R Z1180 u88 88),(R Z1180 u88 88)⟩,Z2700,Z3830⟩,⟨⟨Z281,(R (R Z6380 u24 24) u88 88),Z281,Z281⟩,(R u63 (R u15 Z1573 15) 63),(R u49 Z2921 49),(R (R Z4908 u14 14) u76 76)⟩,⟨⟨Z512,(R (R Z6779 u24 24) u88 88),Z512,Z512⟩,(R (R u38 Z1947 38) u40 40),Z3208,(R Z5070 u14 14)⟩,⟨⟨Z934,Z7072,Z934,Z934⟩,(R u49 Z2524 49),Z3519,(R (R Z5306 u45 45) u62 62)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5986 u94 94),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R (R (R Z7551 u24 24) u40 40) u88 88),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,(R u38 Z2769 38),(R Z4056 u76 76)⟩,⟨⟨(R u79 Z331 79),Z6458,(R u79 Z331 79),(R u79 Z331 79)⟩,(R u100 Z1753 100),(R (R (R Z2991 u26 26) u42 42) u62 62),(R Z4937 u76 76)⟩,⟨⟨(R u79 Z648 79),Z6816,(R u79 Z648 79),(R u79 Z648 79)⟩,Z2099,(R u127 Z3254 127),(R (R Z5120 u14 14) u42 42)⟩,⟨⟨(R Z969 u81 81),(R (R Z7293 u24 24) u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,(R u49 Z2549 49),Z3613,Z5361⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6100,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1389,Z7746,Z1389,Z1389⟩,(R u63 Z2814 63),(R (R Z4744 u42 42) u76 76)⟩,⟨⟨Z392,Z6566,Z392,Z392⟩,(R u100 Z1850 100),(R u63 Z3024 63),(R (R Z4980 u76 76) u96 96)⟩,⟨⟨(R u15 Z735 15),Z6893,(R u15 Z735 15),(R u15 Z735 15)⟩,(R u108 Z2178 108),(R u127 Z3291 127),(R (R Z5175 u14 14) u42 42)⟩,⟨⟨Z1037,(R (R Z7408 u24 24) u88 88),Z1037,Z1037⟩,(R u113 Z2623 113),Z3651,(R Z5447 u42 42)⟩⟩,⟨⟨⟨Z194,Z6310,Z194,Z194⟩,(R u90 Z1422 90),(R (R Z2883 u24 24) u40 40),(R Z4812 u62 62)⟩,⟨⟨(R u65 Z447 65),Z6670,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1913,(R u108 Z3105 108),(R (R Z5039 u42 42) u76 76)⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R Z6971 u94 94),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,(R (R u108 (R Z2291 u76 76) 108) u112 112),Z3359,Z5220⟩,⟨⟨Z1086,(R (R Z7502 u24 24) u88 88),Z1086,Z1086⟩,(R Z2673 u36 36),Z3761,(R Z5605 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5637 u42 42) u62 62),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1112,(R (R Z7509 u24 24) u88 88),Z1112,Z1112⟩,Z2682,Z3767⟩,⟨⟨(R u65 Z227 65),(R (R Z6350 u24 24) u88 88),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1452,Z2896,(R (R Z4852 u42 42) u96 96)⟩,⟨⟨(R (R (R Z482 u14 14) u26 26) u42 42),Z6715,(R (R (R Z482 u14 14) u26 26) u42 42),(R (R (R Z482 u14 14) u26 26) u42 42)⟩,Z1923,(R u108 Z3117 108),(R (R Z5055 u62 62) u76 76)⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z6980,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,(R Z2343 u110 110),Z3412,(R Z5246 u62 62)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R (R Z5752 u62 62) u96 96),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R u90 Z1264 90),(R (R Z7530 u24 24) u88 88),(R u90 Z1264 90),(R u90 Z1264 90)⟩,(R u113 Z2731 113),Z3847⟩,⟨⟨Z294,(R (R Z6398 u24 24) u88 88),Z294,Z294⟩,(R Z1631 u24 24),(R u113 Z2947 113),(R (R Z4918 u14 14) u76 76)⟩,⟨⟨(R u79 Z555 79),(R (R Z6793 u24 24) u88 88),(R u79 Z555 79),(R u79 Z555 79)⟩,Z2006,(R (R Z3227 u94 94) u110 110),(R (R Z5081 u14 14) u42 42)⟩,⟨⟨Z950,(R (R Z7085 u24 24) u88 88),Z950,Z950⟩,(R u113 Z2531 113),Z3542,Z5319⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6026,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1343,(R Z7590 u40 40),Z1343,Z1343⟩,Z2790,(R Z4212 u96 96)⟩,⟨⟨(R u79 Z343 79),Z6482,(R u79 Z343 79),(R u79 Z343 79)⟩,(R u100 Z1796 100),(R u90 Z3001 90),(R (R Z4945 u42 42) u76 76)⟩,⟨⟨(R u79 Z660 79),Z6847,(R u79 Z660 79),(R u79 Z660 79)⟩,Z2125,(R u127 Z3259 127),(R Z5135 u14 14)⟩,⟨⟨Z990,(R (R Z7311 u24 24) u88 88),Z990,Z990⟩,(R u113 Z2573 113),Z3619,(R Z5371 u96 96)⟩⟩,⟨⟨⟨Z153,Z6122,Z153,Z153⟩,⟨Z1399,(R Z7801 u40 40),Z1399,Z1399⟩,(R u127 Z2840 127),(R Z4756 u14 14)⟩,⟨⟨(R Z403 u88 88),Z6598,(R Z403 u88 88),(R Z403 u88 88)⟩,(R u108 (R u100 Z1855 100) 108),(R u127 Z3056 127),(R (R Z4990 u62 62) u76 76)⟩,⟨⟨(R u79 Z746 79),Z6929,(R u79 Z746 79),(R u79 Z746 79)⟩,(R (R Z2214 u44 44) u47 47),Z3318,(R (R Z5192 u14 14) u62 62)⟩,⟨⟨Z1059,Z7477,Z1059,Z1059⟩,(R u113 Z2635 113),Z3697,(R Z5481 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z5686 u62 62),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z1153 u24 24),(R Z1153 u24 24)⟩,(R u100 Z2687 100),Z3794⟩,⟨⟨(R u65 Z238 65),(R (R Z6364 u24 24) u88 88),(R u65 Z238 65),(R u65 Z238 65)⟩,(R Z1496 u94 94),(R Z2907 u88 88),(R (R Z4858 u62 62) u96 96)⟩,⟨⟨(R u90 Z491 90),Z6725,(R u90 Z491 90),(R u90 Z491 90)⟩,(R u46 (R u38 Z1932 38) 46),(R u127 Z3153 127),(R Z5060 u14 14)⟩,⟨⟨(R u90 (R u82 Z901 82) 90),Z7007,(R u90 (R u82 Z901 82) 90),(R u90 (R u82 Z901 82) 90)⟩,(R u127 (R u79 Z2443 79) 127),Z3420,(R Z5260 u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5868 u45 45) u62 62),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1277,(R (R Z7537 u24 24) u88 88),Z1277,Z1277⟩,(R u113 Z2739 113),Z3860⟩,⟨⟨(R Z298 u102 102),Z6418,(R Z298 u102 102),(R Z298 u102 102)⟩,(R u49 (R u1 Z1679 1) 49),(R u113 Z2956 113),(R Z4922 u76 76)⟩,⟨⟨Z576,(R (R Z6798 u24 24) u88 88),Z576,Z576⟩,Z2028,(R u63 Z3241 63),(R (R Z5091 u14 14) u96 96)⟩,⟨⟨Z960,(R (R Z7093 u24 24) u88 88),Z960,Z960⟩,(R u113 (R Z2540 u81 81) 113),Z3560,Z5340⟩⟩,⟨⟨⟨(R u1 Z92 1),Z6052,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1371,Z7644,Z1371,Z1371⟩,(R Z2800 u102 102),(R (R Z4656 u42 42) u45 45)⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z6522 u94 94),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,(R u100 Z1800 100),(R u90 Z3006 90),(R Z4954 u76 76)⟩,⟨⟨(R Z718 u94 94),Z6881,(R Z718 u94 94),(R Z718 u94 94)⟩,Z2134,Z3264,(R (R (R Z5141 u14 14) u42 42) u96 96)⟩,⟨⟨Z1006,(R (R Z7319 u24 24) u88 88),Z1006,Z1006⟩,(R u113 (R u82 Z2577 82) 113),Z3637,(R Z5401 u42 42)⟩⟩,⟨⟨⟨Z173,Z6164,Z173,Z173⟩,Z1403,(R u127 Z2849 127),(R Z4773 u96 96)⟩,⟨⟨(R u1 Z415 1),(R Z6630 u40 40),(R u1 Z415 1),(R u1 Z415 1)⟩,(R u108 (R u100 Z1859 100) 108),(R u127 Z3063 127),(R (R Z5001 u62 62) u76 76)⟩,⟨⟨(R u79 Z750 79),(R (R Z6949 u24 24) u88 88),(R u79 Z750 79),(R u79 Z750 79)⟩,(R u108 Z2223 108),Z3324,Z5200⟩,⟨⟨(R Z1071 u81 81),(R (R Z7491 u24 24) u88 88),(R Z1071 u81 81),(R Z1071 u81 81)⟩,Z2652,Z3706,(R (R Z5493 u42 42) u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5730 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1176 u88 88),(R (R (R Z7519 u24 24) u88 88) u94 94),(R Z1176 u88 88),(R Z1176 u88 88)⟩,(R u100 Z2692 100),Z3823⟩,⟨⟨(R u38 Z263 38),(R (R (R Z6374 u24 24) u40 40) u88 88),(R u38 Z263 38),(R u38 Z263 38)⟩,(R (R (R Z1525 u14 14) u26 26) u62 62),(R Z2911 u88 88),(R (R Z4904 u14 14) u76 76)⟩,⟨⟨Z503,(R (R Z6734 u24 24) u88 88),Z503,Z503⟩,(R u46 (R u38 Z1942 38) 46),(R u127 Z3164 127),(R (R Z5066 u14 14) u42 42)⟩,⟨⟨(R u90 (R u82 Z908 82) 90),Z7024,(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,(R u49 Z2509 49),Z3505,(R (R Z5267 u62 62) u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5974 u24 24) u88 88),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 (R u82 Z1322 82) 90),(R (R (R Z7546 u24 24) u40 40) u88 88),(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,Z2750,Z3868⟩,⟨⟨(R u15 Z309 15),(R Z6450 u94 94),(R u15 Z309 15),(R u15 Z309 15)⟩,(R u113 (R u65 Z1705 65) 113),(R (R Z2987 u26 26) u62 62),(R Z4934 u76 76)⟩,⟨⟨(R u79 Z645 79),(R (R Z6805 u24 24) u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,Z2066,(R u127 Z3251 127),(R (R Z5101 u14 14) u62 62)⟩,⟨⟨(R Z965 u81 81),Z7129,(R Z965 u81 81),(R Z965 u81 81)⟩,(R u49 Z2544 49),Z3581,(R Z5351 u62 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6074 u40 40),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1382,Z7665,Z1382,Z1382⟩,(R Z2804 u102 102),(R Z4735 u76 76)⟩,⟨⟨Z380,(R Z6544 u40 40),Z380,Z380⟩,(R u108 (R u100 Z1846 100) 108),(R u90 Z3010 90),(R Z4964 u76 76)⟩,⟨⟨(R (R Z722 u94 94) u110 110),Z6888,(R (R Z722 u94 94) u110 110),(R (R Z722 u94 94) u110 110)⟩,(R u108 Z2166 108),(R u63 (R u48 Z3272 48) 63),(R (R (R Z5147 u14 14) u62 62) u96 96)⟩,⟨⟨(R Z1021 u88 88),(R (R Z7401 u24 24) u88 88),(R Z1021 u88 88),(R Z1021 u88 88)⟩,(R u49 Z2610 49),Z3644,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R u100 Z180 100),(R (R Z6294 u24 24) u88 88),(R u100 Z180 100),(R u100 Z180 100)⟩,Z1413,Z2859,(R Z4792 u42 42)⟩,⟨⟨(R u65 Z440 65),(R Z6650 u40 40),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u108 (R u100 Z1864 100) 108),(R Z3094 u44 44),(R (R Z5010 u76 76) u96 96)⟩,⟨⟨Z758,(R (R Z6956 u24 24) u88 88),Z758,Z758⟩,(R u108 (R u100 Z2270 100) 108),Z3352,(R Z5211 u96 96)⟩,⟨⟨Z1076,(R (R Z7499 u24 24) u88 88),Z1076,Z1076⟩,(R Z2670 u36 36),Z3758,(R Z5597 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5736 u42 42) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1247,(R (R Z7523 u24 24) u88 88),Z1247,Z1247⟩,(R u49 Z2706 49),Z3831⟩,⟨⟨Z284,(R (R Z6390 u24 24) u88 88),Z284,Z284⟩,(R u127 (R u79 Z1595 79) 127),(R u49 Z2932 49),(R (R Z4909 u14 14) u76 76)⟩,⟨⟨(R u15 Z518 15),Z6783,(R u15 Z518 15),(R u15 Z518 15)⟩,Z1977,Z3214,(R Z5071 u14 14)⟩,⟨⟨Z940,Z7074,Z940,Z940⟩,(R u113 Z2525 113),Z3521,Z5310⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5990,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 (R u82 Z1329 82) 90),(R (R Z7555 u24 24) u88 88),(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,(R Z2775 u62 62),(R (R Z4080 u76 76) u96 96)⟩,⟨⟨(R u79 Z334 79),Z6462,(R u79 Z334 79),(R u79 Z334 79)⟩,(R Z1763 u102 102),Z2992,(R Z4939 u76 76)⟩,⟨⟨(R u79 Z656 79),Z6817,(R u79 Z656 79),(R u79 Z656 79)⟩,(R Z2107 u42 42),(R u127 Z3255 127),(R Z5125 u14 14)⟩,⟨⟨Z970,(R (R Z7307 u24 24) u88 88),Z970,Z970⟩,(R u113 Z2568 113),Z3614,(R Z5365 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6110,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1390,(R Z7752 u40 40),Z1390,Z1390⟩,(R u63 Z2815 63),(R Z4749 u76 76)⟩,⟨⟨Z394,Z6568,Z394,Z394⟩,(R u100 Z1851 100),(R u63 Z3025 63),(R Z4983 u76 76)⟩,⟨⟨(R u79 Z742 79),(R Z6894 u40 40),(R u79 Z742 79),(R u79 Z742 79)⟩,Z2182,(R u127 Z3292 127),(R (R Z5176 u14 14) u42 42)⟩,⟨⟨Z1046,(R (R Z7409 u24 24) u88 88),Z1046,Z1046⟩,(R u113 Z2624 113),Z3672,Z5452⟩⟩,⟨⟨⟨(R u1 Z213 1),Z6312,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u90 Z1424 90),(R (R Z2884 u24 24) u40 40),(R Z4827 u96 96)⟩,⟨⟨(R u65 Z449 65),Z6702,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1918 u102 102),(R u108 Z3109 108),(R (R Z5040 u42 42) u76 76)⟩,⟨⟨(R u15 Z766 15),Z6972,(R u15 Z766 15),(R u15 Z766 15)⟩,Z2338,Z3392,(R Z5221 u62 62)⟩,⟨⟨Z1096,(R (R Z7503 u24 24) u88 88),Z1096,Z1096⟩,Z2678,Z3762,(R Z5606 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5646 u45 45) u62 62),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u82 Z1121 82),(R (R Z7510 u24 24) u88 88),(R u82 Z1121 82),(R u82 Z1121 82)⟩,(R u100 Z2683 100),Z3773⟩,⟨⟨(R u65 Z232 65),(R (R Z6354 u24 24) u88 88),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1493,Z2897,(R Z4853 u96 96)⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z6717 u24 24) u88 88),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,(R u46 (R u38 Z1929 38) 46),Z3119,(R (R Z5056 u62 62) u76 76)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z6993,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,(R Z2344 u110 110),Z3413,(R Z5247 u96 96)⟩⟩,⟨⟨⟨Z35,(R (R Z5845 u42 42) u45 45),Z35,Z35⟩,⟨(R u90 Z1265 90),(R (R (R Z7532 u24 24) u40 40) u88 88),(R u90 Z1265 90),(R u90 Z1265 90)⟩,(R u113 Z2732 113),Z3848⟩,⟨⟨(R Z295 u102 102),Z6410,(R Z295 u102 102),(R Z295 u102 102)⟩,(R u49 (R u1 Z1669 1) 49),(R u113 Z2952 113),(R (R Z4919 u14 14) u76 76)⟩,⟨⟨(R u79 Z556 79),(R (R Z6794 u24 24) u88 88),(R u79 Z556 79),(R u79 Z556 79)⟩,Z2007,(R (R Z3228 u94 94) u110 110),(R Z5085 u14 14)⟩,⟨⟨Z951,(R (R Z7087 u24 24) u88 88),Z951,Z951⟩,(R u113 Z2532 113),Z3553,(R Z5320 u42 42)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z6044,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1366,(R Z7612 u40 40),Z1366,Z1366⟩,Z2792,Z4248⟩,⟨⟨(R u79 Z344 79),Z6490,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u100 Z1797 100),Z3002,(R Z4950 u76 76)⟩,⟨⟨Z669,Z6862,Z669,Z669⟩,Z2130,(R u127 Z3260 127),(R Z5136 u14 14)⟩,⟨⟨(R u82 Z998 82),(R (R (R Z7313 u24 24) u40 40) u88 88),(R u82 Z998 82),(R u82 Z998 82)⟩,(R u113 (R u82 Z2574 82) 113),Z3620,(R (R Z5372 u62 62) u96 96)⟩⟩,⟨⟨⟨Z158,Z6130,Z158,Z158⟩,⟨Z1400,Z7840,Z1400,Z1400⟩,(R u127 Z2841 127),(R (R Z4761 u14 14) u42 42)⟩,⟨⟨(R Z404 u88 88),(R Z6602 u40 40),(R Z404 u88 88),(R Z404 u88 88)⟩,(R u100 Z1856 100),(R u127 Z3057 127),(R (R Z4991 u76 76) u96 96)⟩,⟨⟨(R u79 Z747 79),(R (R Z6932 u24 24) u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,(R u108 Z2217 108),Z3320,Z5193⟩,⟨⟨Z1063,Z7486,Z1063,Z1063⟩,(R u113 Z2636 113),Z3699,(R Z5488 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5688 u42 42) u45 45),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1154 u24 24),(R (R (R Z7514 u24 24) u88 88) u94 94),(R Z1154 u24 24),(R Z1154 u24 24)⟩,Z2688,Z3799⟩,⟨⟨(R u65 Z239 65),(R (R Z6366 u24 24) u88 88),(R u65 Z239 65),(R u65 Z239 65)⟩,(R Z1497 u94 94),(R Z2908 u88 88),(R Z4887 u42 42)⟩,⟨⟨Z492,Z6728,Z492,Z492⟩,(R u46 (R u38 Z1933 38) 46),(R u127 Z3154 127),(R Z5061 u14 14)⟩,⟨⟨(R u90 (R u82 Z904 82) 90),(R Z7009 u40 40),(R u90 (R u82 Z904 82) 90),(R u90 (R u82 Z904 82) 90)⟩,(R u127 (R u79 Z2446 79) 127),Z3434,(R (R Z5261 u42 42) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5872 u62 62),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1287 u81 81),(R (R (R Z7539 u24 24) u40 40) u88 88),(R Z1287 u81 81),(R Z1287 u81 81)⟩,(R u113 Z2743 113),Z3861⟩,⟨⟨(R Z299 u102 102),Z6426,(R Z299 u102 102),(R Z299 u102 102)⟩,(R u113 (R u65 Z1695 65) 113),(R u113 Z2958 113),(R Z4924 u76 76)⟩,⟨⟨Z579,(R (R (R Z6799 u24 24) u40 40) u88 88),Z579,Z579⟩,Z2029,(R u127 Z3248 127),(R Z5094 u14 14)⟩,⟨⟨Z961,(R (R Z7094 u24 24) u88 88),Z961,Z961⟩,Z2541,Z3561,(R Z5341 u96 96)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6056,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1375,(R Z7645 u40 40),Z1375,Z1375⟩,Z2801,(R (R Z4708 u45 45) u62 62)⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z6530 u94 94),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,(R u100 Z1801 100),(R u90 Z3007 90),(R (R Z4955 u76 76) u96 96)⟩,⟨⟨(R Z719 u110 110),Z6883,(R Z719 u110 110),(R Z719 u110 110)⟩,Z2135,(R u63 Z3269 63),(R (R Z5142 u14 14) u96 96)⟩,⟨⟨(R u82 Z1010 82),(R (R Z7398 u24 24) u88 88),(R u82 Z1010 82),(R u82 Z1010 82)⟩,Z2594,Z3639,(R (R Z5402 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u100 Z174 100),Z6166,(R u100 Z174 100),(R u100 Z174 100)⟩,Z1404,(R u127 Z2850 127),Z4782⟩,⟨⟨(R u1 Z426 1),(R Z6632 u40 40),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u108 (R u100 Z1861 100) 108),Z3068,(R (R Z5004 u76 76) u96 96)⟩,⟨⟨(R u79 Z751 79),(R (R Z6950 u24 24) u88 88),(R u79 Z751 79),(R u79 Z751 79)⟩,(R u108 Z2224 108),Z3325,(R Z5201 u42 42)⟩,⟨⟨(R Z1072 u81 81),(R (R (R Z7494 u24 24) u40 40) u88 88),(R Z1072 u81 81),(R Z1072 u81 81)⟩,Z2654,Z3716,(R Z5508 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5731 u62 62) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1177 u88 88),(R (R (R Z7520 u24 24) u88 88) u94 94),(R Z1177 u88 88),(R Z1177 u88 88)⟩,(R u100 Z2693 100),Z3826⟩,⟨⟨Z275,(R (R (R Z6376 u24 24) u40 40) u88 88),Z275,Z275⟩,(R u63 (R u15 Z1563 15) 63),Z2912,(R (R Z4905 u14 14) u76 76)⟩,⟨⟨(R u90 Z504 90),Z6746,(R u90 Z504 90),(R u90 Z504 90)⟩,(R u38 Z1943 38),(R u127 Z3165 127),(R Z5067 u14 14)⟩,⟨⟨(R u82 (R Z913 u81 81) 82),(R (R Z7054 u24 24) u88 88),(R u82 (R Z913 u81 81) 82),(R u82 (R Z913 u81 81) 82)⟩,(R u49 Z2511 49),Z3506,(R Z5296 u42 42)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5978,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 (R u82 Z1323 82) 90),(R (R (R Z7549 u24 24) u40 40) u88 88),(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,Z2753,Z3875⟩,⟨⟨(R u15 Z320 15),Z6454,(R u15 Z320 15),(R u15 Z320 15)⟩,Z1712,(R (R Z2989 u26 26) u42 42),(R Z4935 u76 76)⟩,⟨⟨(R u79 Z646 79),(R Z6811 u40 40),(R u79 Z646 79),(R u79 Z646 79)⟩,(R u100 Z2075 100),(R u127 Z3252 127),(R Z5115 u14 14)⟩,⟨⟨(R Z966 u81 81),Z7135,(R Z966 u81 81),(R Z966 u81 81)⟩,(R u49 Z2546 49),Z3587,(R Z5352 u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z6076 u40 40),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1387,Z7685,Z1387,Z1387⟩,(R Z2805 u102 102),(R Z4738 u76 76)⟩,⟨⟨Z383,Z6558,Z383,Z383⟩,(R u100 Z1847 100),(R u90 Z3011 90),(R (R Z4965 u62 62) u76 76)⟩,⟨⟨(R (R Z723 u94 94) u110 110),Z6891,(R (R Z723 u94 94) u110 110),(R (R Z723 u94 94) u110 110)⟩,(R u108 Z2176 108),(R u63 Z3273 63),(R (R Z5172 u14 14) u42 42)⟩,⟨⟨Z1023,(R (R Z7403 u24 24) u88 88),Z1023,Z1023⟩,(R u113 Z2621 113),Z3647,(R Z5436 u42 42)⟩⟩,⟨⟨⟨(R u100 Z183 100),Z6298,(R u100 Z183 100),(R u100 Z183 100)⟩,Z1414,(R Z2880 u40 40),Z4797⟩,⟨⟨(R u65 Z441 65),(R Z6652 u40 40),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u100 Z1867 100),(R Z3096 u44 44),(R (R (R Z5011 u62 62) u76 76) u96 96)⟩,⟨⟨(R u15 Z763 15),(R (R Z6957 u24 24) u88 88),(R u15 Z763 15),(R u15 Z763 15)⟩,(R u108 (R u100 Z2276 100) 108),Z3355,Z5214⟩,⟨⟨Z1084,(R (R Z7500 u24 24) u88 88),Z1084,Z1084⟩,(R Z2671 u36 36),Z3759,(R Z5600 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5737 u42 42) u62 62) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1259 u26 26),(R (R (R Z7524 u24 24) u40 40) u88 88),(R Z1259 u26 26),(R Z1259 u26 26)⟩,(R u49 Z2707 49),Z3832⟩,⟨⟨Z285,(R (R Z6392 u24 24) u88 88),Z285,Z285⟩,(R u127 (R u79 Z1598 79) 127),(R u113 Z2940 113),(R (R (R Z4910 u14 14) u76 76) u96 96)⟩,⟨⟨(R u15 Z519 15),(R Z6786 u40 40),(R u15 Z519 15),(R u15 Z519 15)⟩,Z1989,(R Z3224 u110 110),(R (R Z5072 u14 14) u62 62)⟩,⟨⟨Z941,(R (R Z7082 u24 24) u88 88),Z941,Z941⟩,(R u113 Z2526 113),Z3525,(R Z5311 u62 62)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),(R Z6002 u40 40),(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u90 (R u82 Z1334 82) 90),(R (R Z7564 u24 24) u88 88),(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,Z2781,(R Z4116 u76 76)⟩,⟨⟨(R u79 Z335 79),Z6464,(R u79 Z335 79),(R u79 Z335 79)⟩,Z1765,(R u90 Z2995 90),(R Z4940 u76 76)⟩,⟨⟨(R u79 Z657 79),(R Z6837 u94 94),(R u79 Z657 79),(R u79 Z657 79)⟩,(R (R Z2108 u42 42) u45 45),(R u127 Z3256 127),(R (R Z5126 u14 14) u62 62)⟩,⟨⟨Z978,(R (R Z7308 u24 24) u88 88),Z978,Z978⟩,(R u113 Z2569 113),Z3616,(R (R Z5366 u42 42) u96 96)⟩⟩,⟨⟨⟨Z139,(R (R Z6114 u24 24) u88 88),Z139,Z139⟩,⟨Z1392,Z7766,Z1392,Z1392⟩,(R u63 Z2826 63),(R (R Z4750 u62 62) u76 76)⟩,⟨⟨(R Z400 u88 88),(R Z6574 u40 40),(R Z400 u88 88),(R Z400 u88 88)⟩,(R u108 (R u100 Z1852 100) 108),(R u127 Z3045 127),(R (R Z4984 u42 42) u76 76)⟩,⟨⟨(R u79 Z743 79),Z6898,(R u79 Z743 79),(R u79 Z743 79)⟩,(R Z2187 u110 110),(R u127 Z3295 127),(R (R (R Z5177 u14 14) u42 42) u62 62)⟩,⟨⟨Z1048,(R (R Z7410 u24 24) u88 88),Z1048,Z1048⟩,(R u113 Z2632 113),Z3680,(R (R Z5457 u42 42) u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6338,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u90 Z1435 90),(R (R Z2885 u24 24) u40 40),(R Z4831 u42 42)⟩,⟨⟨(R u65 Z450 65),Z6706,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1919 u102 102),(R u108 Z3111 108),(R (R (R Z5041 u42 42) u62 62) u76 76)⟩,⟨⟨(R u48 (R u15 Z767 15) 48),Z6974,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,Z2339,Z3395,Z5235⟩,⟨⟨(R (R Z1102 u18 18) u24 24),(R (R Z7504 u24 24) u88 88),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,(R u100 Z2679 100),Z3763,(R (R Z5607 u62 62) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5650,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z7511 u24 24) u88 88),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u100 Z2685 100),Z3774⟩,⟨⟨(R u65 Z233 65),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1494 u94 94),Z2899,(R Z4856 u96 96)⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z6719,(R (R (R Z484 u14 14) u26 26) u42 42),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,(R u38 Z1930 38),(R u127 Z3151 127),(R Z5057 u14 14)⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6994 u40 40),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,(R Z2345 u110 110),Z3417,(R Z5251 u42 42)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5846 u42 42) u45 45) u62 62),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z1268 90),(R (R Z7533 u24 24) u88 88),(R u90 Z1268 90),(R u90 Z1268 90)⟩,(R u113 Z2733 113),Z3854⟩,⟨⟨(R Z296 u102 102),Z6412,(R Z296 u102 102),(R Z296 u102 102)⟩,(R u49 (R u1 Z1675 1) 49),(R u113 Z2953 113),(R (R (R Z4920 u14 14) u62 62) u76 76)⟩,⟨⟨(R u79 Z557 79),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u79 Z557 79),(R u79 Z557 79)⟩,Z2024,(R (R Z3229 u94 94) u110 110),(R Z5086 u14 14)⟩,⟨⟨Z952,(R (R (R Z7088 u24 24) u40 40) u88 88),Z952,Z952⟩,(R u113 Z2534 113),Z3555,Z5325⟩⟩,⟨⟨⟨Z88,(R (R Z6046 u24 24) u88 88),Z88,Z88⟩,⟨Z1369,(R Z7616 u40 40),Z1369,Z1369⟩,Z2794,(R Z4311 u62 62)⟩,⟨⟨(R u79 Z346 79),(R Z6494 u94 94),(R u79 Z346 79),(R u79 Z346 79)⟩,(R u100 Z1798 100),Z3003,(R (R Z4951 u62 62) u76 76)⟩,⟨⟨Z702,(R Z6867 u40 40),Z702,Z702⟩,Z2131,(R u127 Z3261 127),(R (R Z5137 u14 14) u62 62)⟩,⟨⟨(R u82 Z999 82),(R (R Z7317 u24 24) u88 88),(R u82 Z999 82),(R u82 Z999 82)⟩,(R u113 Z2575 113),Z3632,Z5395⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z6142 u40 40),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1401,Z7852,Z1401,Z1401⟩,(R u127 Z2846 127),(R (R Z4767 u14 14) u62 62)⟩,⟨⟨(R Z405 u88 88),(R Z6604 u40 40),(R Z405 u88 88),(R Z405 u88 88)⟩,(R u100 Z1857 100),(R u127 Z3061 127),(R (R Z4995 u42 42) u76 76)⟩,⟨⟨(R u79 Z748 79),(R (R Z6947 u24 24) u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,(R u108 Z2218 108),Z3322,Z5195⟩,⟨⟨Z1064,(R (R Z7489 u24 24) u88 88),Z1064,Z1064⟩,Z2645,Z3703,(R Z5491 u42 42)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5707 u62 62),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1155,(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),Z1155,Z1155⟩,(R u100 Z2690 100),Z3800⟩,⟨⟨Z244,(R (R Z6370 u24 24) u88 88),Z244,Z244⟩,Z1499,(R Z2909 u88 88),(R (R Z4897 u45 45) u62 62)⟩,⟨⟨(R u90 Z495 90),Z6729,(R u90 Z495 90),(R u90 Z495 90)⟩,(R u38 Z1934 38),(R u127 Z3162 127),(R (R Z5062 u14 14) u96 96)⟩,⟨⟨(R u90 (R u82 Z905 82) 90),Z7014,(R u90 (R u82 Z905 82) 90),(R u90 (R u82 Z905 82) 90)⟩,(R u127 (R u79 Z2447 79) 127),Z3498,(R Z5265 u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5958,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R (R Z7543 u24 24) u88 88),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,(R u113 Z2744 113),Z3864⟩,⟨⟨Z300,Z6438,Z300,Z300⟩,(R u113 (R u65 Z1701 65) 113),Z2961,(R (R Z4926 u76 76) u96 96)⟩,⟨⟨(R Z588 u44 44),(R (R Z6803 u24 24) u88 88),(R Z588 u44 44),(R Z588 u44 44)⟩,(R u100 Z2062 100),(R u127 Z3249 127),(R (R Z5095 u14 14) u42 42)⟩,⟨⟨Z963,Z7097,Z963,Z963⟩,(R u49 Z2542 49),Z3575,(R Z5345 u42 42)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z6060 u94 94),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1376,Z7649,Z1376,Z1376⟩,(R Z2802 u102 102),(R (R Z4733 u14 14) u76 76)⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z6534,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,Z1817,Z3008,(R (R Z4959 u42 42) u76 76)⟩,⟨⟨(R (R Z720 u94 94) u110 110),Z6886,(R (R Z720 u94 94) u110 110),(R (R Z720 u94 94) u110 110)⟩,(R u108 Z2164 108),(R u63 (R u48 Z3270 48) 63),(R (R Z5145 u14 14) u96 96)⟩,⟨⟨(R u82 Z1011 82),(R (R Z7399 u24 24) u88 88),(R u82 Z1011 82),(R u82 Z1011 82)⟩,(R u49 Z2597 49),Z3641,(R Z5416 u62 62)⟩⟩,⟨⟨⟨(R u100 Z177 100),(R (R Z6238 u24 24) u88 88),(R u100 Z177 100),(R u100 Z177 100)⟩,Z1411,(R u127 Z2852 127),(R Z4783 u62 62)⟩,⟨⟨(R u65 Z434 65),(R Z6642 u40 40),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u108 (R u100 Z1862 100) 108),Z3071,(R (R (R Z5005 u42 42) u76 76) u96 96)⟩,⟨⟨(R u79 Z754 79),(R (R Z6951 u24 24) u88 88),(R u79 Z754 79),(R u79 Z754 79)⟩,(R u108 Z2225 108),Z3328,Z5206⟩,⟨⟨(R Z1074 u81 81),(R (R Z7495 u24 24) u88 88),(R Z1074 u81 81),(R Z1074 u81 81)⟩,Z2658,Z3719,(R Z5587 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5732 u42 42) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1179 u88 88),(R (R (R Z7521 u24 24) u88 88) u94 94),(R Z1179 u88 88),(R Z1179 u88 88)⟩,Z2695,Z3829⟩,⟨⟨Z276,(R (R Z6378 u24 24) u88 88),Z276,Z276⟩,(R u63 (R u15 Z1572 15) 63),(R u49 Z2920 49),(R (R Z4906 u14 14) u76 76)⟩,⟨⟨(R Z507 u76 76),(R (R Z6765 u24 24) u88 88),(R Z507 u76 76),(R Z507 u76 76)⟩,(R u46 (R u38 Z1944 38) 46),(R u127 Z3166 127),(R (R Z5068 u14 14) u45 45)⟩,⟨⟨Z917,(R (R Z7068 u24 24) u88 88),Z917,Z917⟩,(R u49 Z2515 49),Z3517,(R (R Z5297 u42 42) u62 62)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5982,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u90 Z1324 90),(R (R (R Z7550 u24 24) u40 40) u88 88),(R u90 Z1324 90),(R u90 Z1324 90)⟩,(R u38 Z2756 38),Z3881⟩,⟨⟨(R u79 Z328 79),Z6456,(R u79 Z328 79),(R u79 Z328 79)⟩,(R (R Z1736 u36 36) u42 42),(R (R (R Z2990 u26 26) u42 42) u62 62),(R (R Z4936 u62 62) u76 76)⟩,⟨⟨(R u79 Z647 79),Z6812,(R u79 Z647 79),(R u79 Z647 79)⟩,(R (R Z2080 u102 102) u112 112),(R u127 Z3253 127),(R (R Z5116 u14 14) u96 96)⟩,⟨⟨(R Z967 u81 81),Z7150,(R Z967 u81 81),(R Z967 u81 81)⟩,(R u49 Z2547 49),Z3598,Z5360⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6096,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1388,(R Z7741 u40 40),Z1388,Z1388⟩,Z2806,(R (R Z4740 u76 76) u96 96)⟩,⟨⟨Z390,Z6564,Z390,Z390⟩,(R u108 (R u100 Z1849 100) 108),Z3012,(R Z4979 u76 76)⟩,⟨⟨(R u15 Z728 15),Z6892,(R u15 Z728 15),(R u15 Z728 15)⟩,(R u108 Z2177 108),(R u63 (R u48 Z3274 48) 63),(R (R (R Z5173 u14 14) u42 42) u45 45)⟩,⟨⟨Z1027,(R (R (R Z7404 u24 24) u40 40) u88 88),Z1027,Z1027⟩,(R u113 Z2622 113),Z3649,Z5441⟩⟩,⟨⟨⟨(R u100 Z186 100),Z6302,(R u100 Z186 100),(R u100 Z186 100)⟩,(R Z1418 u26 26),(R (R Z2882 u24 24) u40 40),(R Z4806 u42 42)⟩,⟨⟨(R u65 Z446 65),Z6668,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1871,(R u108 Z3100 108),(R Z5034 u76 76)⟩,⟨⟨(R u15 Z764 15),(R (R Z6958 u24 24) u88 88),(R u15 Z764 15),(R u15 Z764 15)⟩,(R u108 (R u100 Z2282 100) 108),Z3357,(R Z5215 u42 42)⟩,⟨⟨Z1085,(R (R (R Z7501 u24 24) u88 88) u94 94),Z1085,Z1085⟩,(R Z2672 u36 36),Z3760,(R (R Z5601 u42 42) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5750 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1260 u26 26),(R (R Z7528 u24 24) u88 88),(R Z1260 u26 26),(R Z1260 u26 26)⟩,(R u49 Z2719 49),Z3842⟩,⟨⟨Z287,(R (R Z6394 u24 24) u88 88),Z287,Z287⟩,(R u127 (R u79 Z1599 79) 127),(R u113 Z2943 113),(R (R (R Z4914 u14 14) u42 42) u76 76)⟩,⟨⟨(R u79 Z550 79),Z6791,(R u79 Z550 79),(R u79 Z550 79)⟩,(R (R Z2001 u40 40) u47 47),(R Z3225 u94 94),(R (R Z5077 u14 14) u96 96)⟩,⟨⟨Z948,(R (R Z7083 u24 24) u88 88),Z948,Z948⟩,(R u113 Z2527 113),Z3528,(R Z5312 u62 62)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6004 u40 40),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R u90 Z1337 90) u94 94),(R (R Z7565 u24 24) u88 88),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,Z2783,(R (R Z4172 u14 14) u45 45)⟩,⟨⟨(R u79 Z340 79),(R Z6466 u40 40),(R u79 Z340 79),(R u79 Z340 79)⟩,(R Z1788 u36 36),Z2997,(R (R Z4941 u76 76) u96 96)⟩,⟨⟨(R u79 Z658 79),Z6840,(R u79 Z658 79),(R u79 Z658 79)⟩,Z2115,(R u127 Z3257 127),(R Z5130 u14 14)⟩,⟨⟨Z979,(R (R (R Z7309 u24 24) u88 88) u94 94),Z979,Z979⟩,(R u113 (R u82 Z2571 82) 113),Z3617,(R (R Z5368 u45 45) u96 96)⟩⟩,⟨⟨⟨Z141,(R (R Z6116 u24 24) u88 88),Z141,Z141⟩,⟨Z1393,Z7767,Z1393,Z1393⟩,(R u127 Z2834 127),(R Z4751 u14 14)⟩,⟨⟨Z401,Z6590,Z401,Z401⟩,(R u108 (R u100 Z1853 100) 108),(R u127 Z3049 127),(R Z4988 u76 76)⟩,⟨⟨(R u79 Z744 79),Z6899,(R u79 Z744 79),(R u79 Z744 79)⟩,Z2189,(R (R Z3316 u96 96) u112 112),(R (R (R Z5186 u14 14) u45 45) u62 62)⟩,⟨⟨Z1052,Z7445,Z1052,Z1052⟩,(R u113 Z2633 113),Z3684,(R Z5462 u96 96)⟩⟩,⟨⟨⟨(R u65 Z225 65),Z6344,(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1445 u76 76) u96 96),Z2886,Z4836⟩,⟨⟨(R u65 Z452 65),Z6712,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1920 u102 102),(R u108 Z3113 108),(R (R (R Z5050 u45 45) u62 62) u76 76)⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R Z6975 u40 40),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,Z2341,Z3397,(R Z5236 u96 96)⟩,⟨⟨(R u82 Z1108 82),(R (R (R Z7505 u24 24) u40 40) u88 88),(R u82 Z1108 82),(R u82 Z1108 82)⟩,Z2680,Z3764,Z5630⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18271 ok18271)
