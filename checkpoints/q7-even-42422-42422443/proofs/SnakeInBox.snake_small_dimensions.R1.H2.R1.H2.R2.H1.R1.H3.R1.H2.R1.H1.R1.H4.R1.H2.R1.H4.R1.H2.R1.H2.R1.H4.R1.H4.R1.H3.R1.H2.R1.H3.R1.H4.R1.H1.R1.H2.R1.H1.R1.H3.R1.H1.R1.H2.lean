import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s35300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178789) (lf 8560136024794692288562) (lf 57349)) (node (lf 86322065875085) (lf 900803493190074392) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231151776) (lf 860280996711710732) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16040911015) (lf 7748299118475156291592) (lf 16040911015) (lf 16040911015))) (node (node (lf 9740205138888510980100) (lf 3490135) (lf 8117513251714218213436) (lf 9740205138888510980100)) (node (lf 160535408967684) (lf 819750793317351470) (lf 160535408967684) (lf 160535408967684)) (node (lf 58829979639883) (lf 1062930883168428052) (lf 58829979639883) (lf 58829979639883)) (node (lf 1974385) (lf 8707529812508821061644) (lf 1974385) (lf 1974385))) (node (node (lf 10035172900632860393480) (lf 1134996725959720976) (lf 1062977069904658536) (lf 10035172900632860393480)) (node (lf 11289920815357227335731) (lf 900819986669961270) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 981902380672499858) (lf 122609103093816) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1153058410315186392) (lf 8117333085738890510356) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5838659591) (lf 138551552344148) (lf 5838659591) (lf 5838659591)) (node (lf 94905178124558541550665754) (lf 138552290541646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725718556701) (lf 1004418179181199434) (lf 68725718556701) (lf 68725718556701)) (node (lf 2023647) (lf 8117414160427787976742) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1204363) (lf 3162419) (lf 1062947376379822130) (lf 1204363)) (node (lf 8117288054694580748428) (lf 9150449835259330035736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15369576645) (lf 909832137485139980) (lf 15369576645) (lf 15369576645)) (node (lf 15638257865) (lf 801715508247674888) (lf 15638257865) (lf 15638257865))) (node (node (lf 1812045835) (lf 3309929) (lf 891820486144081988) (lf 1812045835)) (node (lf 1908873) (lf 11677630510) (lf 1908873) (lf 1908873)) (node (lf 14832722117) (lf 118760074952742) (lf 14832722117) (lf 14832722117)) (node (lf 2105585) (lf 8560090967907697573900) (lf 2105585) (lf 2105585))) (node (node (lf 1187977) (lf 11678277678) (lf 1187977) (lf 1187977)) (node (lf 7852171315) (lf 9298059835337991585850) (lf 7852171315) (lf 7852171315)) (node (lf 12618104422856248672326) (lf 1004410481660166204) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16846315739) (lf 118757188370452) (lf 16846315739) (lf 16846315739))) (node (node (lf 84626873552489231146975240) (lf 1135043458626453624) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026805) (lf 138553095848026) (lf 35738222026805) (lf 35738222026805)) (node (lf 843877) (lf 1062964973599031378) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 7305712387385840779306) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 565253) (lf 3440961) (lf 990900775847247928) (lf 565253)) (node (lf 1319055) (lf 864776894657495068) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 1062926485121916940) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906726091) (lf 846751504521461768) (lf 15906726091) (lf 15906726091))) (node (node (lf 1140957195) (lf 3252619) (lf 972888583474593862) (lf 1140957195)) (node (lf 7315218445) (lf 12482723892) (lf 7315218445) (lf 7315218445)) (node (lf 1695823) (lf 891817740988891178) (lf 1695823) (lf 1695823)) (node (lf 112434676557187077582389332) (lf 8707709956493916209164) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013756563) (lf 878304194132918326) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 1135012667535818816) (lf 30239992635415) (lf 30239992635415)) (node (lf 136903762043081) (lf 945863686705791044) (lf 136903762043081) (lf 136903762043081)) (node (lf 114852565098911132447113276) (lf 8560172037099036901396) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 972861642219094152) (lf 7084369458605781860368) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4094074909) (lf 860278797419986952) (lf 4094074909) (lf 4094074909)) (node (lf 1892515) (lf 14496464991) (lf 1892515) (lf 1892515)) (node (lf 3326217) (lf 8560136020396645777450) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3162443) (lf 14496464952) (lf 10134560903)) (node (lf 4362346525) (lf 7896107269240841109532) (lf 4362346525) (lf 4362346525)) (node (lf 14564270279) (lf 1004410478975811604) (lf 14564270279) (lf 14564270279)) (node (lf 1135039063399416036) (lf 1062968268442927112) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723147) (lf 3383707) (lf 945866980207509578) (lf 5301723147)) (node (lf 131403384971431) (lf 119852807913524) (lf 131403384971431) (lf 131403384971431)) (node (lf 13893181585) (lf 1004413779524010034) (lf 13893181585) (lf 13893181585)) (node (lf 16577781975) (lf 945832895347048460) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371656237060) (lf 13087801408) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 66524279136309) (lf 117661166649416) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961242) (lf 909835982755938374) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1056863) (lf 8560280123490093989908) (lf 1056863) (lf 1056863))) (node (node (lf 14698111115) (lf 117657408552976) (lf 14698111115) (lf 14698111115)) (node (lf 516155) (lf 1004418174752014344) (lf 516155) (lf 516155)) (node (lf 827461) (lf 5460866824533992112136) (lf 827461) (lf 827461)) (node (lf 3424537) (lf 118758665257002) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 155655) (lf 3309861) (lf 972886383109128242) (lf 155655)) (node (lf 121506572230797) (lf 1080947480969248792) (lf 121506572230797) (lf 121506572230797)) (node (lf 614467) (lf 801717705861644300) (lf 614467) (lf 614467)) (node (lf 9076870068535266164902) (lf 666607519426314248) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 84122371432583) (lf 3490139) (lf 1062968271932588092) (lf 84122371432583)) (node (lf 1324087980348203014) (lf 11677368366) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 12175328513094792527882) (lf 860285396503117862) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1657395039200723048) (lf 765688906225369100) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1224996691971784712) (lf 13087473688) (lf 1044956067614490716) (lf 1224996691971784712)) (node (lf 133603213631667) (lf 12214501430) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 14967046200) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315186392) (lf 801722101290909716) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 12282175639) (lf 1080981571400237142) (lf 12282175639) (lf 12282175639)) (node (lf 138001394393267) (lf 1117012562409111636) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 1004423676739420234) (lf 16980353243) (lf 16980353243)) (node (lf 9445859000902036996286) (lf 882796794214907942) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1597587) (lf 3506487) (lf 1044938474622779448) (lf 1597587)) (node (lf 8117414157133615890572) (lf 113259898847256) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1630279) (lf 945832893937762316) (lf 1630279) (lf 1630279)) (node (lf 16712081641) (lf 945830694041878536) (lf 16712081641) (lf 16712081641))) (node (node (lf 5033385995) (lf 3342701) (lf 8117513256112264724548) (lf 5033385995)) (node (lf 32438747488267) (lf 138550143057966) (lf 32438747488267) (lf 32438747488267)) (node (lf 15906463885) (lf 1044940128051331110) (lf 15906463885) (lf 15906463885)) (node (lf 7718199347) (lf 891789696731381772) (lf 7718199347) (lf 7718199347))) (node (node (lf 1812111379) (lf 107214866432052) (lf 1812111379) (lf 1812111379)) (node (lf 64325524332597) (lf 119859250413626) (lf 64325524332597) (lf 64325524332597)) (node (lf 135804250415315) (lf 118760075132988) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846119099) (lf 81371645542420) (lf 16846119099) (lf 16846119099))) (node (node (lf 10330428900450345598984) (lf 83572547584016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 4094124085) (lf 122605479125012) (lf 4094124085) (lf 4094124085)) (node (lf 843843) (lf 115456506323026) (lf 843843) (lf 843843)) (node (lf 3195139) (lf 882798990016839722) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 118760812396600) (lf 10000375941)) (node (lf 1269903) (lf 1080949679992504348) (lf 1269903) (lf 1269903)) (node (lf 8486466154191170060422) (lf 122604942688268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 8707745983091911983112) (lf 15772246187) (lf 15772246187))) (node (node (lf 9731940491) (lf 3473785) (lf 8707809067571555745862) (lf 9731940491)) (node (lf 7315365901) (lf 963875879145439284) (lf 7315365901) (lf 7315365901)) (node (lf 13893198023) (lf 1004423674591936554) (lf 13893198023) (lf 13893198023)) (node (lf 112434676543674628493180980) (lf 972885281047347212) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1220629) (lf 12215148598) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 131954281152576) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 136354006221000) (lf 122610043617348) (lf 136354006221000) (lf 136354006221000)) (node (lf 141304224653501) (lf 891794097865015316) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3959660571) (lf 7379562399781945344016) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 1004400582565707784) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990819) (lf 1062972122370768988) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 972885283060613162) (lf 3375377) (lf 3375377)))) (node (node (node (lf 13355835527) (lf 3293515) (lf 1062977062656868408) (lf 13355835527)) (node (lf 10805813401) (lf 927827290783072284) (lf 10805813401) (lf 10805813401)) (node (lf 119310502125705) (lf 909808494965243924) (lf 119310502125705) (lf 119310502125705)) (node (lf 7584210991) (lf 990866692597579784) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3539327) (lf 1062960570519355466) (lf 9731956875)) (node (lf 1433745) (lf 14362001460) (lf 1433745) (lf 1433745)) (node (lf 16174882961) (lf 1004423675128807474) (lf 16174882961) (lf 16174882961)) (node (lf 2039929) (lf 118756651991052) (lf 2039929) (lf 2039929))) (node (node (lf 702645114753925252) (lf 1080973872671359048) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 35737953542169) (lf 136352864600136) (lf 35737953542169) (lf 35737953542169)) (node (lf 121510733439131) (lf 122610043633734) (lf 121510733439131) (lf 121510733439131)) (node (lf 909407) (lf 1044916485195890708) (lf 909407) (lf 909407))) (node (node (lf 51129237069837) (lf 702645108243398680) (lf 51129237069837) (lf 51129237069837)) (node (lf 1564859) (lf 990866691188293640) (lf 1564859) (lf 1564859)) (node (lf 129757943210180) (lf 7231754255613330292744) (lf 129757943210180) (lf 129757943210180)) (node (lf 3375389) (lf 1044928579823796266) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 972892980178993202) (lf 1138821)) (node (lf 121506840682645) (lf 7600878297068635340824) (lf 121506840682645) (lf 121506840682645)) (node (lf 1663171) (lf 860290892316508172) (lf 1663171) (lf 1663171)) (node (lf 66528037642313) (lf 765686707202113544) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 10268778629) (lf 3277149) (lf 990895279899902012) (lf 10268778629)) (node (lf 11745419399) (lf 7379562416274619760686) (lf 11745419399) (lf 11745419399)) (node (lf 15772278987) (lf 882810541465698342) (lf 15772278987) (lf 15772278987)) (node (lf 16175194349) (lf 7748398199865981878284) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956873) (lf 107212853379100) (lf 9731956873) (lf 9731956873)) (node (lf 1089973376620322978) (lf 138550679928886) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 46734814781461) (lf 127558314950712) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 7748434233061047418900) (lf 8389615707) (lf 8389615707))) (node (node (lf 12282159239) (lf 1080983770423492698) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 16912449620) (lf 138001260109995) (lf 138001260109995)) (node (lf 138553297944732) (lf 111058459811914) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034801) (lf 945847188998209574) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 945863679390810168) (lf 1409359877)) (node (lf 778273) (lf 1134990677303263256) (lf 778273) (lf 778273)) (node (lf 98530627489893313900199942) (lf 122610043158540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7315742795) (lf 1062924286098341896) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476770955) (lf 3441009) (lf 1044953873959944260) (lf 11476770955)) (node (lf 837765199679471754) (lf 100061195714612) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1941725) (lf 91267250511910) (lf 1941725) (lf 1941725)) (node (lf 16846315699) (lf 990868890009927692) (lf 16846315699) (lf 16846315699))) (node (node (lf 5570256915) (lf 117660831105076) (lf 5570256915) (lf 5570256915)) (node (lf 4094074901) (lf 109964048269376) (lf 4094074901) (lf 4094074901)) (node (lf 135804116164807) (lf 105015977869372) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366109) (lf 8117414150532183326740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 119307280507017) (lf 702640712344371216) (lf 119307280507017) (lf 119307280507017)) (node (lf 8389107771) (lf 122609103093823) (lf 8389107771) (lf 8389107771)) (node (lf 1892581) (lf 120960775348316) (lf 1892581) (lf 1892581)) (node (lf 3293443) (lf 118758664765482) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1105927) (lf 3260741) (lf 118761349333048) (lf 1105927)) (node (lf 1564823) (lf 102265050841116) (lf 1564823) (lf 1564823)) (node (lf 40136939708425) (lf 1004396185324437524) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389533805) (lf 8707754990291166740488) (lf 8389533805) (lf 8389533805))) (node (node (lf 10537246853) (lf 3219847) (lf 1062968272603676742) (lf 10537246853)) (node (lf 11142328850567594852366) (lf 1135012667535654964) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 13893165199) (lf 105014769909802) (lf 13893165199) (lf 13893165199)) (node (lf 7986798679) (lf 972886380558991372) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 864793393975787578) (lf 46731190542357) (lf 46731190542357)) (node (lf 135801968320663) (lf 9298276011418640646208) (lf 135801968320663) (lf 135801968320663)) (node (lf 1117012018962432152) (lf 1044942872669577284) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153060609606910140) (lf 8117513229723985657876) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 85232590957988797898440714) (lf 900799095949033488) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 105565801365660) (lf 1004406080123928584) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852597349) (lf 1062977068226936936) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 972886382572257322) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7305658333200028598407) (lf 3490127) (lf 972885284268572732) (lf 7305658333200028598407)) (node (lf 12953329817) (lf 1080949679992766492) (lf 12953329817) (lf 12953329817)) (node (lf 13490495625) (lf 118760074805268) (lf 13490495625) (lf 13490495625)) (node (lf 16175194343) (lf 6272559594774731063308) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706443) (lf 878301992559493136) (lf 8560280157574954451026) (lf 13892706443)) (node (lf 1974465) (lf 16643981364) (lf 1974465) (lf 1974465)) (node (lf 63228026216531) (lf 105015306780722) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306077753) (lf 8707908114877520871436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85772108734596) (lf 13826023502) (lf 85772108734596) (lf 85772108734596)) (node (lf 11511056563710617616408) (lf 963883575726997582) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 8191345281055680184474) (lf 1044943978019749958) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105583) (lf 972870989140803622) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 9297861658262689251352) (lf 51131384569877) (lf 51131384569877)) (node (lf 11806208975238779568160) (lf 1062954524547579912) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7047274567) (lf 8559919828922833928200) (lf 7047274567) (lf 7047274567)) (node (lf 3490077) (lf 891810587452309554) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1138823) (lf 3440943) (lf 118759202127922) (lf 1138823)) (node (lf 121506572181645) (lf 102264782405656) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953868501719538221060) (lf 1004410478438940684) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13282196226605860028488) (lf 8560054936911655288840) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 13490069641) (lf 3309923) (lf 972886384317087812) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 7896107279136445759534) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663173) (lf 1004411579695415334) (lf 1663173) (lf 1663173)) (node (lf 16175177961) (lf 8707628891700623392780) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 107214061076526) (lf 9731940489) (lf 9731940489)) (node (lf 3825639475) (lf 105565599039546) (lf 3825639475) (lf 3825639475)) (node (lf 64327672045589) (lf 12818743352) (lf 64327672045589) (lf 64327672045589)) (node (lf 16980599027) (lf 801722105317441556) (lf 16980599027) (lf 16980599027))) (node (node (lf 1253401) (lf 16644333688) (lf 1253401) (lf 1253401)) (node (lf 9224227824150620029082) (lf 119861129461846) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778319) (lf 122610043732050) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 8707854085975643488294) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 106501) (lf 3522875) (lf 1062957271447273528) (lf 106501)) (node (lf 778255) (lf 138548666662936) (lf 778255) (lf 778255)) (node (lf 118211393167559) (lf 1044940126306500620) (lf 118211393167559) (lf 118211393167559)) (node (lf 7181262891) (lf 972880882732335112) (lf 7181262891) (lf 7181262891))) (node (node (lf 11476885643) (lf 3539313) (lf 990899677946413124) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 1135007169977434164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14832672909) (lf 122606955462698) (lf 14832672909) (lf 14832672909)) (node (lf 68727597867093) (lf 7231970430594467725324) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013707411) (lf 1597492) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 9150512907644345892928) (lf 1499191) (lf 1499191)) (node (lf 8191327264458147414166) (lf 1004411581708681284) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419804) (lf 7305793440084505690132) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 119307817394313) (lf 900799095143563280) (lf 119307817394313) (lf 119307817394313)) (node (lf 68723839311925) (lf 630578720997998600) (lf 68723839311925) (lf 68723839311925)) (node (lf 1876131) (lf 129756869156972) (lf 1876131) (lf 1876131)) (node (lf 3211529) (lf 93466273447978) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3211591) (lf 115456506216504) (lf 4764803079)) (node (lf 8191210140627507527822) (lf 105563585773596) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 13490512069) (lf 122605479067668) (lf 13490512069) (lf 13490512069)) (node (lf 16980484331) (lf 8117513223126915891208) (lf 16980484331) (lf 16980484331))) (node (node (lf 1140973575) (lf 3441021) (lf 8707908146763358076998) (lf 1140973575)) (node (lf 16040452267) (lf 1135017065582231604) (lf 16040452267) (lf 16040452267)) (node (lf 1695945) (lf 860290894866645042) (lf 1695945) (lf 1695945)) (node (lf 16712130775) (lf 8560199054298754662412) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 927847087293972544) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1107989974220062870) (lf 13422461000) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 51133398278171) (lf 1062972120760156228) (lf 51133398278171) (lf 51133398278171)) (node (lf 1153060608667254972) (lf 990910675210174484) (lf 1153060608667254972) (lf 1153060608667254972))) (node (node (lf 14698127515) (lf 113259361976336) (lf 14698127515) (lf 14698127515)) (node (lf 138551150198940) (lf 891817738707189768) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693637) (lf 127558315049064) (lf 7315693637) (lf 7315693637)) (node (lf 3277077) (lf 909820591002435626) (lf 3277077) (lf 3277077)))) (node (node (node (lf 40133852209159) (lf 3277139) (lf 882808888842813500) (lf 40133852209159)) (node (lf 1400995) (lf 131951865233436) (lf 1400995) (lf 1400995)) (node (lf 15638143177) (lf 1004423673115541524) (lf 15638143177) (lf 15638143177)) (node (lf 16040911055) (lf 7748299120674179547148) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 981874338628845584) (lf 1044950570056351826) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 864791189650931766) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438020455122562727954) (lf 107764957872184) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13872528070710259417144) (lf 7748380189865518874644) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 3691192343) (lf 1597524) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 117661569302606) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810525) (lf 1062972120894373958) (lf 1810525) (lf 1810525)) (node (lf 2056431) (lf 118758396330022) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280084) (lf 9150368770466037219352) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 11806492703664705568800) (lf 860268902083624972) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16577798375) (lf 666607515399782408) (lf 16577798375) (lf 16577798375)) (node (lf 3440927) (lf 1062947375842525234) (lf 3440927) (lf 3440927)))))) (node (node (node (node (node (lf 90117) (lf 3195173) (lf 846774594265645106) (lf 90117)) (node (lf 103914386186389) (lf 83568521281560) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 765688908842614796) (lf 1597507) (lf 1597507)) (node (lf 16577781959) (lf 972858892499451912) (lf 16577781959) (lf 16577781959))) (node (node (lf 9740205143286557491204) (lf 3539287) (lf 945859283626115132) (lf 9740205143286557491204)) (node (lf 1368103) (lf 864786790262145070) (lf 1368103) (lf 1368103)) (node (lf 50033081278475) (lf 1062972117538930708) (lf 50033081278475) (lf 50033081278475)) (node (lf 13577380161132323242088) (lf 666609718449569804) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035172900632860393480) (lf 1135014318145765392) (lf 127557845287016) (lf 10035172900632860393480)) (node (lf 11289920813158069854226) (lf 109963377180726) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 1089988771729391762) (lf 122609640030264) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 140754200477928) (lf 8560054943508725055508) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 5838921751) (lf 981902379597906006) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550600218) (lf 14362001492) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1567320846287716436) (lf 118760812568650) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 2023615) (lf 8560136018197622521894) (lf 2023615) (lf 2023615)))) (node (node (node (lf 1335435) (lf 3195187) (lf 882808885621522488) (lf 1335435)) (node (lf 8117414157133615939732) (lf 9298023787849274884120) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 13490495621) (lf 909804096918732812) (lf 13490495621) (lf 13490495621)) (node (lf 136905372803301) (lf 846751500763332616) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 2885787659) (lf 3506539) (lf 972888583340376132) (lf 2885787659)) (node (lf 15570616456) (lf 1116988373153251374) (lf 15570616456) (lf 15570616456)) (node (lf 15906463941) (lf 122610043371558) (lf 15906463941) (lf 15906463941)) (node (lf 1990771) (lf 801717707270930444) (lf 1990771) (lf 1990771))) (node (node (lf 1319057) (lf 13087653934) (lf 1319057) (lf 1319057)) (node (lf 64324987412501) (lf 113262180548666) (lf 64324987412501) (lf 64324987412501)) (node (lf 12618104422856248672278) (lf 891817742196850748) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 990873288056438804) (lf 16846315707) (lf 16846315707))) (node (node (lf 10330320810210796666888) (lf 5756068777307456864272) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 4362575931) (lf 136355548954736) (lf 4362575931) (lf 4362575931)) (node (lf 942181) (lf 1062964968028889170) (lf 942181) (lf 942181)) (node (lf 1157563659344281792) (lf 972875387455815722) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 9463472261) (lf 3473729) (lf 1044943972181000248) (lf 9463472261)) (node (lf 1564833) (lf 900805692213329948) (lf 1564833) (lf 1564833)) (node (lf 8486466157489772093634) (lf 1062972117002059788) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 15906726059) (lf 7748515291257270468616) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140957189) (lf 3375481) (lf 972892981521170502) (lf 1140957189)) (node (lf 499725) (lf 900825483422728244) (lf 499725) (lf 499725)) (node (lf 61028197556295) (lf 1004411579963850794) (lf 61028197556295) (lf 61028197556295)) (node (lf 112434676557187077582389300) (lf 846753703544717324) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14161240211) (lf 900827140072210486) (lf 14161240211) (lf 14161240211)) (node (lf 65424633258023) (lf 117660629778496) (lf 65424633258023) (lf 65424633258023)) (node (lf 119311441666201) (lf 945863680263340100) (lf 119311441666201) (lf 119311441666201)) (node (lf 114852675792886373586534460) (lf 882786898610257940) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 972865490711134344) (lf 100065222246416) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 8389107765) (lf 1004393985495842824) (lf 8389107765) (lf 8389107765)) (node (lf 1990891) (lf 14967046260) (lf 1990891) (lf 1990891)) (node (lf 3244301) (lf 8707709972986590625834) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3195211) (lf 1044956066809086008) (lf 11208302727)) (node (lf 2214797329) (lf 109961632350236) (lf 2214797329) (lf 2214797329)) (node (lf 15638012103) (lf 891817739512496148) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 118756383555592) (lf 1957999) (lf 1957999))) (node (node (lf 3154239495) (lf 3408255) (lf 1062968272872112202) (lf 3154239495)) (node (lf 131403384971407) (lf 688180) (lf 131403384971407) (lf 131403384971407)) (node (lf 1974473) (lf 1004418177570586674) (lf 1974473) (lf 1974473)) (node (lf 16577781943) (lf 990910674673303564) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 1135012670153392192) (lf 86321931657363) (lf 86321931657363)) (node (lf 35737953558553) (lf 119860189937736) (lf 35737953558553) (lf 35737953558553)) (node (lf 104576584825608357357895706) (lf 1004413780866187334) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1007735) (lf 8707854076080038838292) (lf 1007735) (lf 1007735))) (node (node (lf 14698373275) (lf 119856431841296) (lf 14698373275) (lf 14698373275)) (node (lf 516151) (lf 118756383383560) (lf 516151) (lf 516151)) (node (lf 15906709733) (lf 6272523563778688778248) (lf 15906709733) (lf 15906709733)) (node (lf 3490073) (lf 8707854088174666743850) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 155659) (lf 3326245) (lf 891810590539431986) (lf 155659)) (node (lf 121508719730843) (lf 1116976278525083672) (lf 121508719730843) (lf 121508719730843)) (node (lf 680003) (lf 105012756152332) (lf 680003) (lf 680003)) (node (lf 1908841) (lf 6272640657369000624136) (lf 1908841) (lf 1908841))) (node (node (lf 10268778631) (lf 3539291) (lf 118759873216572) (lf 10268778631)) (node (lf 1324114368627269638) (lf 1080959575597154350) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 12175328519691862294538) (lf 105014500982822) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1657395039200706664) (lf 6936741460621285212172) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1224996691971768328) (lf 107212853116956) (lf 1062970466124005468) (lf 1224996691971768328)) (node (lf 133602945163411) (lf 1116992771199762486) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045651) (lf 120959097602104) (lf 64327672045651) (lf 64327672045651)) (node (lf 140754200363224) (lf 6936777493816350752788) (lf 140754200363224) (lf 140754200363224))) (node (node (lf 14429659287) (lf 1135024766928781398) (lf 14429659287) (lf 14429659287)) (node (lf 103916399583387) (lf 1135026961187029076) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 1044957722653294666) (lf 14832853149) (lf 14832853149)) (node (lf 8658067577) (lf 972886382303821862) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 7158066364012550996100) (lf 3211577) (lf 1062952873400696888) (lf 7158066364012550996100)) (node (lf 270363) (lf 9150512885654113337368) (lf 270363) (lf 270363)) (node (lf 47834058006599) (lf 1004418175020449804) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016073) (lf 118756383064072) (lf 16712016073) (lf 16712016073))) (node (node (lf 5033517067) (lf 3285391) (lf 8560235113882099269700) (lf 5033517067)) (node (lf 58827831894059) (lf 837769590141796404) (lf 58827831894059) (lf 58827831894059)) (node (lf 1810629) (lf 1062940778773078054) (lf 1810629) (lf 1810629)) (node (lf 16577880275) (lf 909804095509299212) (lf 16577880275) (lf 16577880275))) (node (node (lf 3422724115) (lf 105557613084724) (lf 3422724115) (lf 3422724115)) (node (lf 3825639445) (lf 136351925076026) (lf 3825639445) (lf 3825639445)) (node (lf 119311441748119) (lf 1004423675799896124) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 7231970434992514236436) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 10330428900450345582600) (lf 9150269686876188377104) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 33539064504349) (lf 105014501302310) (lf 33539064504349) (lf 33539064504349)) (node (lf 942187) (lf 122609640308818) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 891806189405798442) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3178821) (lf 990902974870536248) (lf 13221601413)) (node (lf 1564827) (lf 100066027552796) (lf 1564827) (lf 1564827)) (node (lf 8486466157489704943750) (lf 860278798225293332) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 882780301540491272) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10537246859) (lf 3506553) (lf 945864781184254022) (lf 10537246859)) (node (lf 1433647) (lf 12885426228) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 1044940128319766570) (lf 16040714443) (lf 16040714443)) (node (lf 112434676557187076642734132) (lf 8560172032700990390284) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 29138736029715) (lf 13087719478) (lf 29138736029715) (lf 29138736029715)) (node (lf 100617327796375) (lf 136352327729216) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311374549144) (lf 990899676537126980) (lf 119311374549144) (lf 119311374549144)) (node (lf 141304224522429) (lf 8560199058696801173524) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 6107144219) (lf 864770298930003984) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 105012487716872) (lf 139101174472891) (lf 139101174472891)) (node (lf 8929278100447367282850) (lf 120959097798748) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3408145) (lf 8560172049193664806954) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208417415) (lf 3342667) (lf 127551134302264) (lf 11208417415)) (node (lf 10805813393) (lf 113260167282716) (lf 10805813393) (lf 10805813393)) (node (lf 128106595147913) (lf 1004413777510744084) (lf 128106595147913) (lf 128106595147913)) (node (lf 7449960527) (lf 8707908112678497615880) (lf 7449960527) (lf 7449960527))) (node (node (lf 9731956871) (lf 1335363) (lf 990910679370924114) (lf 9731956871)) (node (lf 1974447) (lf 1080981565829988404) (lf 1974447) (lf 1974447)) (node (lf 131955221397648) (lf 1044940128856637490) (lf 131955221397648) (lf 131955221397648)) (node (lf 66528440393833) (lf 8560280119092047478796) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 85772108734610) (lf 1080973874818842696) (lf 85772108734610) (lf 85772108734610)) (node (lf 66524816023605) (lf 138551887888456) (lf 66524816023605) (lf 66524816023605)) (node (lf 138003542139035) (lf 990900782491205702) (lf 138003542139035) (lf 138003542139035)) (node (lf 115457138689183988937637950) (lf 1062930883705405460) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129505521677) (lf 7084252369413516525592) (lf 51129505521677) (lf 51129505521677)) (node (lf 1564855) (lf 1004423672310235144) (lf 1564855) (lf 1564855)) (node (lf 1892455) (lf 7305541231908302716936) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 1062942978333311018) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 945853786067976242) (lf 1204357)) (node (lf 103914654638221) (lf 100065759117336) (lf 103914654638221) (lf 103914654638221)) (node (lf 1728707) (lf 846753702135431180) (lf 1728707) (lf 1728707)) (node (lf 13282196226605860044900) (lf 7231889363602151653384) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 110511187370117) (lf 3318163) (lf 8707908141265799938108) (lf 110511187370117)) (node (lf 15503581351) (lf 105564793733166) (lf 15503581351) (lf 15503581351)) (node (lf 13893197963) (lf 882796792805621798) (lf 13893197963) (lf 13893197963)) (node (lf 16175194345) (lf 972870987395973132) (lf 16175194345) (lf 16175194345))) (node (node (lf 1187983) (lf 10940022812) (lf 1187983) (lf 1187983)) (node (lf 1089971177395601554) (lf 9150666024534118629430) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158293) (lf 129755190755384) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615675) (lf 972875385979420692) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429642887) (lf 1135026963804553306) (lf 14429642887) (lf 14429642887)) (node (lf 138001260044443) (lf 1117024657037197396) (lf 138001260044443) (lf 138001260044443)) (node (lf 1826911) (lf 122609103437898) (lf 1826911) (lf 1826911)) (node (lf 8658034753) (lf 1044953871946678310) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 73733) (lf 3391803) (lf 118760409694264) (lf 73733)) (node (lf 221207) (lf 119856968712216) (lf 221207) (lf 221207)) (node (lf 98531217785703672605851654) (lf 990896930777956364) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315742763) (lf 74774575775752) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624254603) (lf 3457393) (lf 1062968272469459012) (lf 13624254603)) (node (lf 1053944579064422562) (lf 12214255668) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1810573) (lf 122606687518758) (lf 1810573) (lf 1810573)) (node (lf 16309182643) (lf 1044912086343680012) (lf 16309182643) (lf 16309182643))) (node (node (lf 5570453523) (lf 119859854393396) (lf 5570453523) (lf 5570453523)) (node (lf 7852236853) (lf 9150485886046581620800) (lf 7852236853) (lf 7852236853)) (node (lf 118211661586583) (lf 103361878417468) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329366077) (lf 8560136008302017871892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88520954912905) (lf 85771570872336) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723570860061) (lf 122609640030271) (lf 68723570860061) (lf 68723570860061)) (node (lf 1925349) (lf 122610312216668) (lf 1925349) (lf 1925349)) (node (lf 3318163) (lf 990885382684344362) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3293509) (lf 990907372917112888) (lf 1006706695)) (node (lf 1826967) (lf 9297996768450533867548) (lf 1826967) (lf 1826967)) (node (lf 57729259986953) (lf 860285395295158292) (lf 57729259986953) (lf 57729259986953)) (node (lf 8389501029) (lf 891787500795248648) (lf 8389501029) (lf 8389501029))) (node (node (lf 702640716170477700) (lf 3375485) (lf 118760544305222) (lf 702640716170477700)) (node (lf 11142328850567594819598) (lf 109956800512052) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16040714383) (lf 93466273767466) (lf 16040714383) (lf 16040714383)) (node (lf 7986667575) (lf 8560181039900245147660) (lf 7986667575) (lf 7986667575))) (node (node (lf 29138736029701) (lf 12483584058) (lf 29138736029701) (lf 29138736029701)) (node (lf 855784546461073558) (lf 8043708267617806041160) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136354006106264) (lf 1044957722250641476) (lf 136354006106264) (lf 136354006106264)) (node (lf 1153060609606779068) (lf 8560235087493820203028) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 10537361555) (lf 7896107262643771342864) (lf 10537361555) (lf 10537361555)) (node (lf 138551351550138) (lf 882810539452432392) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047258181) (lf 1062977062656868447) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 8560181056392919564330) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3539279) (lf 8117450201319434911804) (lf 1122313)) (node (lf 12953329809) (lf 1134992876326518812) (lf 12953329809) (lf 12953329809)) (node (lf 128107668906181) (lf 122610043224084) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194319) (lf 666609714423037964) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222791) (lf 878304191582781456) (lf 8707854110164899299410) (lf 11745222791)) (node (lf 1974417) (lf 16912449588) (lf 1974417) (lf 1974417)) (node (lf 50033618214931) (lf 122607492825138) (lf 50033618214931) (lf 50033618214931)) (node (lf 13872528070710259515496) (lf 1044912087149379596) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1237015) (lf 117660831105108) (lf 1237015) (lf 1237015)) (node (lf 11511308765289750364184) (lf 981897974504915022) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 9224371956933029675162) (lf 1044943972181205062) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2105567) (lf 8707628905994274553894) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 783709901536215064) (lf 51131384569869) (lf 51131384569869)) (node (lf 11806492703664705601592) (lf 1062924286098661384) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7047274535) (lf 8707493781512778776584) (lf 7047274535) (lf 7047274535)) (node (lf 3522845) (lf 118759201636402) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1204359) (lf 3457327) (lf 990889782341763122) (lf 1204359)) (node (lf 121508719730837) (lf 7600923333064909127704) (lf 121508719730837) (lf 121508719730837)) (node (lf 11953940559313576148996) (lf 891817738975625228) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803303) (lf 8707628889501600137224) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13490135177) (lf 3342691) (lf 8117459212916736180292) (lf 13490135177)) (node (lf 1368201) (lf 109962840309806) (lf 1368201) (lf 1368201)) (node (lf 1810635) (lf 1004413778718703654) (lf 1810635) (lf 1810635)) (node (lf 17248952557) (lf 765688910251900940) (lf 17248952557) (lf 17248952557))) (node (node (lf 10805715085) (lf 878301994572759086) (lf 10805715085) (lf 10805715085)) (node (lf 64325255864371) (lf 900822185693216826) (lf 64325255864371) (lf 64325255864371)) (node (lf 64327135043605) (lf 7785406520) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 846758097833099284) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759301653) (lf 16644595832) (lf 31337759301653) (lf 31337759301653)) (node (lf 9224227824150619963546) (lf 138552827412566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 990907373118521426) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 1062940779310055462) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 107759924707384) (lf 4630618117)) (node (lf 86441664369572614215221262) (lf 9150666008041444212760) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113812943986823) (lf 1044912086343999500) (lf 113812943986823) (lf 113812943986823)) (node (lf 109412288176133265261412394) (lf 8117414143935113560072) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 13624500363) (lf 3277173) (lf 8707908145663846449220) (lf 13624500363)) (node (lf 499755) (lf 864793387331960884) (lf 499755) (lf 499755)) (node (lf 15906414733) (lf 860290894329774122) (lf 15906414733) (lf 15906414733)) (node (lf 68727597867061) (lf 972880883000770572) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161191059) (lf 131954482479156) (lf 14161191059) (lf 14161191059)) (node (lf 31339772796967) (lf 981890277923520576) (lf 31339772796967) (lf 31339772796967)) (node (lf 9076798002144061571222) (lf 909834889686761540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419772) (lf 7748515297854340235284) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 720660063086346376) (lf 79170474770448) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4362575901) (lf 1004379691844468744) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 129756868477023) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 7231970447087142141994) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4764917767) (lf 3293511) (lf 120960775323704) (lf 4764917767)) (node (lf 1318945) (lf 9150449837458353291292) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 860290892853379092) (lf 119310502125765) (lf 119310502125765)) (node (lf 139104396091621) (lf 945830696323792904) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 3154255887) (lf 3506557) (lf 1044943972986585158) (lf 3154255887)) (node (lf 11745419407) (lf 113255335444532) (lf 11745419407) (lf 11745419407)) (node (lf 1974479) (lf 882810542271004722) (lf 1974479) (lf 1974479)) (node (lf 16712130743) (lf 972892977628856332) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 981890282822516800) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 1080973869248577608) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 67626206978123) (lf 107764958265412) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056891) (lf 1044953870738718740) (lf 1056891) (lf 1056891))) (node (node (lf 12550627475) (lf 981863889644453904) (lf 12550627475) (lf 12550627475)) (node (lf 138551351550108) (lf 1004411577682149384) (lf 138551351550108) (lf 138551351550108)) (node (lf 893029) (lf 129755190820972) (lf 893029) (lf 893029)) (node (lf 3293461) (lf 8707809052178392956970) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13745036271621) (lf 3359063) (lf 972886383780216892) (lf 13745036271621)) (node (lf 1466531) (lf 136349911810076) (lf 1466531) (lf 1466531)) (node (lf 14564270217) (lf 1044940126843371540) (lf 14564270217) (lf 14564270217)) (node (lf 16040911023) (lf 972858892767887372) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 981891930814890000) (lf 1062964968565866578) (lf 1187857)) (node (lf 32439284424723) (lf 105565330604086) (lf 32439284424723) (lf 32439284424723)) (node (lf 133605092909203) (lf 107758515421240) (lf 133605092909203) (lf 133605092909203)) (node (lf 13872528070710125199416) (lf 972868788909555732) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 5838675991) (lf 131954482479188) (lf 5838675991) (lf 5838675991)) (node (lf 32439015923739) (lf 119860592590926) (lf 32439015923739) (lf 32439015923739)) (node (lf 68725718605909) (lf 108859436556358) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056415) (lf 1062940778772758566) (lf 2056415) (lf 2056415))) (node (node (lf 85837127663781805736280076) (lf 819738698689445912) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12953559201) (lf 666609717040283660) (lf 12953559201) (lf 12953559201)) (node (lf 15638257863) (lf 6936642379230459625480) (lf 15638257863) (lf 15638257863)) (node (lf 3473695) (lf 97864319959090) (lf 3473695) (lf 3473695)))))) (node (node (node (node (node (lf 155653) (lf 3227941) (lf 972885283597484082) (lf 155653)) (node (lf 121506572230805) (lf 963853888912785432) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 1004396184787566604) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 8117233999950018412552) (lf 16577781927) (lf 16577781927))) (node (node (lf 9740205143287027277830) (lf 3359067) (lf 990910677894529084) (lf 9740205143287027277830)) (node (lf 30239724199943) (lf 900815587817979950) (lf 30239724199943) (lf 30239724199943)) (node (lf 12175328519692063694914) (lf 105013293514772) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 1657386792662171752) (lf 6272640659568023879692) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1224988445433233416) (lf 878287699444989976) (lf 129756868542572) (lf 1224988445433233416)) (node (lf 11289920815357093109778) (lf 9150485880549023481910) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 1089990970752647314) (lf 14497079352) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 140754200477912) (lf 8707628896098669903892) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 10268893331) (lf 14362632278) (lf 10268893331) (lf 10268893331)) (node (lf 103916399648939) (lf 14630469716) (lf 103916399648939) (lf 103916399648939)) (node (lf 1567303803656110108) (lf 122610043666506) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1958111) (lf 7748515307749944885286) (lf 1958111) (lf 1958111)))) (node (node (node (lf 1597579) (lf 3359031) (lf 118759872757816) (lf 1597579)) (node (lf 8117414157133615939724) (lf 900803493995544600) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 15369543813) (lf 1004413776973873164) (lf 15369543813) (lf 15369543813)) (node (lf 16712016101) (lf 882780298319167496) (lf 16712016101) (lf 16712016101))) (node (node (lf 5033271307) (lf 3178861) (lf 8117477227315245695044) (lf 5033271307)) (node (lf 1400875) (lf 117659421818926) (lf 1400875) (lf 1400875)) (node (lf 15906611403) (lf 990896932522786854) (lf 15906611403) (lf 15906611403)) (node (lf 7852679251) (lf 846753699786588172) (lf 7852679251) (lf 7852679251))) (node (node (lf 1204243) (lf 1135014320159031342) (lf 1204243) (lf 1204243)) (node (lf 4094107701) (lf 12482936890) (lf 4094107701) (lf 4094107701)) (node (lf 12618104422856248573974) (lf 1004413780195098684) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 1044916484390191124) (lf 16846250203) (lf 16846250203))) (node (node (lf 10330428900450345598996) (lf 6715299469142098378768) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 35738222026781) (lf 138554572243056) (lf 35738222026781) (lf 35738222026781)) (node (lf 876647) (lf 1062972121699680338) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 801734199945347114) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3506497) (lf 1062958370958917688) (lf 10000343173)) (node (lf 1826977) (lf 85767544537116) (lf 1826977) (lf 1826977)) (node (lf 7896134315035445444742) (lf 105012756643852) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040943787) (lf 972885280778911752) (lf 16040943787) (lf 16040943787))) (node (node (lf 1946296333) (lf 3424633) (lf 8117513257211776352326) (lf 1946296333)) (node (lf 892989) (lf 927847081589604404) (lf 892989) (lf 892989)) (node (lf 12322920488879339945998) (lf 118760074985514) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 112434676557187077582258228) (lf 7305793435686459179020) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161436819) (lf 107214598209590) (lf 14161436819) (lf 14161436819)) (node (lf 65424633159703) (lf 9150548936441364922432) (lf 65424633159703) (lf 65424633159703)) (node (lf 136903762043033) (lf 1004418178778546244) (lf 136903762043033) (lf 136903762043033)) (node (lf 139105067180221) (lf 8117459186528457113620) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 972865490711117960) (lf 9150404794865009737744) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 68723570810909) (lf 860280996443275272) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925315) (lf 1044957723861254236) (lf 1925315) (lf 1925315)) (node (lf 3293453) (lf 846770196219133994) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13355786375) (lf 3244363) (lf 1062970465587003448) (lf 13355786375)) (node (lf 4362346521) (lf 9150485866255372320796) (lf 4362346521) (lf 4362346521)) (node (lf 13490512009) (lf 1004411578487455764) (lf 13490512009) (lf 13490512009)) (node (lf 7584211051) (lf 8560280116893024223240) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723143) (lf 3473791) (lf 990902976481296458) (lf 5301723143)) (node (lf 8781505959233624260750) (lf 131948912214068) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1646737) (lf 118760075051058) (lf 1646737) (lf 1646737)) (node (lf 16577650871) (lf 1044953870201847820) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657349) (lf 109962102210632) (lf 86321931657349) (lf 86321931657349)) (node (lf 66524816023607) (lf 9150566955237920948296) (lf 66524816023607) (lf 66524816023607)) (node (lf 121510733439179) (lf 1004418178912763974) (lf 121510733439179) (lf 121510733439179)) (node (lf 1007727) (lf 990873289667346452) (lf 1007727) (lf 1007727))) (node (node (lf 8043618171440365453450) (lf 136349106503696) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 516143) (lf 122610043125768) (lf 516143) (lf 516143)) (node (lf 15638241477) (lf 630578718380752904) (lf 15638241477) (lf 15638241477)) (node (lf 3522841) (lf 990885384295252010) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 9518817189505810874372) (lf 3162407) (lf 8560199075189475590194) (lf 9518817189505810874372)) (node (lf 88521223348365) (lf 1134990677303001112) (lf 88521223348365) (lf 88521223348365)) (node (lf 1614019) (lf 76972189745164) (lf 1614019) (lf 1614019)) (node (lf 66528037642343) (lf 972868788104249352) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 110511187370119) (lf 3178845) (lf 8560280145480326545468) (lf 110511187370119)) (node (lf 1324114369164140550) (lf 100067235512366) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 99740291233317385788735498) (lf 122606687027238) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107241) (lf 7231889365801174908940) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 79724190736521) (lf 878301993364799516) (lf 1062977063193772136) (lf 79724190736521)) (node (lf 133603213598867) (lf 131953610063926) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995624981) (lf 120952655151160) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 7231925398996240449556) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 14631067738) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 16107044948) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766813) (lf 1062960569982378058) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067569) (lf 8560199068592405823526) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1089541) (lf 3277113) (lf 103361878130744) (lf 1089541)) (node (lf 270359) (lf 10201235480) (lf 270359) (lf 270359)) (node (lf 47834057990151) (lf 118760074739724) (lf 47834057990151) (lf 47834057990151)) (node (lf 9150666052579048063176) (lf 990866690986672136) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 9597722763) (lf 3375473) (lf 945863681672626244) (lf 9597722763)) (node (lf 102816082649227) (lf 864791188308672564) (lf 102816082649227) (lf 102816082649227)) (node (lf 1941701) (lf 1062972118746890278) (lf 1941701) (lf 1941701)) (node (lf 16577880243) (lf 945832893065134092) (lf 16577880243) (lf 16577880243))) (node (node (lf 5570207763) (lf 109964249595956) (lf 5570207763) (lf 5570207763)) (node (lf 7852204085) (lf 138550948364346) (lf 7852204085) (lf 7852204085)) (node (lf 135804250415303) (lf 1044957721713770556) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 7305757411287486660628) (lf 2072701) (lf 2072701))) (node (node (lf 84122774184073) (lf 702640710196887568) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723570860085) (lf 107764958093380) (lf 68723570860085) (lf 68723570860085)) (node (lf 942147) (lf 120960775323711) (lf 942147) (lf 942147)) (node (lf 3227907) (lf 909820588183715882) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 1044946171204288568) (lf 13221666949)) (node (lf 1826971) (lf 9150404801462079504412) (lf 1826971) (lf 1826971)) (node (lf 1646665) (lf 1004393986301149204) (lf 1646665) (lf 1646665)) (node (lf 1941613) (lf 972886380290555912) (lf 1941613) (lf 1941613))) (node (node (lf 9731940485) (lf 3539321) (lf 990910678565617734) (lf 9731940485)) (node (lf 11142112669538808283150) (lf 1080969471201902644) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 13893197967) (lf 1062954526829281322) (lf 13893197967) (lf 13893197967)) (node (lf 8121147479) (lf 8707745985290935238668) (lf 8121147479) (lf 8121147479))) (node (node (lf 29139004465171) (lf 1080971125167358006) (lf 29139004465171) (lf 29139004465171)) (node (lf 135801968418983) (lf 138551351017536) (lf 135801968418983) (lf 135801968418983)) (node (lf 136354006220952) (lf 1004423676336767044) (lf 136354006220952) (lf 136354006220952)) (node (lf 139104127525053) (lf 909808496374530068) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 6107127827) (lf 105562780467216) (lf 6107127827) (lf 6107127827)) (node (lf 139100906021021) (lf 122604673761288) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 120954064461916) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 8707746001783609655338) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3359055) (lf 129750157590584) (lf 13355901063)) (node (lf 12953329821) (lf 981870486714220572) (lf 12953329821) (lf 12953329821)) (node (lf 14564270277) (lf 945860935041040404) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 1044909888126124040) (lf 7449731119) (lf 7449731119))) (node (node (lf 13892722831) (lf 878297594512916496) (lf 1062968273408983122) (lf 13892722831)) (node (lf 12953444497) (lf 14630469684) (lf 12953444497) (lf 12953444497)) (node (lf 1728595) (lf 1044957721042681906) (lf 1728595) (lf 1728595)) (node (lf 70926621122665) (lf 8707854071681992327180) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83572884127876) (lf 113262784577614) (lf 83572884127876) (lf 83572884127876)) (node (lf 66524279119897) (lf 9150666034429723279432) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855771) (lf 990900776048754758) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105595) (lf 7231889380094826070054) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 85772107743256) (lf 33537050976269) (lf 33537050976269)) (node (lf 1564847) (lf 1044940126038065160) (lf 1564847) (lf 1564847)) (node (lf 7449944167) (lf 972854494452875272) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 846774590507515954) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1335429) (lf 3359023) (lf 1044953872751984690) (lf 1335429)) (node (lf 121508719763613) (lf 8855256894083166552088) (lf 121508719763613) (lf 121508719763613)) (node (lf 1613893) (lf 882810539720867852) (lf 1613893) (lf 1613893)) (node (lf 13282160193960349040712) (lf 7305676339897124077576) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 13490004101) (lf 3514795) (lf 1044938475428446268) (lf 13490004101)) (node (lf 12282290311) (lf 7600959373956556062766) (lf 12282290311) (lf 12282290311)) (node (lf 14698504331) (lf 1004410480183771174) (lf 14698504331) (lf 14698504331)) (node (lf 1974511) (lf 8117333081340843999244) (lf 1974511) (lf 1974511))) (node (node (lf 88520417976457) (lf 13087506460) (lf 88520417976457) (lf 88520417976457)) (node (lf 1089973376418857106) (lf 7379562422871689527354) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 64327672045637) (lf 129749620613176) (lf 64327672045637) (lf 64327672045637)) (node (lf 8255266907) (lf 8560090972305744085012) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429905047) (lf 16107462768) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 1135039055815114836) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778331) (lf 118761349333055) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 1062968270456193062) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 990899676335603768) (lf 4630585349)) (node (lf 221199) (lf 131951596797976) (lf 221199) (lf 221199)) (node (lf 98531217821732469624815622) (lf 990868890211549196) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449960523) (lf 7231970428395444469768) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476787339) (lf 3482023) (lf 118760410087492) (lf 11476787339)) (node (lf 1053937981793255562) (lf 1080963973643681844) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1941645) (lf 93462716678186) (lf 1941645) (lf 1941645)) (node (lf 1126035163082014898) (lf 1062926485121597452) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 10134659219) (lf 1335348) (lf 10134659219) (lf 10134659219)) (node (lf 64325524299797) (lf 9298059838636526469184) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116066455) (lf 122608163913788) (lf 135804116066455) (lf 135804116066455)) (node (lf 68727329235005) (lf 8707709960891962720276) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 119307817394325) (lf 7379481334988652527632) (lf 119307817394325) (lf 119307817394325)) (node (lf 4362575925) (lf 127558314950719) (lf 4362575925) (lf 4362575925)) (node (lf 1990885) (lf 127557845188703) (lf 1990885) (lf 1990885)) (node (lf 3326211) (lf 1044928579018096682) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1543577607) (lf 3342661) (lf 1044950569250865208) (lf 1543577607)) (node (lf 1564815) (lf 7379562406379015110684) (lf 1564815) (lf 1564815)) (node (lf 57729259970569) (lf 1004400583371014164) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314408036) (lf 972888579313844232) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1171471) (lf 3391869) (lf 8560280150977884684358) (lf 1171471)) (node (lf 11745452199) (lf 13422362676) (lf 11745452199) (lf 11745452199)) (node (lf 131405532684431) (lf 105015306289202) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130803) (lf 8707754992490189996044) (lf 16712130803) (lf 16712130803))) (node (node (lf 46732801155093) (lf 13087752250) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 113263120072776) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1794139) (lf 1062957277017636932) (lf 1794139) (lf 1794139)) (node (lf 9445872513899808129212) (lf 8707809040083765051412) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10537361547) (lf 109960827043856) (lf 10537361547) (lf 10537361547)) (node (lf 1135012671898730652) (lf 882780300131205128) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 860261) (lf 1062977070374420584) (lf 860261) (lf 860261)) (node (lf 3178773) (lf 8707755008982864412714) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13745036271623) (lf 3162451) (lf 8560172059089269456956) (lf 13745036271623)) (node (lf 864779649611399312) (lf 117658213859356) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 119310502109321) (lf 990896931314827284) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943823) (lf 6936642381429482881036) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 900827137522073616) (lf 990907374527807570) (lf 13892706439)) (node (lf 131954281660560) (lf 7379562420672666271798) (lf 131954281660560) (lf 131954281660560)) (node (lf 102158438020456222141603906) (lf 105015977410616) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13872528070710259515448) (lf 1062926485658894348) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1677910035) (lf 1335380) (lf 1677910035) (lf 1677910035)) (node (lf 11511308769138242387992) (lf 13825114190) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 9224371956933029609626) (lf 1062958376529264710) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105535) (lf 972875387187380262) (lf 2105535) (lf 2105535))) (node (node (lf 85835946946058649289785356) (lf 6715398552731947221016) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 96718788228421268288241696) (lf 74774576095240) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 6912794663) (lf 630578722407284744) (lf 6912794663) (lf 6912794663)) (node (lf 3359007) (lf 990889780730855474) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335431) (lf 3506479) (lf 8707908135768241799218) (lf 1335431)) (node (lf 121508719730829) (lf 105563317338136) (lf 121508719730829) (lf 121508719730829)) (node (lf 97926681115941660810297348) (lf 891789698409218060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835915977) (lf 801715504221143048) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 7379382255801213173892) (lf 3178857) (lf 8560181070686570725444) (lf 7379382255801213173892)) (node (lf 1908903) (lf 9150485876150976970798) (lf 1908903) (lf 1908903)) (node (lf 1941707) (lf 945860936248999974) (lf 1941707) (lf 1941707)) (node (lf 1974509) (lf 801717703244398604) (lf 1974509) (lf 1974509))) (node (node (lf 1187981) (lf 927848737299611694) (lf 1187981) (lf 1187981)) (node (lf 4094074931) (lf 7896107285733515526202) (lf 4094074931) (lf 4094074931)) (node (lf 1761367) (lf 14966227000) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 882786895388934164) (lf 16980599003) (lf 16980599003))) (node (node (lf 31338296188949) (lf 16912769148) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227823600260169882) (lf 131956025983066) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 1004423677276291154) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 801734195918815274) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 172037) (lf 3375425) (lf 945864778902454328) (lf 172037)) (node (lf 1319067) (lf 95667980976156) (lf 1319067) (lf 1319067)) (node (lf 118210990497927) (lf 1044957718492545036) (lf 118210990497927) (lf 118210990497927)) (node (lf 16040960235) (lf 8560136001704948105224) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3309941) (lf 1044942873474957380) (lf 7453250302387237781643)) (node (lf 352269) (lf 900822184887795764) (lf 352269) (lf 352269)) (node (lf 15906611341) (lf 882810541734133802) (lf 15906611341) (lf 15906611341)) (node (lf 66528305913909) (lf 8117414146134136815628) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 12013723795) (lf 138549404860468) (lf 12013723795) (lf 12013723795)) (node (lf 31339772796951) (lf 12885590080) (lf 31339772796951) (lf 31339772796951)) (node (lf 9076798002144061472918) (lf 909834883244310596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 972885281584218132) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7969714099905612644488) (lf 9664102416) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8389140541) (lf 860268901815189512) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 129757339123820) (lf 1990887) (lf 1990887)) (node (lf 3260681) (lf 972880885014036522) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4765048839) (lf 3342663) (lf 127557845188664) (lf 4765048839)) (node (lf 2214830105) (lf 9298023790048298139676) (lf 2214830105) (lf 2214830105)) (node (lf 128106595147973) (lf 882810540257738772) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980517101) (lf 990910674404868104) (lf 16980517101) (lf 16980517101))) (node (node (lf 5301739535) (lf 3539325) (lf 1062958371496099910) (lf 5301739535)) (node (lf 16040452263) (lf 13825065012) (lf 16040452263) (lf 16040452263)) (node (lf 1695889) (lf 1004410480989077554) (lf 1695889) (lf 1695889)) (node (lf 16577880279) (lf 8117513225325939146764) (lf 16577880279) (lf 16577880279))) (node (node (lf 83418980840614172431630340) (lf 12886237248) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953558581) (lf 1117002666804412488) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398212635) (lf 107759924928580) (lf 51133398212635) (lf 51133398212635)) (node (lf 1056887) (lf 1062968269248233492) (lf 1056887) (lf 1056887))) (node (node (lf 14698111123) (lf 9664364560) (lf 14698111123) (lf 14698111123)) (node (lf 1564735) (lf 909801897895477256) (lf 1564735) (lf 1564735)) (node (lf 7852564549) (lf 129750157590623) (lf 7852564549) (lf 7852564549)) (node (lf 3326229) (lf 990910676686569514) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852274697) (lf 3408215) (lf 8117459208518689669180) (lf 40133852274697)) (node (lf 434181) (lf 138548935098396) (lf 434181) (lf 434181)) (node (lf 8560262138234951729288) (lf 1044957719029415956) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040714415) (lf 8117234002149041668108) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 10939924496) (lf 1044956074325377116) (lf 9346855575561)) (node (lf 63225878470707) (lf 8855301946572114755638) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605361344659) (lf 122608700391480) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775456473) (lf 747678909788897300) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3691175955) (lf 136352529055828) (lf 3691175955) (lf 3691175955)) (node (lf 67623924949035) (lf 131955220676686) (lf 67623924949035) (lf 67623924949035)) (node (lf 51133398294557) (lf 122608835002438) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056383) (lf 7231970444888118886438) (lf 2056383) (lf 2056383))) (node (node (lf 85837127663780156267462668) (lf 837753097467363352) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 17248559293) (lf 1004384090159480844) (lf 17248559293) (lf 17248559293)) (node (lf 15638257831) (lf 7231790284410349322248) (lf 15638257831) (lf 15638257831)) (node (lf 3490079) (lf 972880885550907442) (lf 3490079) (lf 3490079)))))) (node (node (node (node (node (lf 90119) (lf 3260709) (lf 882803391284674610) (lf 90119)) (node (lf 103914386186381) (lf 10200973336) (lf 103914386186381) (lf 103914386186381)) (node (lf 581699) (lf 860285394758287372) (lf 581699) (lf 581699)) (node (lf 15503777959) (lf 8559955857719852957704) (lf 15503777959) (lf 15503777959))) (node (node (lf 9740205143287027277828) (lf 3391835) (lf 1044953873423073340) (lf 9740205143287027277828)) (node (lf 56628540203047) (lf 95663149187118) (lf 56628540203047) (lf 56628540203047)) (node (lf 12175256455500754599946) (lf 122605479559188) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1657395039200723052) (lf 8707610877302113878028) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1224996691971784716) (lf 10939990040) (lf 8707908158857985982556) (lf 1224996691971784716)) (node (lf 102816619585683) (lf 9150512902146787754038) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056095482002) (lf 14496292920) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905708339416) (lf 765693308298412052) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 10268893319) (lf 14362894422) (lf 10268893319) (lf 10268893319)) (node (lf 103916399648923) (lf 1080983764853276756) (lf 103916399648923) (lf 103916399648923)) (node (lf 1567320846287716380) (lf 990902975072010314) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 1958079) (lf 972885282792177702) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1335443) (lf 3424567) (lf 990895278289027128) (lf 1335443)) (node (lf 8117414155484147122316) (lf 109961363914776) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1026930679425286276) (lf 945860934504169484) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241481) (lf 891787497708126216) (lf 15638241481) (lf 15638241481))) (node (node (lf 5033287691) (lf 3244397) (lf 972892981386952772) (lf 5033287691)) (node (lf 3959808043) (lf 136351119769646) (lf 3959808043) (lf 3959808043)) (node (lf 14832722061) (lf 1004423674323501094) (lf 14832722061) (lf 14832722061)) (node (lf 7852679219) (lf 882782497342423052) (lf 7852679219) (lf 7852679219))) (node (node (lf 1543675923) (lf 107214597963828) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 1116994970223018042) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311441748167) (lf 1004418178241675324) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 1062930883168108564) (lf 16846250171) (lf 16846250171))) (node (node (lf 10330428896601853558792) (lf 7084234350616960499728) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 68723839311931) (lf 138555109113976) (lf 68723839311931) (lf 68723839311931)) (node (lf 942183) (lf 115461539659858) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 846770192461004842) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 108859436351544) (lf 13221568645)) (node (lf 1269911) (lf 10469408796) (lf 1269911) (lf 1269911)) (node (lf 8486430125394151096454) (lf 76973599350796) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 8117450172732132589576) (lf 16846250155) (lf 16846250155))) (node (node (lf 9887580933094851559428) (lf 3449251) (lf 8560235114981610897478) (lf 9887580933094851559428)) (node (lf 892941) (lf 105558753935412) (lf 892941) (lf 892941)) (node (lf 12322920488879339913230) (lf 990896932791222314) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 112434528969722038816768052) (lf 7748515293456293724172) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 7748434236364146507923) (lf 981891933365026870) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 119859653066816) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 136903761928345) (lf 118760409915460) (lf 136903761928345) (lf 136903761928345)) (node (lf 139105067049149) (lf 8560181044298291658772) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1269787) (lf 102264245534736) (lf 1269787) (lf 1269787)) (node (lf 8389107741) (lf 1004396184519131144) (lf 8389107741) (lf 8389107741)) (node (lf 1990851) (lf 1062970465587028060) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 7305793452179133595690) (lf 3326221) (lf 3326221)))) (node (node (node (lf 11208351879) (lf 3260747) (lf 120954064437304) (lf 11208351879)) (node (lf 4362346513) (lf 9298059818845317169180) (lf 4362346513) (lf 4362346513)) (node (lf 128107668906183) (lf 909832138022010900) (lf 128107668906183) (lf 128107668906183)) (node (lf 7584211023) (lf 8707854069482969071624) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3506559) (lf 8707908148962381332554) (lf 5301985295)) (node (lf 1581231) (lf 138546787287092) (lf 1581231) (lf 1581231)) (node (lf 1974417) (lf 990896933328093234) (lf 1974417) (lf 1974417)) (node (lf 9150697582724241866934) (lf 1062968268711362572) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 702645114753925252) (lf 13423370312) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136281) (lf 131954818023496) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 118760544133190) (lf 138003542139091) (lf 138003542139091)) (node (lf 974959) (lf 8707908119275567382548) (lf 974959) (lf 974959))) (node (node (lf 1286173) (lf 138548129792016) (lf 1286173) (lf 1286173)) (node (lf 1581247) (lf 990896930509520904) (lf 1581247) (lf 1581247)) (node (lf 15906676933) (lf 6936606350433440595976) (lf 15906676933) (lf 15906676933)) (node (lf 3244315) (lf 8707908131370195288106) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1106053) (lf 3211559) (lf 909824989048946738) (lf 1106053)) (node (lf 103914654638229) (lf 7084369463003828371480) (lf 103914654638229) (lf 103914654638229)) (node (lf 1630403) (lf 122604942196748) (lf 1630403) (lf 1630403)) (node (lf 62129454243913) (lf 6567806576947399835656) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 13490004103) (lf 3244381) (lf 8707854098070271393852) (lf 13490004103)) (node (lf 12282355879) (lf 9150404811357684154414) (lf 12282355879) (lf 12282355879)) (node (lf 14698537163) (lf 860290894061338662) (lf 14698537163) (lf 14698537163)) (node (lf 16175194349) (lf 7305676342096147333132) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731956877) (lf 878304192388087836) (lf 9731956877) (lf 9731956877)) (node (lf 837769598262853778) (lf 136351656640566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135158341) (lf 122610311200824) (lf 64327135158341) (lf 64327135158341)) (node (lf 8389615731) (lf 7305712375291212873748) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642899) (lf 14631329882) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 16643981396) (lf 102816351084699) (lf 102816351084699)) (node (lf 16980353181) (lf 1062972121162809418) (lf 16980353181) (lf 16980353181)) (node (lf 8658067521) (lf 972892979373686822) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 872488965) (lf 3309881) (lf 891820483057057848) (lf 872488965)) (node (lf 270351) (lf 1116976278525345816) (lf 270351) (lf 270351)) (node (lf 98531217821735768226848834) (lf 118756651819020) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 1044909887320424456) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3408241) (lf 990910678431400004) (lf 10403029131)) (node (lf 129205167055019) (lf 900819985864507444) (lf 129205167055019) (lf 129205167055019)) (node (lf 1613965) (lf 105014501474342) (lf 1613965) (lf 1613965)) (node (lf 16846315731) (lf 118756651499532) (lf 16846315731) (lf 16846315731))) (node (node (lf 5570224147) (lf 13086916660) (lf 5570224147) (lf 5570224147)) (node (lf 64325255864341) (lf 900825484228100160) (lf 64325255864341) (lf 64325255864341)) (node (lf 119311441649815) (lf 1062954528037240892) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732019261) (lf 972880883537641492) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 119307280507029) (lf 7084252365015470014480) (lf 119307280507029) (lf 119307280507029)) (node (lf 4094124061) (lf 122608834625599) (lf 4094124061) (lf 4094124061)) (node (lf 13060808272824844976194) (lf 120960776134748) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 3285391) (lf 945849385739550762) (lf 3285391) (lf 3285391)))) (node (node (node (lf 882786900221427845) (lf 3227973) (lf 1062960569982206008) (lf 882786900221427845)) (node (lf 1237135) (lf 7379535384781250838556) (lf 1237135) (lf 1237135)) (node (lf 57729259987013) (lf 860280997248581652) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584194667) (lf 8117459179931387346952) (lf 7584194667) (lf 7584194667))) (node (node (lf 10537279629) (lf 3187075) (lf 1044953874094161990) (lf 10537279629)) (node (lf 11142328850567594852390) (lf 1116998268757737524) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16040714439) (lf 1062972119015325738) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 882782500563746828) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004497941) (lf 1135014320695902262) (lf 29139004497941) (lf 29139004497941)) (node (lf 135801968418967) (lf 9150666030031676768320) (lf 135801968418967) (lf 135801968418967)) (node (lf 1117012018962432152) (lf 1044942878508122180) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153060609606910172) (lf 972892978165727252) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6107389979) (lf 9150449830861283524624) (lf 6107389979) (lf 6107389979)) (node (lf 139101174472861) (lf 860290892048072712) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 122610311397468) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 882798993238163498) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3440975) (lf 7305793462074738245692) (lf 13356032135)) (node (lf 10805780625) (lf 10469670940) (lf 10805780625) (lf 10805780625)) (node (lf 15638012101) (lf 1004418175557320724) (lf 15638012101) (lf 15638012101)) (node (lf 16175194347) (lf 1062924286635638792) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745222795) (lf 107212047810576) (lf 118761349611602) (lf 11745222795)) (node (lf 1581201) (lf 16107044916) (lf 1581201) (lf 1581201)) (node (lf 50033618231379) (lf 1062954527366152242) (lf 50033618231379) (lf 50033618231379)) (node (lf 70926621122617) (lf 990868891620835340) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 85771907383428) (lf 13825761358) (lf 85771907383428) (lf 85771907383428)) (node (lf 66524816023577) (lf 9298276015816687157320) (lf 66524816023577) (lf 66524816023577)) (node (lf 9224371956933029675210) (lf 1004423676470984774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105591) (lf 7305676356389798494246) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 9150287705672744402968) (lf 51129237020685) (lf 51129237020685)) (node (lf 1581121) (lf 1044909887320743944) (lf 1581121) (lf 1581121)) (node (lf 7986815079) (lf 8117197971152999383048) (lf 7986815079) (lf 7986815079)) (node (lf 3473693) (lf 882803388063350834) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1597573) (lf 3408175) (lf 1062968271261499442) (lf 1597573)) (node (lf 103914386137229) (lf 9150404799263056248856) (lf 103914386137229) (lf 103914386137229)) (node (lf 11953940565910847266882) (lf 882782499154460684) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13282196222757368004680) (lf 972870987127537672) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 10268844169) (lf 3162467) (lf 1062952873937961020) (lf 10268844169)) (node (lf 15503646887) (lf 900815588623450158) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478159274122) (lf 891817740720455718) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175177961) (lf 8560054939110678544396) (lf 16175177961) (lf 16175177961))) (node (node (lf 9731940489) (lf 1116999920441557020) (lf 9731940489) (lf 9731940489)) (node (lf 8929061901273685835922) (lf 864793388674187322) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51132995510293) (lf 129757338239032) (lf 51132995510293) (lf 51132995510293)) (node (lf 8255135803) (lf 8707664924895688933396) (lf 8255135803) (lf 8255135803))) (node (node (lf 7896026202252887867526) (lf 16107724912) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9224227824150620029098) (lf 1135043453861691476) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778327) (lf 118761350226002) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 118758396821542) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409392645) (lf 3506491) (lf 1044942872669356088) (lf 1409392645)) (node (lf 188431) (lf 136349643374616) (lf 188431) (lf 188431)) (node (lf 98531217821735768159698950) (lf 1004423672578670604) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8255266891) (lf 7305757404690416893960) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624270987) (lf 3506545) (lf 8560280149878373056580) (lf 13624270987)) (node (lf 1053944578863022218) (lf 1116992771199516724) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 15906611397) (lf 105014769418282) (lf 15906611397) (lf 15906611397)) (node (lf 68727329415221) (lf 76973599031308) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10403094675) (lf 548916) (lf 10403094675) (lf 10403094675)) (node (lf 7852171285) (lf 113262583201856) (lf 7852171285) (lf 7852171285)) (node (lf 9076798002144061571270) (lf 891820484734795844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68726792364093) (lf 846758101591228436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 119307280490633) (lf 95667175669776) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738221977629) (lf 860264503768612872) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876163) (lf 127558315868264) (lf 1876163) (lf 1876163)) (node (lf 3350935) (lf 1062942977796014122) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3162439) (lf 1062964968028782648) (lf 2617319431)) (node (lf 1826959) (lf 864776895999770652) (lf 1826959) (lf 1826959)) (node (lf 1477237857281687560) (lf 105013293023252) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 139104396091627) (lf 972892977360420872) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973579) (lf 3416479) (lf 990900777458040902) (lf 1140973579)) (node (lf 11745452175) (lf 1080973869248479284) (lf 11745452175) (lf 11745452175)) (node (lf 8781650092016033906830) (lf 122607492333618) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712130791) (lf 972888579582279692) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801187861) (lf 1080966176089964602) (lf 46732801187861) (lf 46732801187861)) (node (lf 1107989974220161174) (lf 981894675970031688) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398278219) (lf 1062957271447494724) (lf 51133398278219) (lf 51133398278219)) (node (lf 1139548160517701820) (lf 945837293393559572) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 12550643867) (lf 9150485859658302554128) (lf 12550643867) (lf 12550643867)) (node (lf 1135012671898730652) (lf 1004410478170505224) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852630117) (lf 127551134302303) (lf 7852630117) (lf 7852630117)) (node (lf 3195157) (lf 8560199070791429079082) (lf 3195157) (lf 3195157)))) (node (node (node (lf 40133315338247) (lf 3227987) (lf 8707746011679214305340) (lf 40133315338247)) (node (lf 1368227) (lf 119857237147676) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 990873288258060308) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 7231790286609372577804) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 107212048072720) (lf 8707908153360427843666) (lf 13892968591)) (node (lf 1466419) (lf 7600923349557583544374) (lf 1466419) (lf 1466419)) (node (lf 102158438002440724053245970) (lf 122608163455032) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13872496543863466164280) (lf 7231871355800711905300) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1677910023) (lf 688195) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 1135020364117213262) (lf 1531963) (lf 1531963)) (node (lf 9224371956382669815962) (lf 1062958370959122502) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056439) (lf 801732000922091558) (lf 2056439) (lf 2056439))) (node (node (lf 85837127537679366701088780) (lf 95667712540696) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11806492703664705601568) (lf 122604674252808) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040927463) (lf 6567707497755597504520) (lf 16040927463) (lf 16040927463)) (node (lf 3408159) (lf 1044932977064607794) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1597575) (lf 3522863) (lf 1044932977870307378) (lf 1597575)) (node (lf 6936696433977169445004) (lf 8855301930079440338968) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 11953940565910645915652) (lf 1004411577950584844) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16712016103) (lf 972875385174114312) (lf 16712016103) (lf 16712016103))) (node (node (lf 1138699) (lf 3211625) (lf 8707755023276515573828) (lf 1138699)) (node (lf 15637733513) (lf 113261375242286) (lf 15637733513) (lf 15637733513)) (node (lf 1663117) (lf 1004418176765280294) (lf 1663117) (lf 1663117)) (node (lf 1974505) (lf 972875385442549772) (lf 1974505) (lf 1974505))) (node (node (lf 10805715081) (lf 107214061338670) (lf 10805715081) (lf 10805715081)) (node (lf 3557187605) (lf 109963645616186) (lf 3557187605) (lf 3557187605)) (node (lf 47834326425623) (lf 882810542942093372) (lf 47834326425623) (lf 47834326425623)) (node (lf 16980598971) (lf 945837291111645204) (lf 16980598971) (lf 16980598971))) (node (node (lf 31337759285257) (lf 16913031292) (lf 31337759285257) (lf 31337759285257)) (node (lf 1548349) (lf 136354072559706) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 1044957723190165586) (lf 1827023) (lf 1827023)) (node (lf 17249018049) (lf 7231925411090868355114) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630683653) (lf 3408193) (lf 118760543928376) (lf 4630683653)) (node (lf 1319063) (lf 819740897712701468) (lf 1319063) (lf 1319063)) (node (lf 127008023109831) (lf 1062954524816015372) (lf 127008023109831) (lf 127008023109831)) (node (lf 16846266603) (lf 8707709954294892953608) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3342709) (lf 1062957271984472132) (lf 1155085)) (node (lf 892971) (lf 102260219002932) (lf 892971) (lf 892971)) (node (lf 1062970471896088716) (lf 882798991828877354) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 68727329169461) (lf 8560136003903971360780) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 14161207443) (lf 138551552344116) (lf 14161207443) (lf 14161207443)) (node (lf 65424767508531) (lf 1116998268757901376) (lf 65424767508531) (lf 65424767508531)) (node (lf 9076798001593970114710) (lf 1004413780731969604) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 8117450179329202356244) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 972865490711134356) (lf 1080943082922737680) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 68723839311901) (lf 1004384089891045384) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 14497079412) (lf 1892547) (lf 1892547)) (node (lf 3293449) (lf 8117414162626811232298) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9597689991) (lf 3490121) (lf 129756868476984) (lf 9597689991)) (node (lf 2214830097) (lf 900805693018800156) (lf 2214830097) (lf 2214830097)) (node (lf 110514274869385) (lf 882786897200971796) (lf 110514274869385) (lf 110514274869385)) (node (lf 16980484325) (lf 1044953869933412360) (lf 16980484325) (lf 16980484325))) (node (node (lf 3154239499) (lf 3359103) (lf 8117513259410799607882) (lf 3154239499)) (node (lf 96218744414351) (lf 1080977167783411764) (lf 96218744414351) (lf 96218744414351)) (node (lf 16174932169) (lf 1004411580500721714) (lf 16174932169) (lf 16174932169)) (node (lf 16577880247) (lf 8560235083095773691916) (lf 16577880247) (lf 16577880247))) (node (node (lf 83418980840616371454885892) (lf 12885450816) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 31339772813337) (lf 1135017065582329928) (lf 31339772813337) (lf 31339772813337)) (node (lf 67626072694859) (lf 122608700784708) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056879) (lf 118757188861972) (lf 1056879) (lf 1056879))) (node (node (lf 12550627467) (lf 1134986279256752144) (lf 12550627467) (lf 12550627467)) (node (lf 532543) (lf 1004413776705437704) (lf 532543) (lf 532543)) (node (lf 958565) (lf 129757338304620) (lf 958565) (lf 958565)) (node (lf 3375385) (lf 1062968270724628522) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9739988966106397196292) (lf 3424599) (lf 8560181066288524214332) (lf 9739988966106397196292)) (node (lf 827445) (lf 9298275991627431346204) (lf 827445) (lf 827445)) (node (lf 1663051) (lf 1062954525352886292) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 8559955859918876213260) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143082815497) (lf 13087408144) (lf 120960775520348) (lf 18143082815497)) (node (lf 11289668611578937106450) (lf 9150449851752004452406) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 1089990970954113218) (lf 122608834625592) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 141303956185305) (lf 765693304271880212) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 5838659603) (lf 138549404860500) (lf 5838659603) (lf 5838659603)) (node (lf 94902964506261946789871642) (lf 136353267253326) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718605853) (lf 945866978798223434) (lf 68725718605853) (lf 68725718605853)) (node (lf 2023663) (lf 972880884745601062) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736230924) (lf 864774695634239512) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 17248559265) (lf 1004393985764278284) (lf 17248559265) (lf 17248559265)) (node (lf 16040911047) (lf 7305577260705321746440) (lf 16040911047) (lf 16040911047)) (node (lf 3522847) (lf 8117414167024857743410) (lf 3522847) (lf 3522847)))))))
set_option maxRecDepth 524288 in
private def p35300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2043d3c803082f23443dc410d882e20243d98853021a1e9c812410d821a41742f191948f4f043482e85e52066178c82f82c71d5e101402090610b9a45ac7908049042e466c0b7470b8092085c0b74417821a41742f29033008241842f1905f0b9a16e42d98281057e45dc42b410d8c16043415184170bce417c2dc85b3057e45dc8a98fb0882f0434715803320c2182c2e685b90b6a17a4385841705020cdc19983211e4240947f98139062a0c4c1c281951f620af47578049042e059c0e182710cbe0f6a20bc10d1c5640cc22a8033082e412420485cd23111c2e0868e2b2066115430585e90066105c824840920c2173432f870b083640fc23e884d10a617c43d587b3113e202430b82810d761af45af470b8b6e16c403791228e0f1c7c3c445ad8e161dbc38344a18f321d3a20bc417093240ca20bc4150c1612742f4410d821a105c81985e722f5105e83084a10d4a41442d685ab021a027c01085cd0b6e16d4406905b0a2a45f420b884b0f4e21848b78eaf016645fc824480d901a126c8245181a292212a406c10d20c2128435290510b5a16ac04f80210b9a16dc2da917d101a212c3d3886122ff122c2aa8504a2df418425086a71fe60434010916f20be45fc1608fb0a2ff460416490248943128482f85e72066101408690610b9a45f4406884b0f4e225c8b78eaf016602c48248fb10c72468a8b7c5cd20c204342f3903322fa203442987b31012466401085b90b6a0af47d8828105860c84812917f1fe52036202841b00763abc057916e8f5f16dc2d88465088d12868bb810da0c217342dc85b7101a46848ce90330bce011c82f802b021a3c8401e91a705363de42f991851002201c3d387af112e22ec8d2905b0942102431885aea34f1a943539051028a3fca8d2c7310a321b22250c4a12091043640685b90b6e467481980470056179c086905ea34716bc2f9829b1ef104366828d09058e3abc162810d204946862dc85b7066e0c847908ff3008a04e4015519d8082101483085cd233a0114790833722d6467e42987b310120a028cec041101a41842e685b90b6e00ac8cd88530f662024140833706423c8409c8ff2a33710148b5841f1e42143c09d9050a32f09c40df518d84d206fa086d18f042e451408680d2901b203401c8eaf232e463481251998bce01048195197901a010481985e7232b0b1482f519381a608041068258a323018402f800f231e45461c58258914f2304453480d901a45428c6c06100be003c6828d092319463e109811501a5463608b80d30426081c12c515180c2017c00d800f20c217342dc85b51a0a3424140833706660c8479090251fe60c541c283871f62096415e81b3041e45447575185a0c217342dc85b30bce417c14082bf10af0b1419091851f61203600d805100ca40fc42b90330bce417c406918b857e3ec242bc8090f66214c40087a710ae17c420390610b9a16dc2da844f086a107428e850f0a064142406c5b30b72019481f85f100c63de440087a7101a014414582cb0569462640487b310a6106a8c3c26904e20f428c2c2b7204a0e147f9517d889a45f28c1c6e5032a0d5a8c0c5b90b6a45fe1c28314a2fb45f482480bb01663ec415e8eaea2fb45f48c0917f10a61ecc404884b0f4e218420285cd0b62027c012801900223414684844f08aa40fc71584470892130407884890c723ec405c9061024202740c5828104b20cdc0d98f20a3033414684803b007e00d47578f211c5645c60579170a2ff418420285cd083e45ac28a850f1e42416c828918122fe40fa8c0c0250b6a008428281e10a0616c400c80111a0a3424223853301e20964108816ea2ff113c8bed05d0bc645ee8bb905ea2f32184467884aa2ef0afc1638fb101623aba8bac2c71d5d45ce0128011084d45c600c8011015a04648b6809ca2df10148b58f21004200446828d09082e106c28a803b006a416c7578e2b043202b40b4916d836606b412c516b8bba00fc28d841ea2d31ac43948314a2cf144c096815ea2cb1b940ca853aa2c7201c3ecc8ab0fb145860bd86cd03521be48afc7e3112a232a0b8c71d0ae505ae0b8801302d5457605880d2a2b711e431691598dfa1bfc3c45157881a11cc21351558162454e16a82b4a2a3059c01091450236034a8a2c137026a0962409d14510191d662cf867d09ad1d5e3ab876d0eb11ede3db881290b72044449885aa29f1dac34488df229b2384456514b919e21828a4c7a710ad451e42b9145919e22728a1c02102dd45060c5825890f31ebc43c513f8be210ca89ec7ab113d21663d58858a27710342135139881a11bc21351378f1a1a22407c8d1101d44d609c816e90d31ecc4345133919e2032898c13b02dd1f3e45a87cea25f063c0c9802aa25b06440c6802aa257061c0c2802aa2531c740ec857295ff036c08443f787be0fda50bc1390625283e50b8aff06da0d845074aff942e2bfc1af8a20942f0dac1ae8369142d449e13b82df05612c5e1d48b16a24b40cc2849050a247112426c844aa24308fc1238224a23f09a40c481c2a23b09041248224a23714542849058a233113c22a8e4ca22b09dc2de830905313fb688a8fed065a0c648015115864a445288bc7750eda075c1cc4fed9fda4456199831d1ff53fb67f683212059444e033806b04b14446024816ea21f00cc01e80391bc1) (ReplayFast.packedGroup 6 0x231e1f291ca91830f7c8d048bb880a46c245ac4052311203601f880c880f101c89f48958086463a449c27922a90fe61ef83f885a30f94168448d88121232444c26715fd10be203842e886b101c21a434987c60d22169c3e505a50b361f282cc8913102424442cf87ca0b3a1fac3df07e90fce1ef83f287e30f7c1f84849881e448a20dc4050835107e202841e89ef102c27b4431880e10c2219c407086510de203843689eb102c27a45638b2a158a262c59909891fd642487f4908f21244234839909220e240fc849103d1f9642487e48fa721243e9423b912a08ea3f8c8950fe121c644a887090bf225444447d1912a1f4241dc89510bd1f8e44a87e2801b20ec006480b9076202a3e3c83b0f8d1f0641d87c08f63224c3d847c591261f12459c8b51165206e45a881a90ff231c43f48ab91ae2352443c8d7110d20ce46b88328fff23843ff47b591c21ed2442c8e1110921ee470887a90db2384436483191c220c2412c8e11049228e45588ba912322ac448482d915620b20e8c8c103a1223e460888e90cb230443247c391821f0a415c8d1105516be46785ae8f4b233c3d24875919e21d23b5c8e50ed5226e474876a9133238c3b5489791ce1daa3ffc8df0ed518ee451863a8b5f225c2d747fd913616ba3fdc8990b5d08ee3fe823a8ff31fec11d47f58ffe08ea3f3c7f904751ed63fa823a83a31f9c0e8400d8f6a00323d8c7b100191eb63d6800c8f531ea400647a58f4a00321bfc3e106fd0e061f0838087070f841c145618b2a1582290c5970a41148e2cb85228a4b165c29244c78b32131a243c409090d122e204848a890b102424244f9881613e2902c279240938161f48e04884f103421341718b3605c28e8c3e723a146de2ce91b6a3d309e48f451d387d2474a8e4c0cf2391477e20991dea3331acc8cc516b880a45aa3d7c0650f5d45a613d916890af0f8442b47b3880e1eca8abc5e522ad44a62c6912885cb0fb417244d78b3e135a158c27905610ad613c82b4856709e4159456f8b3615ba24bc411092d285e13d8a1686ab0fac1aa435987d60d621adc3eb06b513fe20984fe873b0fa41ce439787d20e5a1cac3e907290a6613b8298856f09e415b5127816a449a187c27b061d0c4e13d83128a0f104c283450188261402224c40f089114fe2ce853e8a7b167429e453b8b3a14ea1a9c3eb06a50d5e1f58356862f09ec18b431184f60c4218ac27b06290ae613c82b88897103c2254447881e111a221c40f0885111620784448a0b104c28245378b3a14da29cc59d0a7110061f384008aef166c2bb45738b3615ca2b8c59b0ae115d62cd8574a3fb103c8fe51db8826476a8e1c279238545962ce9164845309ec114518387d6460a90ac21b02d51f8646387e0a42708d40fa47f78fee08ea77ccef91f2d48461018258a41f00fc20e520d9052220644a8880904f231c413520b80ce0962904c8bd0d8d481e0eb821e9f131b1c20e88bd90a622f277bcef71f11481616b80b50569480e3ed88bca40318142fe8702a3ff018c037847ca3fb01bc303844a81df03cc077802a883b101420e51fb87d61b6c0c483569f0b3e14289850f1e793e167a7851b214d3bee38e858d0ea5140e20985029df33e1c28d8efa9def3bdc77c851b1f093bde289850f1ded47e60e481f8a3ef146c28990aa8fe721243f951f5839e1c5c2778560a3e709bc0dd4e058e3e0e5a0fbc0c522a607da213c047084d19c62ce85488cdf19c433785ca9bdf0fac0c48352918b231c4624de1a3e637bc0f881f31bc137be70281ed1bdd47ce6fd8de703de38ea8f8c2d5056543d67b290b90a2243d28f7c76f0eee1d3a7c8c405007e05748d6841c8a071acc2814f899dfa3e442888f88a3db3cdc841851120f1140e0a28502a3d711f4264844aa3d3104432485caa3cf01248ae439987d20e628f2c23d048e06ea8f1c24504a606ea8f0d1d704d2091c11151df827614128eec59d0a99476e2cd859d09fd476630286010f11475e13481baa3ab104c09d8502a3a71c7c1cc51d18f3610028e7c4130a05228645087bf91261efa8e6c26f0385453620784670bf6111a40ad14d1029472e06d82d2a39309ac1e6858f23890e6e1f4839aa38f0fa438f839aa38b075c11251c38c9202ec15b51c18f161aec39e51bf8ba6185a20cc405083146f623e84cf0895433e86790b108a642628ddd12308f9433e22a8451219d2b3e4f280c514f52ade22a85d30839282e5078a0b159e2ab41b78ab6959f0d8c1b38ace9417283c50589fb06ca27fa8dcc7770eda1c228dbc18b0a7546d601d91b0a36708f412381bca363176420f48539126214a8d7c23d048e070a3edc8930fb5203620281ef22d620348d6c8550fbb20ec3ee4e699cb239a42878e46a35716ec2de872aa353055c0fc51a78cd20f9406d82d0a34b235446b88aea34719a43288686a3431e3c1fa519da2de1e5c3c4519b881e167c2ce844a9043233c41041c58bbe176c85f41c1838208fc0e25199828a141a1a3c3e3068d465620b884ca31300d420d5185805644b41858356a2ff20f48bec8e110291fae46b87eaa2f709c48bbc18b038545be38d87190b95454e11a8106913f01248a2802a90c3062413881c290af1c5c0e7838084531acc0a28312844f089c11e8228901b0c8c28d812b02bd1ee62ea82808f6717d402e84348f57)) (q (ReplayFast.packedGroup 6 0x1f6c4ff8c4b2692057428d8cae9783113c2f891be97570fb41f382f493ff32bc016934b191217840208281100220244298807194206dc5e092f1114620840cc8c8b0d4e27fc2268451192e1a7c2fd8bab0dd2151436384490a1e1454007801b193a3294898858b0a012eae2fd8af10c5a16d435383e715063274099850f06060d945634a838a4e47524ffc0410bc2107499a850f00a2016464e8c9713fb149c23389fb8bf61122495c2a10e110bee09d816c81bf11d4213407982420272016c3eb07ce322c50587750f061c143818079005a01048ab8c9080f3322c65783eb07ce282c3ba87830e0627ec9a68c4b0c5618a49a58c890d4e177c37482811002201c45186c70d8601e49a28045192205b4287813b193901e63968c8b269632245d583e907d60f9c5e0807915562ab41d383d3191d01e61f483dd07da0f9c19f8363150624ac55d8ac3159a0bec38980790cd21e343b587a51036037c16949fb87d60f9c50586292696322435385df0dd22eac1f483dd07da27fc4fd89fd13e6282419f86690f2a0a845e080330502201c45186c30e260e9c99f876b107a206c1fb822f05a54d361f583e714164d2c64486a70bbe1ba401e8281100e228c363851b0a3232442558ca4a6970fa41f583e7061e08a49698125193a312c6578513066e00f42ef82811012201c3ed88a302ba4d2c0cc86e91416322a23bc47726894d2e1f483eb06221a8c3638caea6930fa41f5812502560c3c6445347a2764d1402681baa68b179421353438cd21a1a9a0c3b911814cfe1f087130ffd4cf61d381830da60be41ae83471182209441e533b8f2a491e1339246a673290c56c83b3157913ee2de844709f614fa942c6b125094a260739288a66f08d408453358066177c196933381061e9e3d38280a663015c01a8083232a1062997c1e30e5215ca996c0e901d600aa995d21f07f14ca60e493278e260e02992c6d303060d22939c3c7054e49ca991c17b0d9a148a990c827106922664198898913f02c413c889ea63f15fc2be8b90a63b0d9c0bc86cf06914c6e0f881f31cf54c663288742a62f065429f53158d9a1bd2989c1d3043d4c460a1813f04b14c3e0228168a61b0fa40eb8258a617075c1cd530980fa4a52948d11525214c1e14782e4a4cb4994420522983aa03c491452c983064b22982c3a3247f0a9c91f53038c5a0a8a980c20f22894bfe9698feca5fb01340b652fb87060fdc97cc833107d4bde05892f4a55b4ab420d52f58c860ad2947c3cd251d4bce0eb91d2a5e306dc15152ef84ce469c3ca917d107a0fe28d4c1cb0afa46a2976c7172571454e12f87d10fe2454a3fcc7f9020d4bae02180d2a5d3015c14652e780fa06a2972c647056d4b8e0a7825d03f14b86388873ea5bf1ddc36f86e523aa15ca96ec77722d20d5a96dc04501394b660c68352a5af036c8f588d6a5ab0be442b52d382720c3a968c1950a794b3e0c5853ca59b104c2088570a5730a9c8d392b907054b2e15391a6a5931b4c1a352c7892a4b160f08574a587006c0b352c18d7e055c7b252bf8f1a097c32892bd818a448a437d26510dd4aee3fa88728fe71fcc0fd52b99066205a95bc7e10fcd4ad602480d2a567072c2b052b1849215d2957c4c7098a17c493d848aa55b185c955d13d10994a1e1f49286a55301148aa802aa54f1f8442083f8a54b180c224522b8e3a48aa951c189037d237615a82b10c9223728c9d19311ad4a86152839aa53f0fdc0fd929d8fe2211294dd25f08394a6635686e6a52f074c0ea802aa52b05e40d4529383b20892948c34b06251fe63e787f8a51f075c8e3528d8ede1ddc3aa528b8dba1e22944c66d09894a1e3918399250b1ab43c452838cda0b42940c26d238949fe30b927da27a200a93dc8690ff549e606d8669224549de0e483a503f548c61df9230a4eb036c083417182e208a48e9527383921c4c1c1527184520e62937c643056545062ce9140a4db1e3c935c3f70e7e49a6455883ea4cf05940b1802aa4cb21fc292526380fa0422930c0c524b9490e3ca92428f9b1f843e6525f9016215292ec0db054e041c8d3925ba2fa1f2292cc24f0375495e8968358a4ab039c263525384be031406d86690f1a194489152518e5215da927c6d303061492926c18906ad492e06e84c708a61a22924c0db248f0fdc90f8106a48b1c8c0ed830d0739490e9119241a42e1a1a46ec1e30ae91fde3f587f68fe71fcc46e523f839e1c5c1c1523d9d260b1c7ef523b83f648e68d88106a46f0c1c1a9523583120d628a9d15303f548ce90f83f6a4631e3c1fb522f83b215d2916c607089148ae2478574a453124c05e51f18e26235c33482a7115a45f441891f105a1489e8be82d0a44b123c345c1e30e5215d2342c68b0ebe1a12911c26124431e541fb521f8fa2211290ec8b30d11486e38e8574a433199c21584c6a42f211c45c51f58fc621128f8c235070547ae3e98108a39719b416951b18f9e1fba8d1c87910a146863888560a327469439f5191849e070a8c7c0cf0441462642987faa30b05ec0d2515580be018412c513f8476225a891c1070d0e1f4e3e988b89f1317747c44ab781ba0422474c1450d660c52473c00f003605ba0fbc25f03ed2396024919291c710448f548e187d6461246fc0192321235e3c691a291ab16548fa48d1806a2ada467c27723e1) (q (ReplayFast.packedGroup 6 0x146c67844a78552129c28b85151909129e1548c4f177a129c28d8dcb043a3222253cc7b18ea28fc6428c710a1e31b42f08041005a0a0425388010b4a17ac2fa914b18c6119c29384430892130400d85010aaa159463380ab09192ef601685f317ce2ef463a8c85094f178402084050d4e0c8414088010b5e18e42538c66977b00b42f985e100820fb41f3850918da31c462b833b06320a044009133051a4eac028805d177a318c08b84690a4e1114673c4db05e92f9e2f08041063e04ac28b82811002202489987db1912079c10e81591b5e066401685f31a164eac19d8be7051a010c028805d1ad6045c234809c98b7098494f4c4fa406313c28d8cd085530aa462d8ceb19ab0fb41f3869f26bd316e6298cf1066e1dd43c1860b270a3352154ca3f17a50a16154828497a717840208bd2947f0c8418f8c84850b17840208405050a4da21bccc9d02bd0bf609986a909f10a1e05383791a3e3044143920319750a1e14382bf1a5d0a1e02085e119b2316c18f8281100210149b68cbb050e146c6984287805a0fa41f583ed15622afc54382fd050d0de6053824304960de4603821f063a00b451f833b18150de605383790576480c65e437987d2339c6a78c53063a2afc1bc8d409a9f0fa41f38331157e0e8c5634ce79a9e314c28b84b319cd353e01683e907d60f9c18e82bb1a82146c6a78aab86762aaa6a7cd4f058a344a6a7d36d19a135069018c4e919b211c4664aab95560e8c5564a3f87d20fac1f38aab155a0e9451f4d198aae13e23dbc7b710a90aae3d287d4814f029c2f085df1ab5029e05382ab1a824d3468c85110a36369a68cc0411a320cdc140880910a645aa68cc04117a60cac68c4d41a69a31b40208c85273e143c5e94d3b80820cac5e9d37705012eb61b3836f15f1158e2fd93a687bb178c9cc40a7855634ec9a68d4f175a350462e803d27624d1c6ad8bd305021a94289812d081600b41ee88011012201c43a87db114613dc27c916702ba1b1c36486cd02f61c442bf81cb04ba1e2c37c91611196015c42f823b0f4a029c2b14bd381f600f460a802d050220243df93b3022e2f4a9d9c057033e01fa9d8c3371ab54d760f380d285570fa41f592d2850f0a1c15585ae917f4d7445f53af805a4eb614182a2a74f1a7c3164d3b87d20fac9698d3aa6c31bc43634d3b9a764d349b08c6d274e143c64253ab805a182c141807305454e9e642934d18da1a949cf80410f72201c45186c70de2315a9b0cd3b00824d843dc880910a645ac9d353a98026006c03c53a780821ee49a68da71012214c9bec511083d4d861f483eb07da0cdc18783110042170c15c8c4519a20afc9b08ddaa6ef2024429841e9a770fa41f58d3b25a6356c19b8c5c9a774d346a0840b182a00b42f983e907d60fb418792d30622008462e86a30b8600f415c87b9197a20042d786330c7235542548d3aa6db0fa41f6864326ed35c608e8baa9997155c2454bc588a64e1a016cbc5005a4e546658d71057a0b1c2568ccc9ae300b49ca8c01057e12b461f4ccb895e2f125ecc081114218525e2c02d17b2332c9d3802d272a0af45e24ccb97b200b49ca9367199617549be8d70a6cf305415e8cbc97b300b414d936d275200b466585d526ce2f6420d937d90aa202c016936d19964df43dc53a9805a4e5465e82bf096a35529d3c29b176d4db6016829b006600e40208bd3095e2eda665d36d274e332c25a8dd099974db401682bf19954e9e9b68c3926da00b415e8ccba72a332a6b8c0331ae2106a9b9d373006a00bc60a537397a600ec5db4c2198024dcc61053a588da44ea9d1c5f10c294e86007913a9ae34db4016936708aa11446b8539f865a0cdc62b525f8502497c20d539d865a0a029cdc035083a465404053998d2e18b29cbc03510aa21343e0913d01060d9c8df4bd9889e11545ec539587d20fac1f6936385664d8c158539388aa46fa9c8c1330f494e3e1f483eb02720c5a9c6c119271701140db847b01394e260bd931522bf457c0d25343a6862054463537f80824dfc140538780b2020a9c2c70327031bc45785333807a067c999537da7024df418c8d18a707003c00d816ca6fb4df46785381a6fa0c841968cd4a4fb49f4309537f900644f45e0529ba5360a029bec3e907d60fb49bdc311061e16f49bcc01b05314dde05882b8978b0a6c5e253758b760a629b9c3e907da192405d82b8a6e3220444b536f80660c843dc536d853a00b29b5c63909114da63d2927f90020a024d3c5d524fe1ee24d2c9a506ca269a9b3c3eb07da4d96303806f05314d8e2dd801905314d861f683e70d3a4d7e08e82f4a6bb202c140535b8dd2154a217c5f1085d4d66293935780ca11229aac0ab0c72122a9a9c5270a954d4640388a30d854d3e40e87d102114d361f483eb269705143598316a2af01348ab5349969e0d9c57e534787da0f9c9a2c69f05e94cd640f889aa4070fa41f68c90995f0fa41f6926e99530d941b1815d24061b1a645c21707a132261f483e707a100b69a58c89005a0c646454ca58432444264bc3e907ce0f4a648c0b1056127fe22985f100b210d2016cc8b005a27fc6488c9715e2329465486f1195d32961288243191e026c23981c2994300f40ae8c9da2c60a0264bcc4b0c56323e2f2825104864d1a625c7750f061c0a4ffc02d0332178402082811012) (ReplayFast.packedGroup 6 0x155c27a84f900122d940b08bf7036e11ec5c4c7030aa10586426913d10aa202c3e0803b0ba611549c987b90c2a0584041879106da4e225b2c5ab05fa2dc45f58509007600142e9841f109621d42ab84f9024a13c431c884d227a214444888a30c5e169464e8ca30d821b1c39a832d16ca4e4c5e48bd1178e32541c28011056d2d9600287730f02166c5c48703179a11545b24ca38ba6107c428889110aa202c2c186bb0f71327602281b7192b059c0f385849713151c5c44beb800a34fc6af8beb0de233f263ec40924f6332a61ec59d0b3e17cc2f88c9523fa34e20b0c1eb01fe05840634beb9abe4efc6a2850b0aae1dcc3c0870317d52dc65b88d4897d7166c5c44bb58aba156c89f4b718f021dcc38082fd000a370c5b886f11a112e662ce859f194647f46b44b8b8b3a167c65991fd1af92dc66e18515171d219609084ea866b2fac19a8d6e85fb00e46e78005017e0bf425f8db30f871dcc3c0846d0ce31c0c33842fd85fa12b46a642fda77e367435288650ba23624052840904a61e04287841f109621d42d7862f0c721f0c66482fd09f233a409282c31a560e144678359061d1f0e9df8d9d081216742cf87c309022dc2432c59d0b3e17cc2f88ca723fa35ba3e1c4f30f4a21946b780591b661f0c5f5486580a216742cf91fd088a329c232805717d51f0e2ce81b708f6152a3ddc6430cc118ee26288710c751bbe2ab8b8489e3155c17e445f82720c520b0c7bb0101039602e85f50865001600281991b6d00169e38d8b02c218c422f8d5301ca37142788d9f0aae14240018dd90d4a13e400580050916157e8bc88ba800718c443b887910ca21442458003117513c60728dc502c2117c6a9859d0b36104c8cc8ced277e31f401f8517025622ec42a87dd063e0572072c16108be354c2cd84b3187a03942c884f10f864f2c63e44f18b3603942c881e708be354c2598c3d007605842ce88bb10aa1f741648d2d043631f48d6815b1b3e049428040e588be354c2598c3d00764f1c6c580a502c217643188b99176a164c3968dd909e222ec4258851109e452c45188a7091633ac32a86671a2203946cf86a50abe1b0436686ef229d039622f8d5309e205842ec8b990b3a166c2099199277e03946768c7d06461b22278c51b0a1e13c463e445f8956117c6cf8dd902c219349e38d8b0ef61dcc2cd8dc50e9e142c2ab84b78e622e2a22fd3bf1b6e094c2ce82450b3614048ed80130b6a44ec238846d03790cd62ce859f066905860b08c3d096a375219ac06508be11120b0cdd51bb205846e28335096e0cb468844b7a77e367c25b8d530a1e177c01c841f0bbe4efc6cf86a50b36214445186c905861cb49d88d2c866b376463e803727b6367c19a87d910a245ac64e4335825a4f6401b859b02b60cd40f38d2d0e9a16429edd3d90b3a166c20991990a0233b40928323096e05746a987d910a245aa9ecc51b193b12dc6a941619baa058401d84ad1aa505866ec8161095a327427853d78b7a0c4a64ed3c71b16155c6ec8d530a2a166c5c2416198fa07bc28c85df066e32740b04c6798ce21528dac59b0b3e02ec3248496a35b00dc096840b0a2246b48da53d58032034a278d3bf1b3d03962ce859b09e21a9c6cf919919d9038607080e50f494f4e1c283d2a7a316742cd93baa79f0e141e853cd827205b26dbc7730f021c0c2ce854d1b6d4a0e0739282a78b19742754b998b3a166c9e293cd1b8a2e649e793bf1b3e155c2848d8b0932354a9e7cc7d0a3237629e6c4ab1aa64f143e18c7d277e367c2878dd8a797086c1648d2ca79311a49da53c7893e127461e82c71ba94f162ce8b82a35b46b40ad47c38a3637623ddc7c30f754f0e3ca866704ce4f0690e83f891331c5c44c92d4a43b48744215269a4d21cf260fcc1f18794efe2ce859b277b04ec28053bb882646629dbc74d2763086c2c84c1f80824edc2e9841b109a44f49d88c1f181d4ee619b8280983f1bc46244bff983e47f45ff53b78b3a167c2268455089e2eec60f93b580ca11129d8c5d30b3a167c5e08c1f23fa2ffc2f98617089a1154222806517754eae39481e3073549ae3c7871124d548b6037922ca73f1e7438447078f321c1a9ccc11f09d54aae9558614a70b4c448e7537786ee0ada9b6c05d0515332e0528ccaa6d30af470d4df786420cdc6fb535f8b5613e298bc5fb088d4a7e18a91618b860ada6e5c4f7001210d219ac33503da459a6d3c71d0add35ae16a92f4989f313c18240a1881604c405087a49ab7154c6a0879d0f11353e0ec85769a83154c36c854a9a1717cc02b828a99d702946754cf98be2114c02c843299d718c42444cdb88a64342644c71f0ea131ee2f992e898eb17c4229861698db203c3d44c678fba0572631c51d0dd2153a62ec6e5262d315e01c80331bd1314e8d1841e989f0aa41404be785020a344078802977b1784143c04105010a16053828519b6317401e831f02560a1c6ad84a78bbe1a9c1408303055320844004287814e336c016833b19f10a1614380a7005a01042f082a9180e2fe418f812b050a3004605833b0502200489988210606169c35186a9051a309c028805700ba2edc60d8c2d07d20fb423485270892473c2dd802105710a16095831f094e0a1251fc7b510790a1601683e907d60fb45588abf050a2a1a253c51b18890aa615484a718a6)))) (q (q (ReplayFast.packedGroup 6 0x17be9d084448b53085c95a45a1807a4ee227bc5130d8d105e41085af060a18bc9bb433d842e05aa070c5f10be62d845c5832d01c10bf62ce859f08b6110a0f5c4170fad066e453865481c317c42f98b990be617c40708bb10c16066c0298b5300662e24098419d8a1e35920cdc7730f02182c38180e10b3a05248f1854c81c32dc40f585f1067a0bf42f98b610c1619c461e93d10be22d946b28619007a04b45d785ef0b42169c2d485931752113420e8f91109621540ce819b10ea1f7427c84f702be14940e588830fea03842cf8ada975316742a54b7183d64f442f88b651aca0cf417e8619007a04b42d0860b033205743ec88510ce2107c61e467188ea04c230cc5f10be6144c5c5433d836e2dc20f5c1eb05fa00f40f582fd0be617c45b085a10bd616742cf828110121efc19e91fd16ca2f0c0cf8bb2867b17cc2f88b610b420a04401913d100e20b440487bf0fb6200441081eb0ce20bf42d3859d0b262ebc66f812b060a0c0c19e8ba91762067c0ac91dd0a960724374844d0c320dd404393330f2a0e9413080d9147e0fda5d4c5f30be20a6c64c46718f021dcc30591e3013619c20f5c2530f020d5c2f985f10b4217ac305814900a62d4c5b88199036e2ec4019828110121efc5d98c9903d62ed422a8ba8976b167c041808700a203ec14c82eb09d507ae2f985f10bd6182c0a48199036e2ec40198bb31932014c5a9844d0106014414c82d519860afc25a81ea976716742cf8443233611340288082976316742cf8bdb23fa2f0a5c4c44d0b420a04404885317122ea62578c3c9713168420d4b718c161dcc2ce87810e0615325b0c59d0b3e33fc8fe8c8c96a716742cf8bfe91a304e4409c04902d91fee020929a8fcb185c409828a8f8702c415a4715a3fa0a8a376c7c110b91bae020925e8cd7307c60c405b80a62ff402d84b51905016e0298bfd0dd600140298bfd0cd6016c376466b8e2a321c335800505fa175420487fb10a61f0c63087c78082106a3e1c053095e2ff238ac6310c6631ac8da8c508ddb12bc63046eb893e31aa335c59d0b361a943538c6f2776315231dcc05236a309231bc21707b518d6189839c8c2b0da40d291f507e916ae6c785571b4915662bf8b8483d716742cf85f30be207aa25bc02102cd016e02d844f18c9014e02991b5096e13ce16382bd199d12de24e8052890304e40b3443388aa22d20f5cd7923fa32b2029c053058e345c00287730f02377c38186f1065a2bc20f4c455272d05f62cd93b680a712c402941618c860ada02dc59d0b3e113422a844500ca2efa029c0050b3a164c2cf805318f231ac5d48c87081202942e8816118c200ec28a841f10962154426913322961f043e3913d18e60bf402d848b0c6a18dc0f48c6523fa2d946268bbf00ae11540f587a5237e020c146817d0dd61bc437687e5034907a66438c7918c2016c6438c7918c2145422780bf048a0934110859b14da2d5c27280c513b5016e17e85150ba200ec20f88511146212c8a48409175216742c9859b0aae156c63784132332315435381e90dd61bb42d786350902225c44084b70a42148c227805b086512de2ce859f16f10bf62ce859f0be617c462691fd18c907a635386c7063631620b0cc87000a31cc2e8816118de1a9423682fd18ca17c40f442fd8b3a167c22185eb03d331f42568631190505862ce859b23b614042da8013274904c63b987810ce1014e17e805302624efc3e18dc30ef61dcc2cd8d990a16155c256874f096e36f2098c7c31b09014e17e800516e24efc5f584050ba600ec09880531b02364c28486a5083e212c2d7859d0b3e17cc2f88c9b23fa358a029c03b000a174c20293bf0b3a164c2cf80a509e62ecc6d581610a2a115446880531096215442691492266452c3e087c7227a122c24481eb0ab607a46b291fd193e17cc02b8c7b05164cc430b86150d9e19a40bc86ed176907a62f88059098607a2279c03b0a12332c8bc841e82c300142e993bf0b3a36ac5f08515036e2d9420f8d65109a44f423d85510dd22f02098c2fd16e22fac00293bf0b4a04c46c08dab014a18c431a86371b4a05845c48be082c300ec2e98515083e213489e88550f82212c8a493bf1766164c2cf845502c203ec34e84eb08c2359402c81e9886a185c04186eb0dda4dc499141618a2a014c01d85d3083e21543e381eb08aa213489e8bb30b26031c0f4939327361bac3768055227d014e22a85d300a61c52098c5ab05fa2dc45f5803b000a174c2c98509083e212c42a914910ea1f1c0b08bb11b262f345ef845509e613e40058009025e04c42ac866b03d618ec38ac0fd273518ee95d84c483d700ec0f580ff018d15662cd859f19f22f445a944f388aa2ec401d85d30a12107c426913d109644cc8a485a50b3a164c2cf87150ab213cc67c8d6323fa326c02b8c7b05164cc430b939b0c2a1b3c33481790dda03f407f913e89e71c5422a803b0ba6142420f884b10ea452442a840516c213cc5e380e1014618ea5b0c59d17922d845e8c4611ac52f1e2ce859f09e62f1c0068d6300ae47f464d463b817e18ea5e6cb8916e118ee33584bf0c9a18ea3f2c7e511352f262d585a51b952f1e279842d0f492e2623d81b70ee616743c08b8896cb16742cf93c882c30bf45b88beb007600142e98509083e212c43a85ab0b4a1dcc2ce8781014a) (ReplayFast.packedGroup 6 0x4ec0b441d18f260742075c0eb00e1285650a8365143d4d269db9348a85701aca15545380b2015c7c55451a15e397422890cca89f282c0864b51878a2d42a26d08720e2115471c52c1a5822b32a21c5ff08854f9e2d89442803b007400c800f052a44b40384a318d7a4f9c518544b944e0dbc5b448e1992a238237dd3fd0df5512650e825d14b12c161b58b0496db1e4c3ca8b6ca37b46f42ff847ca88f04e488854458bc6501aa21c5b30cfd4a763c78ba6a4570ee491543f584c20edc1fa929d03e951061db83b914fd50ae3c387790f0a1dc4a15543fa172442422790d6a87b435422890b6a87702bc0568258a873012c06951518f0e1e14a1093ed22a150de007801101f150d60a08387061d50ce0348446a863191415a542f85f24b22a16c0b904b150ae8ec8298a85327b40ab8a06a84f11546f6541f8de243faa0ac36f283d1f7ea0a87dea84b00642234b298e222ca2a11c3671501508632282b2a83f0eec0a8857d03f1457e366817b22be1be2a0ec3db0731506e1db91a8a83300742235417812e06248e643f584c20edc1fa541583961ed2a09c5bd0b8619fa0fcc25d07ea210442287e10fe207e2a08c36915e144a61cb912907314d7e0ef82b48fcf4d7c3f3540f8cba1d3aa06c4610a7d502e31e8660a81309dc13d835483f307e40d254078bee18b2a02c0e724312f7e33c8bde8deb1e2c35c86f491331e5444c53dd82aa1af49ee5403852201c2999d333118550060248168a7ff062c04b854523994ff6209840f0a6d4fee13d84130d66172a3aec717039e158237dd12f0a791bde37d875d0ded4fe60ec8504a7ef076411053f58d721cf29f9c0f904b14fc62c48574a7df0f343a853b18a7a4ec429b53ed816a0ad29f5d1cf0aed4fa65b78b5f0d7a2b62437c0e7030621ba9f3c6b90d76280a9f2c6bf15e14f8e46288ab27931aec9e4486f88561b4c43753e183b2162c2ba53df8b1a48ba9eed15f0de94f6e1c282b2a7b3008400d80f886b706541ad53d58306148a9e5d3d5279629229eac14f02a22b929e5c15514e122661f188988ddb01644ff86ed01014f2639d87630de94f1e3b8877f0e054ee61e5831490df21bc26353b786de0d8c58953b1831e1412646c02103aa32329d2c179068d433e2ba856f03ba473a1a4c827069106a686781a88f4f1e9c03f539b8082107a9ccc38f04b14e5e3e18fe6a71312bc2f452b7a56e069239bc7370e66419a5e3c5b90b6e2f1a9bfc5f5086d4df60f181db0a094dde0ca8358a6e3006c04e536d88a23f4a86cce6b2176114486c53618bea4db2991c141264537de443883e8fe7072c3f992e083ff3984859845121a107f66fb8e09063e38820d5c1fd045607fa0d3c1ab045a069a0fcc23303f14d7e4138346a68715dc2c85333904a4c92998d33115e22ad41b38a08a6634cc41b6836114294cc6589835f14754b0650f836d169d492e15683d2a32b02bc9605119808e0272736c0610a7d397e2c4874e9ca7078c1ce47e3a32a021a3d6c057249507461fa88cd0df106a672f91191c89054e7298e6d089e392a054c6bb0f1603742cc82630dea232c46187e310e208ec99f87ff034a06a4262812901521c440a7815300ea07443d6532980da14bc2245323870e0c526c7caef14f22e346c78ba4a6333d0463e8f68a6131e2c35d86f4a5a3003c9ea52c1840e034a907c011241d4aee1c582b6a55710ac292529ba28a059a84fc45308aa427a948c6f1220949ee01080d2a4ef0a3c1ac525f851e48d2925c035249511ae2358065262d492e0409249a32a22d291cc1d7073148c646288b0a4571aec1b5902c85c30b8433f520f80320272906c13d062547c60328446a35b1a9c0958304a3374aac20d51998f6e106a894c0b9056923862e388e09f2317449b04f0f807e4df2253c321094d376633493429bab174c9bf4dc586564cca6dbc06b252136ce3c693189b4b098c98443b1876247c26cfc2672491363e2c092c0993b17dc64e4d8b822e4baa5c5c03d17152ec62868bb09767174c5d94d8588f64e62383c3e90e0d360601d841e9af3099c93a47c78bc21f1a64ac191192935a61dd922298af010462b4d5387664ca269fc261246134e62c4922a9a5b166c8944d1987a634461ed8cff83ae0e72219c5d3086533f610d816e99f345140b74ced808a06dc0b64cdf8ba60a1a667c6e525a1330e2fb85f90f110d1e36783468ae707642b94cb3a19a430c2ab90c0995b16fc2db862c994701b42224c9f848e08fc11044fb8036063c27d4c9d8c7a178c2e54c9b8bfe111a64cc06904b1325614a8358991b05b41104c7d8a2a146c7b04c6598ca0c8418f8f4898cb3c3c19b900a989b313480f83371e293136190831f1ed130f69428314983f09940d24c0583061b4c1ae82f90a46483496449a384c2099c13289a290ef223c43b4bff954e036c4f24bfd89de15f47a84beb8cce037442288430fa221c4459924b02112f7e33a85ca97b719443c6868697a3037433384c6979b02c415b4bc984da10025e3d12b03752f0e13080c501ba48e493b4bb58d4e0c0a5d9c44f241d2ec60968d18975f04b46504379807a0de25d4c21723cd2e661c282b097170cac1404b8985aa0ac25b8c38507b12d962ab935f19952d862ce859b23b614042da801322752d4e2588d588faf14646e14671879a1d4a30cc11d23cd)) (q (ReplayFast.packedGroup 6 0x54b443b84f4aa5b1654398850b0b0554ae059802a822b02bca1d916d022a26aaa94c7310b05549e2cc85950c621212217c5990b2e10ba68dcb8b1a3554960528486aa4707bc2c25521890e22368a5888caa3f04ec01551cd8d520c0a044c08923995476318848a8fcf00bc04041e98be6015c42581e922664ba2043c545010d049e094812702561f9a972c3eb0db61e22311c06f25c9186e311861b0b95546e36c8702a227444c14c536d866e0c847864fc788aa4db2709cfc71f96114c7094103846e040a9f4cec91da2113c77252e58c0e111a5aec6e10a7926861c692e493034a14188497da7d24f9456986bb16b924be497898113421af449f492fa7ca25f435d892ea7cb1ae49f255198d5e1aac3c448cd84ce1e4c46683f8aa2f097c1e380c503f5545638f839c8e731c442bd8738aa27099c95ec3bd07ed472e12f92bc9a13039c8e54d059a12341412c55118bc618b2a87c7eb107e0fc2a86c6d70daa172aa85c3f9046e21043f092e69b4b099c1b192a71b4954263b2873aaa0f4a9c0d2532b84ce4caa918d23129054cae9958108aa0b1b6c92f52e784c64b9aa81d1f528fd54063cb874ea9ff1d9c34454fd9fe60c8483044fd8a6601b422440878db214f2042c4fd0aed00060438001010953ee2f2913aa9f3110ca2194f78c061e22a7accc30c5946ce8d98220a8c3179c89d5047a16a518473149c5938a411a87cc5090a2a43e2a79c16502c60fb4077825903aa499aa78c27705c953be8e182e4a9db099ca5a54038116500aa75c411081a12fa034c069088953a63349482a9cf327c0df4beb84ce0fda40ac2670f2a2fac1fb46878cd21a1c40a82d2a9071e44a4154e5854e533a99ac59907ca19b499a82d2a9c74cac08354e1831206ea8b1c03d0502458c0ac54df854206ea981c2770b8216e498154dd8f26491a58bcb17076a0e8c55f4b17962e2b1aa6dc6110df152f6a5e90bca8331704a0c54d9a9b22b0c1de8ad8a9b30ed41e18b34a9af199ca5a5233a466042a99dc0dd26755356389822aa9a716c42dd8660a9a3097c1e380c50fe52f9e1b4836317cd4bee31f866087070a6c0dd422b87460a9c3ca866904560b44117823525f508ae40b917d106620f41c1822b2441533e9419289299b21c440e52418f2a49041f94baf8bc214445d7546f95ca2b1c4dd93c315b5434e881845321a54edea3793b6a9972e745d2857f14f14ece01893b29b6f04f46db42e18c8a0b82a55c219295526be13189aea88b1a34a2253a586ce4e9292ac66d24a913ee36e84faa7bf00cc3dc53778e3a4f7a979c6e526ed46f61e692f299530d7465451bba8e646ea7e1d473237939b60328e6c9937133c64d4e8d9d163f0a4c8c2c7057e3a324c4c989132213bc4bd4e8b858a3a2aa51d4a31de13a2e16382bf1d15532605c838f02820792a63c065193553162fb867ea98710e466754c19d7e0af47e054bf8bce109aa5cd1f507e1223e2c1884f911e213a748d4b905860aec748850f1d351bae2f086ea9d8f144c76354bda1f214447b454b985760b0c746523da47a52e290bd21728fd0b8630082e0a9773ad415e8fb6a94b0b1ca5254b99fbe0af477354b78bfe133c33f549194a25242a5ad217244152ce6f284551d4d4e1628a841e9bd737ac2278df0a1b7115422890daa42f485ca3a536b81564daa72dcebb057a3ef23c3c5150a12396a3c2c7870f0a4e12a58c1950a993c7e78e8f290a1e3c7aa57c5d50bb6178485d54ada95a146c2889058a95b40ec28990309c0352b46fe8e010a1e3822a56d4ad0a36144472d54ad9c96144c72146c98d4e1b22a55c049143d52a635286c8a94f154c2a4818b0a7d529615f8de294230d9450854a3857a3f9a9b4d3691be51eae02b87aaa47b0afc91e54a180ae176c3d5c0330f560a0245ad12b03851f8e45a80350fc5527e15d9088a1db42cc882850f21d9527601f851b1f114dfe359937ea93700f46fe54998bb60a02a48d49114b1525e15f8e10a92b0afc7d44b15874a2552527ca4f14aa0ebc58a54718c8a19faa24d471289148763ca921d2445524e23c82a2a9230ebc58c548f8a8645da527c3bb0746293a0e8c26103a152360dd948b8382062c2a44af786ce2bdaa44c2c71d7d3f0e76082bd1f85521e9888500a90b0a9c94154838c221a22a40c265120d3d467a8850f1e7d1eb62f087aca8ff1e541fc547d961a0d8c51a547b854e0b3a769c4511da551e613b82a286ff0cec1bf4a5187760e8c52854778be6269a066d2172441032606480cd22594d7e702935f23a551d63ca8686a8e7103c206847ca8e3099413089eca8df51bc1d383bf14a151be59683a514f9158638881cb0afe1582a36c4511d9151ae123824f017a44aaa34c34704660e02054c36d0d9a05ec054546791d23172a32c05d0519515e21c853e887b10f429f542b8f26515a9a0c0dd01b62a7a98ac6bb0f16099c1b59341119b233498a49af84ca09744d7520b8f0e1e14a15920b053146c68d88102a6ff051428249c59c66114481d41d18d9e0d940e849c180ba4dfa4d5c043013926964d589a506de0d9c4e049ab939e26ac1b189c4a8c71aec35e89dea8c31144869545f875a293aa2eced108a63b929d1c44f2745516e2278c64a8b300e473d54578f162d3282ed03f20ba113c8195455808200f479e53b794b22c641d98b4c943f) (q (ReplayFast.packedGroup 6 0x1ae48335507881e104c62e894b12c21e3c9f186d9121214fc132836302f2091c11f82230292541aabfc40f082613bc862842b2afb136c4b855798d3a55e2abdc413081a42a401490b90a2633b479f5579aaea1e643aa871f004a171415b9577aaee423c15f8fbeaaef0aec1628fe2aaeb4b34206840f0822104c4c785950af6267c3cc865d097e4a343aa80bf019e136c38f88ff12e2255406e83e1039e0bc44b082670746041c3fc92470f9205cc3af886d0a7e131c2158986a59b07649665573881a103c85b8e472137114c84d496d881e104406d80dd12d925ce207841302f205ec4b9475981ee1d624b9c94518ba25ca4b6c96d0eb2247aab8c2eb056955be97c8856aadb09a498653f784d24fdaab5cf35066e425aab4c1892acf0d6430186e526ad557e3cb854b0e11553e30186d926ad547e2608488a9ff18f431f8788a7e750ec9f94f139ebe0c8478954f1865a0c94845539986964e62a6dc14522c94a4694891009b3b1e7c6ce4a8f86be2a3aa56c26929e606faa54c18f0a7532263cd8c889db73b6c2878ee8a8d30ad415886470731125e2dd8496a8cf174c2f9919a8ff717843fd542d91d2460a9f1c18b0db2151429d431ba34a1a0a070c6a7063603821adc6e506b54db613894e0a6430eb417c92d526424b229b3c60723060a629a7c019002201e2919c0bb0c920ad2911d5190a093c2e2d993a69b7f16f42da862c9b730c8419983371e1536be6d7831f0662400a6d7cf37063a3c626cbd0910a3641ca694c5471711341613383bb018a48ca672d21f0209331636694da99530e949114c9786c6485a3f9c57f0fe531c63cf954e985b519c8c1480d901a4d3c6dc480d995e331440687e509760af4616480d901a36fa45dc5151b0120369a78db907da20346388c2d25ee331445d82bb1a5131c69a78db9195e0af4662480d995233949a78db9082a31c4142880d058636bc694874d192d32a61f483eb1b7e32a419b92d318e132a69a68d971b7e1a9428780410bc209441f482550486092c1f583e725a60c3c638812515622b1c6548d04a69f0afc6629203058e30b2953c2a103854a2e2ce928aa4ff4a1418b52619fda2bc2908d14502da05bc0d79210a39b1424117519fa69228ea117c5e11b01042e022951e820b0414117810a8df31e444208843118a22cca7f86f88feb0f8c0bc87f49f9b12d43aa4f1f8ca25342412c3ad10493b363cf8bc89d3309b41e791d09b9f0ac405a942c9b93036c334934f118d367636d87089b13097c9304d6f8ace13fa6aacf270a2240e26a6d4ad1e3d34ae9bf8c5c9a3f09949534d0f82664732674c61f0c4a172a664c2bb1d3132f62e085b90c59329e9b69007063e3d0a645c5e10baa40da63cd03320a214447904c6d8b7616cc3164c4f84f253c261bc6db2469305694b821e9713026c0e0499193223f3415e8ecc90df31b414547e58fca21bc14248bda3ea069245dc3e907ce322a3f2c3e907ce1f944378d1f19163052437c0bf058e4d9c6578d548fcb0b1415d8d55195e32f2235c4c908d5185e08b89aa8b5f45140228cf902da08148b6441784ca099c4d443358cda21ba181c05d0fc903862f9833b0c2e22748998821051a00241814005800a332415f82bd2abd00166e785df236a362469588bd007a0cdc0028c37058e02946e480e11a9a146c8cf8d8081c3190c19b803d27c651a42ef927f236a362420488210f4a03844678ca700ba015c19a40e186ee0e141828ce8800b373c45e833727c634ac8da8d89081251a42ef80b11176038467485af1042105c18285eb000a0ddc5c48ca68b5f0cdc01e85df24fd03860588337007a46d46c4840928d2177c1c282b7056218bc2dd82d5194e00142d7927e800b16742cf80e10bea00146b7845d088522ee0588dcf117a0cdc01e8d2b0bbe353428d8c4f19d20e140b088ba989f22f46e7851b066e00f49f194690bbe313c45dcdc9233e22ea627c337007a177c0b08377189d22f66e78d2b2ad20014ab3864318f2177ca84872d096a30dc2568d4d1a1e22f49df8d9c917b143c6c088bd2951343e1968d0e917f177c45f94a8aacf34ac63c8dc9058e559aab4cc790c16014cab3cc372acb02c4ab1c2172ac3047495a4d2b9a560b0c162955f986e12d46e455098bc61a6433053e3825a04ac9f154698d4e1a949f1cce927a23672984c78f0ca2542492048c18f1e0dac460884127c620fa788c12d0a261a9427c48c391863c642878f109187146c2889012904b0d8417c86cf0e2620944619308904b20944189468aabb15ec46a555b80fa068a959c57d256555661e591d2910f221c43e47df8fbe0692aabc3ed0cf61e22aa6c5fb088507860f0954caa57010ca955555831606f613481bcaaa7053c571555183c61ca41cc554f84e21002a3ed47d169155360ee802aa4a3078c92846938d26501a392c7210e4a172aa07c799281d552e026913aa34717748d144b7802212daaa4c5f90dba172aaa3ca830b7a4d62aa2c5151b61550e0f7954190ce54fe4488584aa7b00eca929179083554ee3488788a6b311a49ac448d8b321654055863909192236a93888d2a5154e65418da2aa6f11a4a9ac045036e0272a92c5990b2a5492a99c219256954c628a95298b2a54a28d1c50f083a468ca97c5950b2e1a9427a552d886e17d414e8c9290ef16542cb86a50a16) (ReplayFast.packedGroup 6 0x50fc8548f4502d206dc734957308aa114484e4e479c8e393c2278e649287250c03e88f0a24b23fc70194dd12c1438e1e591d0a19b027400150c78822104c3ff933f0e223932861d30b0eda2f22860c77f09ad428e6dc88ff1e3e245284cc09723e541460e584f0a093103c20986cd0d9e431a4c1c5970b2a260a701c0dd01b6380a7e8c3b323f1262e207841302f605e44c54f938eda1002154c003004a0aa27c7d3b923a13e2e3c7899e962b2c5448a4f7184d2087c76dc247037d03b607684d69daf1e3c9954e9387be0f94ac0892292db03544b64e5d89ca13744b38e5592e210ac92a4e4d931e49444aa4e178f2a1a22706c6670cd2380e4b88f611245362e1e58c709a93026ca394d0f8b1e245267ec6db0e0931e67dc82bd1d6d314e06d92be90470f7c1f29581123113c60628c5a863b0b0c15d8e928553362c91e4287849a1e2213ec0410bc20a1a02ec40d00ba09f481985e100820aa213fcedb1d9109f602e827d04fe33f4812427f800600941618eaf022e54ca13ec05d0826103413e800318f20a842069033081e41743fd427d80ba0c7418f902504fa33f4790427d84fe09f402e82a9881a1044209903320a2412482d9125050f314c278405d8632017400182a910460a6c14348238552017441188011779208e2078413226620847bc8d0f21850aa6001833b053635241508f92850f104c7c785e11a1e0aa4143405d80061034411833b00b9208e2068413214e103c84c80031a1e208c4078f7900b936b636d83549a9310342078f871baa3e2a48fd581123d32ce83d844f210d251e09691628ff306ac12f91b089f30a6c61b405d85363e1a001c5c70052103420787f903520a74001833900ba40fc7c5833b0626402202ec0030672103420787f903520a742e3802900ba11448198f8706760c4c802405d881a103c3fc81a900060ce414e85c7005238ac706833b0626387a001c003081e10343fc81a900ba1a7c14e8cad004a1714208841309f207fc65984512146429c6a48f8709623de485788110aae21a49aa8fc9056a0adc16c950924a21c7c3cb92e5128d32ce20787f9081a000c0d4829d0826391472b8e0d008217847bc881110a6107c2878e6289f3000c206840f0ff206a414e80290826176c27c8e451cae38ac70680411ef20b1c40891331bda214c400841f171614247018ca528a113e62ed8025081a00cc22890331f0e3de4899880129320b1c5c583251d923cf4ab190708007103420787f903520a7472690991f1617846d690d1058e3b44259840f08224304318840d213200d420990c3219a32cc2848003083e212c899914b25d2122c2d3800b09f136b62078f8b0826430c20690990822430425884b5219a3b442848d81109644cc8a592e90b4a332a164c2c91efd07a60f4843299fb00a400b8cfc9b2b085c06947f980ba259a3dbd249010504be3bb876d0e090176207840d08fa00942e2862b053a017415a812f1f920af415f8ec9096a42ca097c44d0f6e104420987c71096452c0978e571c2e395472e84038aae4d52097c7c710aa1f04425914b226601043758403081e104ca2980810106098c7b882bd057e3b5c24680ab26d64d546ca87a501ba36b487581cd025e1fe276bc41121c612d476b4d9584c6452c2018413091a02ac9b593550f4a03742ab855d02ea36543fc4f719f623f447b8835f1ef317d4a32405dab020b2c207840d089a3de484c90331f0e391402e9361006620443df808306de266a7bcc7c70dd60104425885522661f04ac893611ef2563c70655919c9a40fcac7d45306d2020a3dbc40f081a11f422680250b8a12cc258923d056a0b5416595810c56563c8598f950f6e4342ac7c44d081a0b1c7578ec90dd60dac4cd47b7a6c21edc3e3558d881a104c7c2cf85216a3d7c28890eeab171c0c48ec7770ea119ce133891d02120354339491d911224724c5c94f18ba262a48ecab7123956261788960ab0f0bbc4b05585856a4a3aabdc5892af555e631487028e7f15e439f4db9aaf2267a6d7c54b1a8214fa48bcdb91b5d24164828e99122d24162e380292b0a24144868c71277247eaac2c3cf1d9951ce31594728fe724fc499878d0ca20f1c3f94f1f932e267c4c7878d1e3d4356207841302f205ec863c94b18ba261a84ec40d081e104c86a909d0a12431aac1c99b0f22265aac0c2e712c155ee20884131b4d55e648a857f131d55d648a858112f14ff62a086d927f9431620784130316150c29c50b98fa204127b0c67d081e104407b84d69cb3091c11f8222925f25e448a9575089a24bc72c8f610a9242a27b0c40d081e104c7b08e69217218a4ab9850f08a2431285cc40d081e42e27b0c6291ec142a620684132afd3d86206840f287e3d140db85ac9e8b10342098f451e7f42a42898f3e9e8b103c2098f61089e43142888f449ec343c42888f609cb3113420684130a9655fa497d5792aea103c209892f0db24ff429f8247047e448472c82228ce7103c208867309ad3966206840f2af63964314943eaaf755ec34f95729cb3007c20784130a1e4314228938d1cb124beaba844d081a104c49785532aff43ac857850f21fd24be2078413081a062c29c957f125e43d2abfc40d081e104c0db8e69125e42e686b84512171541eabc9575259a103c209898f12c2267cabf898718ba252ca83899b06ca))))) (q (q (q (ReplayFast.packedGroup 6 0xa6c1508823089a0aa437485c70052103420783170fee017480290151eea3e8c80485e10dd617cc18182a706be25023fbc82308f616fe15488230c56240c00f85bf0fee242e14c82a28fef240c3fb958092070aa4411862b0db61fa44b0879f0e0523ee4aa88ff1246265c6c483b1122a3a644cf48238e7a208cac0836312960aa42e38029051e23ba47bd4a526d120ae415880291eb1de43a948f3881a103c7e38e1291e311547e94823881e104c4118c5d003e005c0cc809d0a96000a477c3151b5923b63cf879d05e9208e012873d0b8a0ae400f8017033202742e38029081a16fc207831705321fdc4b0882311e223cc47a88ed054e23bc47b833b1eda11447b748f7881a103c7d084511f3d23c639e87f712c2208c1af89190e7a1fdc4b0882306be007c2df82990052171c18b801703320274478807d125923c601285c5057223bc153892891df383c19d8e0a9047007c01285c50572005c0cc809d1282250c478891b1046243406982a7018a378a411c5b70b8a3a644a782f10cc2253415386511c351fde1b18369124d1cf639e87e986d224e239ec96109ce0aa43cf87df0e7a1fa4209841124a236e4488840104e623fc1788f1e8fe71b6c1ac47e992c20aa43cf87df0e7a2444209841124a2103cac0896109ce0aa43cf87df0e7a1fcc62e8983002e00940cc802902ce0e7c12e87f7029e0bbc06988ef0396208c4c5892512060f9406d80c50f6a1fa40fa48ef804a171415a85b711f6031473882f1057e1984740482384ba072c2bf92e30fd225cc48f88f712da1ed23fbc25d08261044928840f18ba260c4b084e72b0224fc4998919104624c42bf81cb02f61fdc17788ee8fef036c3fb95168fe7242c4a2825d06be0bbc17888ef127603143f9490b92160d7c48647df87922f2239ec199055225843cf8413081e1cf462e86db0e0600a400b81692b1a0aa4315854a8e7b171c0148199002e05a4ac0801f081a16fc209831305323bdc39e835f0676242c46181511e191cf62e380290626139c0cc801702d2253c48689270d7e054418c8f1889cf25841e5879b2b021c7c01285c5080208f4261c2b507350aa615484c3133625e474990d52af6263c3ef88ff04c6380c273873d06da24e2273ccad2b02139c4aa84c3004a1714ac28914995b1f7c47f82a904c643544cd904912f21e4c1b793dd12711cf62ca873c8fbf130cabd898f0552139c4aa89791336472448a87df0f2650523efc4c309ce25544b0879b079609cc20042a9855213942738955195a130c4bc82a9133600942e2928f056a560447f87df1272399635e836b119932b64bc8cad1211393635e88cc995b130c2738955125e25844cd8029081a005c209816f12720dac6a6492f84e2438a3efc909218a261a3dbc0350f6d0aa64b382a913360bccac189971c1a1844344899b209225e445888c50de61af449c42a98552259c0f384c309ce163c3ef892f079a25523efc4c3004a17142758f612b0a32b2154c915098600942e287df0a92393432e9571055139367268e4f9ec213aa726c025002e034c26185c5195a0ad418e8e5b18b70f2c17a47df8fbe00942e2840f0822104c62e818b0a7e1dfc3bb8c5b09d63d8426b8cad04920ad42e380290c69316e62d840f08261f7c0c5853f0eee1dbc261865d2af656242bc84c30ea20e7c4cd879311fe41444c74c5b8986009420680170822316c32e80d3097d316e261957b131e316c4bc4cad89ce255262dc57d195a393c4b347df803e005c2a990cc8e7b05443ef44c3933e1cf44bc899b0d721e2c732859909ce103c208841312aa3a4c8249251131e15ec39c90a911a6431c2618c5b096243a239ec97909ce1044209873d0af6393239ec2c512f2266c35c878b1cca1664273841108262554749904924a2263c388873d11b2234c46290c70dea19b4491909d2b0142a686b84b121b9429636783610de93996273899b0822104c4b889551d2641244cf84db09b249443c5899712ce263c70686110b2a1c448a7423389de148c11991a0923f0f7c1f2891e98b710342088413214a437c28790e4978741cc2879080962b1ddc3a944e789ce2c5448a44e797864b342734bc38b16139e273899b1786252c4128938978725e4207841318ba260c4cd84e70f161c4c1f084110d72261c824898f2aba13bc42f90e12196225c2618e0d12e2136c4cb44e789ce267a58ac4e7133e079caba897909ce266c58a840d07661ae420991ed0f161c4c39e88d31062079c1bb8bc307de0f5a5e1d58124e6248a58ac1e71cc9139eabd84e691370994a3f44e7931e226c1bb8029003e00942e2865d09b6139c2718b152b02258415c80f907ce3a6415481e50a92154c1389140962b139c47f84db12e219740e78377081a104458a84bf0af22f0c6874b1589ce0fbc271896712f2266c05f84b3162a541c1cf9124962b02fc4cd879312f2245458a857d18b5226e4cb898f2b060f844cd840f0826165438b81cf209225e470687ff112e20f4456888110be42a444d894b18ba261c27792b30a4624541168e9912c251fc84ec36b1271226e2ca95831c1a266c824889711021ffc456889b12f2451c4c38e0d2362139484e51b191fe13ac70190c51212098c3fa514789de4f52854ce0d09b24276a4189669e8b451c63a4e658052005c0b74e4f8052103400b840f0826) (ReplayFast.packedGroup 6 0x52b2085c003021533160018ce8995b000ca95472580061c9264ec0032a91078600181e0982b000c60a4c4f80064a5a5fec0032a192f7e00194f2941b000c92b48b5800622d2064c0030191267e001946a803b000c00e499b80062f7a4cbc0031939263e001932c9317000c933489f8006227a4c4c003255119be001866e930f000c8ce4983800645ba4bdc003225925e6001912a92e7000c897402b800600aa2e5c0030b95009e013801502d925c615f82c71d0925b67b982bd1d0d106601d8418850f092c14349098f1e242213ec50904f925ae3348e1692cf01bc9b349618f223312079c0f32805251616c894491c3172447049558d5e35ba4a7c71d27e122ee2ee88ba83bb17545c54089830e0222042c1dd0109253605889a081df000c165837d01dd252e3c593c8928b19148a848e18dbe2382376c4530dd9237e90188de92871804905494184c2506a0e7c1cf25d924fe33494b4927715e4946493984e64742499c37d054e254a498c2cb05e90d1641e917d108a0f9406d8267118e0d1411d492da902257218dc78d063524a613d82771b59248649a827b1fd90c6e18d92e0922309b4949437d92420df4173895c920b09c48e8437d92420bac49082e9132a2484482896f0cce0df447e826726760b1ca5a437d92420e7c488895306fa0e8c4ae437d85ce2482043c18b010d0d0e039860b05450d061be8341068644fa493d51507a124963c7951292470374995491f8cce485a48dc27b04f233fa48cc98d122615f44ba491584ce51fa488c27b04f20e541cb82490ef2313a487c26729ad24261d38bea920b03dc33e8c4e910f221c46a49038d3a0bd247fc11d01a523ee3c686510e7521ee15e8ea28eb709ec1908f0889cf078c27346778cee0b923a1c79326551d063a1875b0e811d9e215886d10f6131c3b392aa86030a342d3830091e711442ee8035067646647bc48ef8a4e48b245ec399072a226632387c290e728243288a0c90474e3408c917100c2017c47247e996d6298c2bf8b628ce748b4ab446098dae182230dc78f24d20fca2e3c0030e461c9c30d45c58afa16045d045b784c2097c4e644e784f609e4394839c8827000c12780f101ea070c08581be8823268c1f842a98f2a4f02014c0291c6a114c83a402988a2113c71e402584ca540c60f4003800624e200fc5dd0839005e8c5905e80070aa4209867327c6000c34080290b6e171400b802503ce007c330957b130e263c0b7897902ae12c45fe401f8552104c33993e3004a261c20881e7002e00a40b7899f12f2055c00f957b131e2ff427784b3058e39e200fc01f1e4d009601284118786000c328801f09ce38349204025933e245401282a90f2e000c00f841126ee3a644b083b51c1a171c92083cd0e3e193468787548b8f0aa433985c700520c548fd841327c6260c0018e0d1246261c4c789551296560436983a911310096001801f004a171420882cb056a1fa44b08795076a0fcc41e8831122a4ddc947898f260a25523f4c0250b8a0b2c15a86730332007c15486e90b8e00a46388905079e0f2c9dc890f054e0be47ce46739212139c0018795076a099486a861502aa25e2274c7951b490176229902e800713a402e800300fa23fc1798996800723bc49c800312960ed427482650fd21f84420801f07e116fe653945b189913a6154841312124f8c4cb957d00ba000c4a58987066a19ca02ec05d12cd103e759844f1d51060e0db807880bb000c00f82a90dd2171c014818300ba0c4c7f94183932e0aa42a385bf0006007c27482f112c2252c4c38909082e25e449c8183081e055445e47e9803e4a52207c01f07e20ed449c400391de000c4cb82f311fe0aa436d8629081e104c62e84e3003e0aa44848e0312ce557c03e8f8b26551d8e713844f1c5d1cfe228845520851036a4b8e308007000c15486db0fed000e001840d013625aa206c003055230dc207801f081a1cfc14f905c8e7f007c2068413036e35344bd4003855247ec207841318ba171c01484110006151c4b5873f1312494418a473f803e10342078413207a40c42288e2886071b4c8a3401f89ce0f7c18182a90b6e1714209801f1f161fa43308823133e0ef4484899727c63834328898717b6165c45688af023a431c45594eb0ec61cfa411c8fb0fd30bcc00f899f11fe0aa420987e927c6139c00f8f8b1046544c4228871130e136c4b8842b24aa19ce1758922803f21cc4cb801f05e623fa00fc873132e0c0c154862909b6007c1758909004a171415a865d09b655ec27382a91046104c9f189030ce623cc27382671046103c2098e03130e25e44c78971020e13bc21582c12191240e41187c910da261c72a8922803f03ec411844d0552007c00b8413013a4f8c14d82eb186e261c491894b066a25c2439c90310e5243626b84ea920703ec34088fb89ce0fbc411844d1c9e0bd2439c4e710460c0c1548413121223fc70693e3130e0ba449188730c9a51d426e88b712e221c4a0248738606242417489230552104c9f1898709ce0474a758e5d1a1e21cc4238d6891df56244cb44e7ab12258417782a912c21e7cac08411082623ec92884e70fbe428a411c96705521fa42a38d488fd32424181c3030fd2561a3fbc79d2af11cf6a8d854b0b5916fe9fe82a8860716fc14d873d0552171c01488ef0b7e1cf401285c5056e)) (q (ReplayFast.packedGroup 6 0x2c9432e8b8d073e4ae41738aa0849b0bbc4ee422b830229bc2cd855880a706046c98ae30456309453780c500a62772115c337064231aca238ce080a716745c1859f16ea060453784b509ca30945ac81ef0856014caa68d62830308ac57181811236364c254832f1a0108ae25484f30fad06062548579049a09141158221019e02fc2d5839f0b36167c0c084090af62dec57689e301ba055451982ab168e1e3c92342ab8456094c1554409895206042868579049a09141158221019e02fc2d582530812120c5798b4d02aa0aac51c4483873e094c2ce87810b360f341e78b19168e2d0c565832b063e215c41a887f0606120c57d44098a1a094c2ce87810b3610244f389bd13c20f3419589c7180a270c241c3572776340a204c39f0b3a099c20480dd2676491c083875f0f921f3c4368843098e0fc41958ae915de10ac2718ad488130e7c2cd859f16f62e0456e83cd06560c7c591956f07e10aae27991968303166c5c28181095215e412682450456088406785ab0ab615741cf89dd15c62e44195831f079a0f3c5928b3d0702099c97c83f0830312a401e84090af20934122822b0442033c06880cb0b56079c2ce85930b36167c4ee8ae316ea2e145c1832b0aae120c2ae866b167a24cc0bd818102fe0aac0ad466b8b3a2e0c2cd8b8507922c949908b0911c2476c68144a98af20934122822b0442166c33586a718de12a43778c6a895346d42548c51057e320a48dc22b0af20934122849f04411a9e335822b27a2246c571466b8456016e02d8c728c7700f44d346158bba48249cd44f38af20934122822b0442016c28c8517095e357a02dc05b190e142c28a8c6f18c211cc5b042578d461a9435391db19c508ae31d8ae30c7608ac5c8892b167a1e3c0a485ab042e4efc2cd8b8509e619ac2ce8b8312ea0e7c3bd8257049a1e0430a83d3145a058ca8485c30c8619041ce80bd062632544c5492b8c7616ac1e48b2515c6052410b93bf0b362e14279866b0456094c3c095090b86190422f892b06ae155c58482f919c119ae02989310af2014c33584a3184924ce1ef80dd124a099c51f422b8c76166c5c2859f16ea16ac1cf85790ef61dcc1e683cf164a2cf438b874f0c9a19745c6822b121e2a8417489dc8c774efc2d58217029218ec0298c2b0a16312231dc9330a1618ea499d3bf1b5614546cc91571a8918ee2848dc322ae357a30ac2650c2916ae1268579048a08942cd85ab126612bc24f8d210c763492499c9330b5624d41e1893d0af62b8a49ec59b15d916ae4998579048a093411193bf044a349c49e849f096a0b142d5493d8b362e841e18aec926b16742cd8b9b174213bc5c849338af2091412682250ef61dcc7e6463b8aae14245c244f38c7624cc8da84f292670b1c2d5463b988630ac15f85570c7524c62ab8c2a925736ac1908ce28cd7091412682210cd624a60a480529237246c643832118a9246e19b831f19e5139e2738af290bf1a943538d4527a23372119c8db10be236443f823292331b4c9ea469b8d3654ea489cef5057a3faa480c6590cbe2ff247ec21322b914de7a289fe831f14dc0c785388eb708a492844e7948e15fc5764023804624d2054c70d0739008e0548022868b3adc1908e9c8047008c13d84e71ff623f418f875b068923f613c8c7889cf008c27348f9866e3c22444c71d1cbd008e1be8023054e0cb444448eb8db21c12011c37d0596248417a83fd00461f7c70d89568047008c00a80d3065a222415e827b06323a8a444c27b04f20c647d2461582f618523adc921004600546ca44e789ce248413d8023002a0af419083371d3a36543ad44e784f609e47ce83211f7102a626d80a886b745ec36c892a868b09ec78c83191e5102a61ad84e7068a02a4490837d133a244c1e48e1689cf0d14490835b079e244a1adc37d01521a04498434591fa02a41a2825f06fa036c06281070f9245f449991a6868b02a41a2835b04be0df4273868112420e7c06292750f961fac4448993127a46a44bf488992420df41658c5a86b71a04490837d0596316c48043458152139c1be866918a61e34490839f06fa23e4388857f0ca2464a054c8fd068a02a41be8921073e254c48980c509ce097c93a898d0f96072c3f5891903f50d1647e80a906fa25bc48982a704be0314941925b24e902a605482f1132902a647e892106fa02a41a2899d12de0f344a982a7299e4a0c23f881726ee20cc982898c868b24841cf837d12b2258c1e68951054e533c941847f102e4ddc419923f12b502a61a28921073e0df44ae896f0f1e367c5f58845107a1f44438917d11124954684802f04ee09ec4a4835b130a10ac1be866d11d60f947bc8929102226643df9387015224d21a2c921073e0df41f2895d12de1e3c2cc866d1b3e2fac422883d107e21c48be88ab25124a0c71789531236139c386898d05821ffc970855d068938be153837c9c4f0bc41ed4e1b92420f3c1e4837d133a385e1d889529b73162c0ec8db89c1f178c3304c9980da3262706c57f29a1382e062924682e3078c0b84e03931208826f1cc4f044136e6135918e9b4b09a48f2821e9adf03d401546dd9d320bd229bc537199e1b7418945c18b8217f42fd8d6980e200aa6a4cc2d0c464bca687c26300fa47aca414cff809a0bea2ffc5ff29ed33a614e82e4910f221c18140038006) (q (ReplayFast.packedGroup 6 0x196432f87810b95367e3a2874904b11cae358872a9b3314b412c4b33aa2211cc31f8d2495eb2bd41b08b329b2b188c6ac4a23878e288a6c9cde51d4e1144754453580da14d26bec0b501f1359697985509ac7409484386f12115357e134821e9ab71bc483c4d59a1b2427c724844f1ca123c67098d5911e238526acc44f08a238626a2cbfd0e0533de0d781b504ad00a60148cf720dd34ee77294271d9134d6a598eb281c31bc42e880e0917b02c445e82b09a4f02bc0694c9999323afa692ccdd0cc134860cf8f5c9a3b0a0c016825712f61dca68bc7970ea1344683690650a323c9a681c2490482088a680c7770eda1c0a297cd010a5e2952680c3bd0776299a539cd01077a0eec5394d0196820f1c52b406b81624ad4058855d041a01ac30a4cf9832e095a67bd07f08aa38da679c2692281338e81683371e3533862f88cd699bb2ff42544b35808626ac9758979126114be1e38b34888b14bc2224cd78ba6466a661d413132d32e60d881b904ad32663788ec2990f13cc14c4c83989e095a639c139005531be08d810f04ad31ae13581d70441319e4c1874e98c32b745238aef18b7199c90e4c5992f246324f9caf1284627ca62ac36115f531461b28af0989302f40154c438e4a15ba50ad349142a467a583cb3906c62c1a61ec7f306b217e43164c318efa15d22d0c5df0b4130ae32193da984b1aa41894c1998323b5415e8fd498330afc1638e8e8adb15b41434c0f8e4a15d2204c3930571057e09681ef006e10243ea815e980b23a434593ba97ef0b145f2c2c31dcd12560f0849501792f867898bdf863e0cac7f94bd783be076e0ed802a977f1c1436a83128a6b14d49524bbb9c72114483d4ba1a4664eaa5c0c24124b12dee1f5818904ad2d96334947a96c334441cb4b5381e203a42754b2384d619aa3a0c3ed031609a43eb91410376024462742538b02094a35cc6b90b021d02564c5e127352b1607782e4947f0b549194a3380d6019c12b49e180b2114c0cf8031010526761c7825693334bcc2814995804205b24c9c20104ad2636022894093132c0c1b38a26930f1b642a28704930b26144c38f570a2a3cea4c3c5090a163d0a4c2cf511ec9260638f83cb0ea525fe315931692df02e412b49638db61c0a4adc26d03ae0f2410f495984ae313c4a049578db21504384495395960f2c5604005800a32622ffc0050bfd25460028e028d37001434d4823800a208a4a4c00513012506002929a927b00149f94935800a53fa499c005244524c6002956c80070014001492b800a4e62494c0052421246e002915891cb00146e748df800a49fa44fc0052aad045600281148b5f00142d74865800a521a42fc005187920d600294f48faf00145ef4789800a50ea3c0c0052a311dee00294f88ee700148894733800a4b92383c00519f11bbe002916c8d93001466146c7800a1c1a361c0051ab51aa600292848d4f0014980466b800a4c3230ac005113d17be00293108b3f00144c4459d800a4a1a2cdc00522a9157600288e489e700148ec44a9800a261a241c00511bd11ce002915a85fb00148a24259800a1e2212bc00504b1094e3c593f4848b09841db950f128108ae13494e6833b4d2c24c868a82fb2ff43824131800a326422340538bf64d62002c0050cd6120c2268130800b120c22680050b3e1a7c4324005833a2f940ce800517ae08ac2f7400582fa067402980050b3a12e42a491dd177611cc49491e282fb0914374822b033a05f43b9878117ee1c0c2398bd704a64efc9e88bbf04ae5272129c19d17ee08ac1298be0848b16742a586e9045606748f193bf17c209148ab8bf704a72f5c2ae86a509e509163b987810e0508ae0ce8be5089a1dcc2ce878104560bf45b094a70a961c0c8ab91e2845706745fb844d02fa16745eb822b277e2f842ae85490d4a1ba430a422b889a094c2ce82450376152a0cec483089a19ac019817d00a600143b9859d0f02166c2a4854b0dd21c0c8f1822b277e455c25485df0502201c45186a70d861b1c396859104360674690873316a50676228819c8d4f217c35284511ac9120e0be86eb00a6001424184b3096230641638d588cd7014c00284b3096230c41638dbc8bdf05f437544f3808213ca182c6a9060916ae23c85508b2718842e5455d97ee2f842878bd689e705f45eb8f8917ed10ae564842b15890bf62ce859f05fa116c2d885ee8907014c255800482fb120c68e817d066633da0bec4830aba32e42798cd71a3a0cdc62c813900a600140be8ca51a2e0b04607455d8906347419b8c5909e6335c1298781070a4b4c22f83590b86233a2adc021056d156600792c289e70c842418d1c89532fdc6af84511af9120e24184a902720cb41928d3500a600140be8ca51bbe0b1c62444a986320cb4679448386560cb46434409a29621d45b242ab8bc234ea126c35f15f508ae2ce859f08ce55320c0c5df06421b2202dd16b007e319a029c7730ef615e402d874f093a014a02dc18100b608ac5c8405b8b36171402d857b14f9016e2cd85c514ed014e0298409049a4efc155851900b50aae6438517055510262858509055712b46af424d9b5614542568d4480a706040298a6f0ef61dcc2bc822b17221d4c1cf865d0c9a166c2cf8b75170a2e342ad855d0cce09349218b3c849b09341158b910ef61dcc2bc87530796) (ReplayFast.packedGroup 6 0x464a786c2fd02d9261678689850a323c4a792cf25063e3fda911d19d18b915b62b6918ea4231a2c474512b828204f48958310a36b1e5c3814c7da63231f48da520b829e069a904c36f282147e62548d9f124139de0208e76a3e71dc426b4c7da63231f428b9108a3db1d9493651eb8f2e35128f1c7970ea537ae1f58dea9dc73b8c0f68f58a3bb473c7c25103a1623d6c28d91029cef00e401e8e76a3b71dfc3bc86b51335476628490ee9f9b1e5c7e651c98b6a19828dad0bd0a3242da8d9c6e3141946c6806831f1e9521be095886e9f9708fc10f4f8b836e3f2a035d39500d5382e1dd8e0a846715ec119482388f6208a209c2410825325e1328c96822b02b408a4c15924230523ebc2690fad330e1288f8a8d1b1a346614ce98cfa33a28c5c6b1231546a60c6923693031e6c4c040f3830e03ca8d0c471297d02163908084813302540478099004600aa279c28309e5325e3348c96a33f0ef4984411580320452093c3e3024d430e1e490c289e30eec278492b87d624aa856c269236518ee2f9863a86630cc41998f289e7b42bc85a85191e7919be17980230cdd0efe8cf91a107720efc5234b5196a2296a789c50d1e2642b28d0cacb078a29628cfca7d169a0edc579519d8d664df4474519b9ee62d328ccc35306b209ec3714a0da8122832582c36d167d2bd61b58369145d284e57a835d160909361269199140e0d74509519986c60da45594b1194720d8c588519786c62c228c9c14104ad43d6490898e8c6b00840ef8634a0931e7438141d195962acc57881d1148d13ee18784fb06213cfe5c88b25074e2cf219acadd15662a2419a8ae8904b20945b54c438f02310a337c66f20910ae605c82b89e1b43d47868f3ea31f17bc499516d87d6505c8b682589dcf3b9c12c48c1877223028c6c7990ea9462e1c48310a2eb0e2442f4b2387b62c8c1e951718f260fca8b7cb7b264637ba493c92707b545b6372854889e700b42794c6b98d60f4a8adce352046067c7955159924208941138045189d45560f085709863092c618515185860aec74a415f8a1a057a8a7d02505863aba8a3c39124dd3efe12380bd12f532ee6578cba9f4f0ebc5204ebd9d4a0af47d34e5b9f7e0af475e47298e524faa18ec31d1cb532ee60882bd197545160739334a27f49f43dc4fdd9fba0af4771512f9f520af4753512d857a3f22895c3e904ad3f0616282bf1f81449602487068f4f00cc3d3444b80da062c22551139f4e0afc81550e58082519a746c2bf058e3a5a664ce8d058633225fbcbf71d752b7e56f88b49fbf527c7ef4fb79f6e0aec815456b8ad61642870d3a1262d437e4bc802b05fa06fa86cc64705654226372854c97cb2f9484450d79bca0b1c71850d585863ad2866c2c5058e3a92865c2c720711116002844504ad4326680951b0ef5431e83b8e3f08aa424a4cec3eb133937b61638dec933b06544ce9182a18b52ec16382bf1d1142a68ba905ea13b062c37341319f0e42741f485ff213a0e2c09850a39ab20b1c6f4509f87260a1a84ec2b3056216eca12508b8f321d4252ec3b507820f0c52e41978db2065a83fc30707a541ee13189b2a0df12dc2d4505d8dc64932547c04d28c127e605c92ba93eb0e1418885c31799016e28d805a93e727cc4fa836d151d27d64fa89f8a0a314c412c50498c96172a821c24304a206ea81ec0b9056d2bae2f18fa095bf01240e04a8b95162ad456f833515d540be7c28a2c98cb3194653845103f9401632187bb17fa1d243824ed19bda51b47684ff38bc65444a6987490e8a20d2393c77f0ee21c12391c7230e4e33127ead4db23053f4e391839c9f231ddc7c84dbd9b7a23927e6cbfd0e013f2e2ac938a9f8f32e49074fa38de23f2a7d0c9350cc13e7e90087030db60a624fac36113e93e1e3238f869f23192c3714f8b827a3092729c7291ca5255e3cf89569f13197c32c86e29f0f0e341594f758f02473a7b9cacb0d762d2a412cb1f1606209456a4f6f8b621dca7b6c46123fa50b48b24a49818a29224b1c79f12c53d8600284489ea3008407c4f4784d608827a2c4f30ee51d2e9bc83128e8f1d1c3a54f3ba19e13fa769c5d522c537ae37182589bd337a46f584551da53ce62de91ce9bbf377c7934f1f9cc242cc22a91009d8b1e5c3994de99d8a3b2c2298de8831f08a40c74f138a2e2612786c9850a3643d2126cacb049a2872784c63f0e46172a773d28b0dc2172a1b3ca0706ce2aca62acc5516951e2e3c58e0c81c342d48199005216203847c34ed58aa6546c2a54ebfa8ba37b2412c82516d1137e26f91fc9d532cc403e8a1c9d2714cc12b4e8f8de214da743d245073a1ca427f4e8582d609c43834d219a42398272fc54b0f2e546a72ececf0de23b2a72ac5110a363b82728c7811c9f17bc8e74e399cee3a0c2878e788e971d2c12c4e37843a4572717c38b040e0f5a70dce1b0a2e146481d4e1ba06a146c8334e078a2a3c8a6ffc51b0a3242ba6fecdfd1e82381c2288f469bfb37f422a844f1bfd37f66fe84531e71385e1e883db0e923094a8a46e38dc61b7c2e5437d85960df41f682ad071625e412b4e1583c215d2709c5c3062d380e4518f909bbf0c7c7fc4c4d994e07f422a8c4c9b9f190c2e54cf984b20e7435486e68d4f1a9c107820319f1370e1c580b902c136f61c582569b570b2c1be83ed0e92)))) (q (q (ReplayFast.packedGroup 6 0xdbc4f454119e260c3a5a8cb5115e150160ea80bc988716f46188c42a4ff49fc4745403a31650d47a253fda6460882875cf5921fe144c87550d3a77a076483c50ada15a44740384e63a1a6398a659ccb320e14dc610782030b352dce28c8b72a52f004c9b845298a5614a494b507397a641ca9fac3e9061d15de0f08576a7ab01942328c9a8adb17bc2b652998c064a629e8c76f27aa180c424421f8b5e087a9e4d1df0a7d4df628a8bd2993b3274967475b8eb60c4272bce630a1e395a908cc5d2422464a5cfcb9f174d4ce65c78a7b0b022e9a856c92127a242b28ecc8e70e0e3d440b745678f02159a15cc225238a0ae28b4c0f5053144268288558a1f348b48b29364a0f347549de85bd181d2e1e53993b7072e26125b9c5151e552c8679b851720f1299e1248241043d276e5b989db1676243c5c343aba6720eaca2f8a6687570f141d58b2096a351045a84c49989209626b7c0f11add43c649a94b704b123d63b888f4a17b3c4c46f4b158ede2c5285bc66924810216042830ea0a308441028256932b00444ca4c4989e619fa2b3d1df0ace41448534973817a25ca21dc43b09a213246244e93984e143c622456d8ada1dfc2988f748adb24d4a5b8f750ada3a4a64bca01150a2b5c5618c97155d29c64c1875294d31ac498549b194e2295c4d8890f14d12e5637c889a96ef17842ef85d52179277e5a08b9516ee243c4ef50ab861e25241888f1309a6504a853c78123a9392e87c8e4aa123429cabf4e4ba156142c85e4e43a21242dc28790f097872f0c84847878f0e390c2858e4a8ae745a42b950a7a3b2145485351d9a3b242d25fbd37d165b2fdc1dc83a116594eae13493c8a6fb0e9c5654397a7564dfc1cb83950d5e4df26cbcd971e614fce0ec8570a7e329f42bd8a76a7bb127448653d58eee1dfc77353d1844a07544c553c9844e471422f485b90b63de29c6c7770efe1e0c773512ba2560c4a8fbc97d0a5e1fa42c89090a14f142c8534d4fa5ba353a86dc98b23ad3d4e10191e4866b37f419783349e8352f48fb8f530a1e3d020a9c15321b6428422990bca62b29bc06289dc8ab7191c1c8855b11bd15de39285769d9f086c8f74ec7a4da475a585cec7271a0dac1ae8b0a9cab4c545c14e399caa38e2763d38d15f20d8459f4e559caa3b1c76753c195aa4efe5b4836b16614ee61638d58a7432c3c5788acb06ca2aca9cdc9bd273327341b589e49393275c4dc836b13914e365788ac706ca2ac29bcc0b519ed37ee01f80351bf531564c18750961f31541ae836b161d4dae37192349183099c460536992f2475a509ca1326d125be05a896ea6d32bc455783651585066e0cd8804a4f7004c93d5367a7da36f2936c0d1019625e2511c1af13e31e2495a49a38272217a3b1c9a324d91cfe39f89f113d51cfe1dd8a2280bb017439f87629c572c2c1b18b3e9c3738ac70d9032a6930b1c6c95335803603e4789532d9ab20afc4785321843e4eda7efc6d71fbd1b1e9e386c6a633473c6a64737844612cc10f47358e6e41b439a906496232c445a649f1877a27c2337c6d70cdd4c4691984bea07f4bcc2a54e1b88a240fa703ce1b1e3a381c7945037a8962cc202ed03700ba3892982c69f05453efe1278fbea6034c14988930114394c461b6836916954c3638f83d0a6130bac919530595e22b2c1b78a06a6030dac51b49a984be26a25cfc57f173d35566aa9056a5f3525481c51138dd640d27dbcfb7058a444a976c317269652a2974cc4f127937e671983371bf14b963c084fea5c70cb418c8e20a5c33fbc190903a97772eec8384d69817a267c6b452cd81f20bf2944c01b251116768f4859d2385236e8a988daa5870dd4415c82b0501328e3118ca2a5773c4c18952b9809a1c1a199d4f10665112e225847c8f4309c43d084008a6b14d426b52b38cd2194418d5203848609440e1466f8eee1b54337455d84f20124058920312f21572955c3fd1f0e09628c8c24123214aa63cb94d2a54b17ec7b0529b8cfa1d6407b94eea52f15b412b52958dc60d62651d2f30886328c3018358a5274bd418e528d8cfa4a3217fc12b05fd3f7e36c84489f7b3f7c16282bf1f79336e8808cdb1cc14a3607b82e4a517136c22144df89be11f2373c2590bfe1b9a944c01903ca28ca943c6e306a94a168b982b6a4ff1a2c9bf499993324d2a802c2792009435610d84b6826b500425b8137026a31bc95a50cda19a435492c512787fa0fec7c393632842449c12c83511b7941be7898316821f085c024906f02d2043c08d82fc8d970134a7d46c58d96168c3624e0d8ca21e347065061908622cc8304fe1857a3f8293ed06d066e0c847938a171ff149ce328906ca4d30b64a1852678ca22bca47dc3c311f62f6a830c6510d0923ee3b288fa828305041cd4333a04a0ccc830525b9e260c5292ccea5058e40aa139c2730f3e10025d0cba11809076e1cb8399055a076a1d2ca6f167a0e9459243a795820e9c5795011825604b48084ef185863bc2772cee5058e440292bd48921253b2e76582c7217547262e191c8a48b49142244bf796320eb45a64be597ca0b1c5fb524985b21aa2745c5df221933267458cc8a48b46ac2ff4fcb848e3f2a10ac2150416095a921c5750a091c063c187750e0148de109820704ad3e463bf8f90a32734ac2a64ff7862a504c42f4f13827a) (q (ReplayFast.packedGroup 6 0xba4177811305e6462c70b8921288e178c30f86fd0dfe24d469284dd09620f1aa23c2a325533e7c95487729c2f09bc17989271c2e44ac26e9412a31709bca4682e905de044c1798cc9208647940dd94e1124e0f6c13d918b22561e5ca8086a9257612ac265804f133d50de05c838f22c2496a29fd1930a7d31365bb8c4d03f94aee78992baa2df43147258a12994f37bc91a876f0d5a45bc2004c51871e5042527ca4f23a614ba52ac3b507822952589c35d06d62c4a3f1cc51156907f665387e303f9125e24b8442a7eb453c18e8a130c864d7ca8481a8a7e3242c50b52bba576504c6124e4b91ee26442288c188897112c72582a291e323c415e8de8a7b701741968152a1e301bc30384e509ba111a298c53121e14f2656583bb148d4eae91682e5251a510a9c7c2e924654bfe6f482c300514b363a491c89edf3dbc15152bd9d1a23dc2298c18921716f42da862d121540569529009a45a0a8a53fc3bd077629fa709c3851c264f6a70fce63202a0c8470f84532011405619090149ccb39945b34c6198c22b2a940c6110df13a3674694a29d170a04a4c8e8a9ccb298c54d8b310cd248724d4c4171cca098c4e64147849e051c6b7425d84ba26a274dc2bf1d352e869dd8ba111d1399620b8a1c831f333c0c74b418a4e261259dc25b0442512252bcab3249e2ba24e5ce6517351e2e59f8b4113962cec3c58a56a1c3008c01590e101a530969fa8c2482cf080c0b34a1b815a03e2373c7810dcd28465088a1aa47746bc8c880bca15f3d6487f905b215e37fc19587fa9dd33ba41908e9e96f3165c2cc8b78a45313cc14c52118db6516a725c60708f92ca63898b2889bf137c9824a4194822bc216fc2df1af9390e7258e42a3b31a642d651cba2263a947f683e90d5145d6096850d06f125ce4b98538a2db18ac2d6515b896e4b340b4457b95c62bcc2bd8aeca1c3313c0a34b0799c6117c7f6445b88b6438257bcaf7160d444e97f8ce29d0f1db47434c998a063262869c0cb245143261e492809f8b1e3c95e4c8987963222674c0f719d10b8e32282e29f7f11bc3654c7384f631ca6e7c2791b9d25a601182f312d10f86762916c86830f841a04cf987d233e259ac02316693eee12f923a9f4f312c8644f6d9eda328a68ec2771a393a1e3bc91748e53078c3944e8587ce3a1264cc1431d0d1bb625a86ec973f4fc453746ed895a12c47d3817104e247448e484010eda026c2a1844d09b211e424e90cf0dd92e5e537931f17091bb613891d12392534c17382a30dda3a9414c8af1003235ac5cb46ed84e247448e484010ede0f9c9b6924d275647640088d6b1f7e1bb464c86bd173e31e264cca6f173e0f0475e4b9f864a0cb45cf8c989f4f12c40b8809b089a11e47d38fc505ea2c5492f82f505463fb416a822921a63a4475e832d1f75434e5858b3d076a3af27d3cfa71f8b0bd415182d51f7f2e5c5784fa7a3923e9c7524fbb973e3b0a2add2690ab53cce93789810f753cb62f185929d733eec15e8eb89e371a2c38e92c702c12ffe86985b523a92e7e15e8fc489032e7c53d43c7a7ce2e4a0b8c4b5096205c43268f1b05ce0c7432192f524de00444c092810902383c5238bff078e358a78dc4b502e24c048a74edd99c64f347f6448199c612047f64ea599c6285c7f64e5b9f7e4a5257bc36f15ed356e3338a9e97ff29ec5538ba717461e3433489e517fe472a5cbc6eb1ab644ba4b9c247049e25ca5c9c8f528152c9e73e8eef0a263b72551caa3164e2e5c1d88b929ab7356c1618e5c9bc3313c11243af85260b920b8c4ad075e05c40b54439818a291a108c24f260d05c625a83af0422163c74c9121162a378421c854d132a05840b891bd26fe50326fdc47b29253786108858f1d32378422684391bf5378610883af0b1e448458a8fed02720bd493b92ff14d20ab423c80991ad60a8a1e3c3c715e52446934825884230ebc0b584b50962448410891c9075e113423d846108f21274151854d132a35ac6f08dfb179224443b793c89bf7282c5719113225e145463c4de18a9a48448c14211875e08440b546ed94f60f045cf8e5a887b19047074211875e3fb48e48a17271e084422f8139087a1e8c2a68ced0dca2bac7d3443d85ce430c97b9280887311eca234211827205ac2a6816d040a08442c5938d032a095c21c9436875f12b41d741418626050418843af9e3612c42a68ce315e212d4011843d0a3a291c23d846108f2281c37683af078e2bcc4c08ac08ddb3784752915b1932067c6fd80c51e5a1bb4799443d844e3a640688e5904da2f248e482230ede074c0ec8c4f0a0a10f278dc54d09620bd49c68a0b19c6381c5714ea59e36409c0f78ea4a42348442a64a69827229a2a2ed11b207529a650b8a69061d516e7df8356a8a30b6433f544b85863af26adcd5b20e94d7e321935f24dd156e2ad8258a88f11e47d3c2a315770a3c17a4a5194a23e9c55d42e385c64fb2443cac115da2ba44438ab2a883117c50b8189126145468a88e5aa71b0a3c9794ce39cd20cc467151938ede4e3221cc54d0872464aa11c45f28453c26784839a9cd30cac192832d1e6d1e1e3c38e689c5338cc712850f1c5150ee425914b090d50c614e91ffa3fe0a62a16cfbf06a5509e14e92f2a84b4edc6b154239fda4edca0dcd6315e1112e22581c2a82b0a5c1ac4a419482) (ReplayFast.packedGroup 6 0x1df40e8821b04aa085c12883e71646025c01682831bf60a8c64787e502c6059412582f301f61d3c657833527fe187c26e849d088630c46b493bd12ea3a4c3c382bd0f5a11446604335997a0f742fd90f083fb0224128909881130744067808881d7262c0df4089888a0cd41e3829d27fe022449084e503a207f40b2826f012e378489080eb09ba5532222c08903fa044c0e89051035e12c45f243c7811213940fe83351f7e044c0e882ef053a09bc04b82e905e636fca208def078e07441798c6d1242058c0b2826f1bc2448415c80190b820f7466443c7a0a208140c581af254a4fd45f2408984de0cd427281d1012e3d4c0899141254a07f40b2892904ae0bcc04b826f05d20bbc0e881631f7e086c0898f5316f602241e3862502ca125c7689047057a11148028fdd1b263f24261c32d26f9125e0978fbf088a401424e8575133e4ef48488964888b4c4491e43c79b7e4fc48e7909116160e4ea7e8ae283fb0cd404b826f29be07448f28f470956369425881c108f2062c0e292a5073e53845c082e909ba0cd423c85490dfe12ac2bc860b03a209bc0cc82f301f64aec6dc858f03fa31945458af315da4acc54441fd83fa2b5219ac097023a0f1c0e8833509ca0e4c88f91af05d23dba1e3c33503a213941c9954b0b6a05940b185b9131e51042d984ab151e09bc0d78cf7125224c40ea81d91fda1d5c2bd82b722a10e4e1c9941705d20f1c9b282a2878f0cd417782e90726505c27282f3011216b49f881a9142653f456a439383a20cd40b2826f09ca13740898929035e0e4c4988d4905d2239488983c715a90e4e0e8833502ca058c0d7839309ca09bc2a48d01022633dc49481d503b23b348f188651242074486d893109ba066407d8445092e1b8425f444580a200745bb9113229a15ec58b90728727086c87a9050866b07040e88da5072615140e8826f170247947a384b109ba36e42c784ab10ca2e0413784e523ca11142a282ef05d209bca7081bb03320bcc07d83d3066a2dac5b3865109862b545288db7189929465ac8f411c023bdc35f81e9217d130e6a68b5887271394137948c83a30e4c0e8880c8727048408e81d1038244947df826f22ee46bc1c9846320290e4e272912503a20bbc13782e90c16070c0c491af0382464438380111c2e130c7f692a925ea0e4c5288bbb15a9385e0e8919104de0704383801105de0ba40e18189030a46bc73292f51c2d39960e8839f1cca4ae40ff4e6585de0ba41798e64a5730b1c76844c3a822285c35885c309854aa6a348cc89edf09bc7b7954aa24b074413781c3031206148d781c123224ae4383912500220a8c17482ef0ee616ec2de82b50626249c2d682a326ca11f40d48a13229d47de2ff8448881351348fb428781720a1c32384088def184437b41d1812e0742695cd2b23053ea61df80289b27364c15e8fab1f52114470841d1823a07428a6c7a70f0d07162f081c49c0b0efc48b8e0514a13c264908f08a08719fc8fc468d8b86117a1f0ca1312fa40b21c9c927072907461f0847903a209e408983930c8632bc26e868d0aee2672346c1d107c20e4c32184dd195e11e413c826f291a15de2f182f305d2187c3468d248727044c0e883e108f215dc4ce826f05d20e4c1f482b118c300448a14393835e33dc47280b9072649a448d499d85e631b417482b3056a0fa405c8cf68aef0f8423c81d104de523437e86ff05de137413781bb030e52340c581852086182c089899d0956126c027827904de0bcc17486250c3e45342bb859128e212a24cec2f3133a1d5c67183bf18c10bb6176898124dd26761ed874f071a0f4219ac153066a01721f0c1d105464e5417482ef022609bc17984e507c235ac00c80b916f64504954854887c3139417982a309ba0b849ca826f28d6267468083e1283a16440d78cf703c623921f0d39504de1e5c1f08d171e8a0e2c9b1499da72a52342a481af19ee23946de838f133a0e4c89488e726e951ae9ca9233097e4ae4a468d012a025076a7081bb23ca4d8c6db941ca8cb0a0c01694e123ca1dcaa2fc283005a24d4624530d8e9e4c343ab4c498e921d146cf82dd1891504e47b899108aa3a328c5d2f3186e15228a6ce4f28263dd25afca9716362d6c1d88b5ea1e312746b443c7854643c447841d189ca0ba4177914d03a20f1c30f86ff0dfa178c179918b0962511c1df8cbb1f41511e490898323c5462e37f86fd05e60f6c1e8874507d2246c49a84dd0cfd1b8617994d309ba110a1e3c1d10a8a0a8c9168c4b1a0245341e382e905de044c13782f311ce1c1c7cf804d0f2e0f6c1df84b1239200a424e90cf288d07468a683c705de0bcc2a4918b0c160a74a888dbf25e61b842fd94d3294e1274258813b23be486c0f18c31062e3fcc7f68a5103a1511e3f49150a3170f1c0d7811304de0a8c141802d04ae45342a484ad05d20bbc17988e7231643c4478922312163a9456a5223a446460a8c5c283005a0f6c1e883870e921d148c18c86a29b0f1c17482ef229a462c30f854505e633241cf91570c16239c2248e4b1cc9462e8a683c705d20bbc47382a31f3e1e5c8b7c3db199145361e382ef0a92462c14e92f322ae239c8b784dd2299462e1e382e905de044c0d7826f199215241e883e91252095c02683870546460c9b2916e878f09bc0dd8187030a523482191e529c2))) (q (ReplayFast.packedGroup 6 0x16d43bf87790e024a5c2da86fb021a26249f489510e290bee2f185ad05464d943d7810d13122da20efc2e70d3a10245d585e30b6209c40ef82a310c20bea0efc2e70d3a10245d5808f0cbe03d425a829b0122022c0ef8271011e1a742098def194e06245a98c73037d104e34e808f0812127432f84eb0962178c07a84b50bce16e43b192f512f200ac86f81bf082604e484891551fba1c544ee8b9f018a3ba23b1c1990b6a17340108b530626135c3bf92cf0f0a1bec0b78be11e42404465041df84e213ac2dc85b126ae13448a090df03be02e41ec831c8e2b31945e982bd1d91096e12d8ea515e1023e32f808e88970fec13a425b95e20f643458481159e3ac41968eee811f096c26c849d0962178c2d680f50bce16d4047809b08962e241388b8f2122477c34583d72845023e34e808f0bc616b407a84090ec5096e34e84090bc616b432685b50bce03d404784b1093a136438a825b0ec705c417383da84b7026c0c585ad22f6070c0e0825b0ec61a2c8ef909114e6276c3c589df172e49aa3b1c3d728491c5626c85e70bc61d8c04d871508f91d8e34e84d9093a12c404785e30b5a03d420485e70b6a19340b882e70ec5233e15e8fb48ec70e7c1eb868b09fe42443b14531974e4afc53d408f8d3a102417a85e30b5a16c42f388cf02e20ff41fd8bab0cbe13649f384b1089a03d42da8531011e02548ad894f12e642442828f51231d25ce5cb90ae929f127425880f50b7207844a745318d3a102417a85e30b5a16c42f388cf02e20ff45d584d90b6a11f4151936523fa3f540ca91650a624b742824951865a3f82467c09b10c250c415147af8bc6179c0d447018a7a091c2ba93b08df7473c848440989621022298cccf0a624592204c2ef08111a9e5e78a428813022407a816b023a1bec09181130bc616d42d985ad05d210241e8925b0566338c702941a8813127434584e50bc616b409080f50bce178c32f83db077e102207ac5e70bc603d404486a709ba13942d681210546188c0d4903702191bee2f183eb0e0232bc5058e168d4f0bbc07a42fba35e1dca07ac5e30d3a179c6db84b50962127407a82e7219216cc15990c904da3a641f385ad0b7216d414d82fb09b2434c37d92970d4e254412381d90f5e089c991850506a64244817810d17c22d7c4dd8aa31a1e27ca3d7c249008a080c04e8bc900ca47ca37dcfcb04551a9e13683e70b724a5c4a8824704921a9cab390c106b11a9e998810c85f70a6c864826d07ce16e42da87af09d6023c04a809b22b2378c22f942d05f61a9c4ca80f885f716e417d897281eb1a746db8e99096a12c4864849d04da0f9c2f185e70b6616c415182e7119e03d4275847d1eda47fa07ac5b509b2434c82388f101ea1bec0ec857527e608843b68779214d1bee27f909116bd03d62dc85b1199e0a6400780f521821bea823d22d21f223a44b34db78cbe36da7e4d29b05e936de34e85e30bce127417a85ad1f920a8c16e829105b60a3c84c85b9208e36da84cc2a3051e0a442d685b90b6246ec823c741289d3f2634e82f5093a12c425a85e30b5a179c14d9047044e327c11583d303ae1a2c110824121323f248d4944ea13316d494b84eb0a0a04343ac8f852ace2c2a823c5b9208e022c7ad5047808a178c2d693cd02da4b64a274fcb8116262a7e4c09902e2492ca024f5b835a1f5a790cf211ebe3d6c2d693809edf496c18a80211361065e39981969ea74a0448a4f2f853a4c12687c0db0cd2343a5cac36f17293bde131807d0f260dbca85932a8ecf037455b87670f913b8e9498be49dbb0c3c188802122c13b468658ea6922326844884e719ce20afc74040cd819a25aa75dc79712021c12749caef06d228d2732c08905e651f270bcc0b057a32da700c0891db936e637590329b6f13ac26b8d9393f640224a7c94f0d160f626b4c5e319ba544269dc509159134c628b8bd29a47022c8d74c9784f225e464b4cc182ca058c13c802b189e4de264bc2b7056a03bc4984c8f9ade13aa632cbd31f911e0633e8c6528424bd425683cd002200840b786e798ca1a743a68781195e31943a287490e9a190c13c84971b3e37ac3738901130a323c3ac84d9253215245f08ae2991f190c13c92f527da00649e884d68dcf31946e1874d24361d243a28643195e09e424b8d9f1bd6141c48086e700421d6497a47818cfa3ccc26e82f48a0f1e04773850698cb136c3dd4323864646b2626c58f044d30c634e8baa9363017c07c41478492051a3b1c9db13be26c43c5857f0e221d8a5e7d44d058634ea58bd1c3097d2a2e2a9940d0a992946aa584be933b02241798c969143156ca3440818102228463a498f940e09945654975811205aa4b2c2b50562191c91c47518c8e0ad2370d121238a2392295c52b26363b8a295cf2f1d7607bc84244978e921d1432c8ee6888b3e1c4a28258878f137482143359f9623947e5866a84df02242a941fd96fe4a0c55341d18a56393a04bc5f3051902260e880cf078e0744044824b04de0894258844501120fac1f48097078e0cd49ff826f03a2092c1129203005a0a0c6fd84ab0fca07f4969877d0eea0f9c3a884dd2a9a2fdc0168cf519b234c45e788f31a450cd604b8089078e07441259203005a0a0c6fd825503fa058c0b282f3133a0cd46644445812e4ebc04443c78112203404481fd0eea) (q (ReplayFast.packedGroup 6 0x32e480a49318a8e075c1f48269011224c40db816302ca33dc07784eb260a13ac314879d03ae0fa45198f9e9263151c04484eb0f3a075c1f48269126212c425584b312a232e4982920105d651924a8cb8103ae09a42a3808909d615141f493b50b360bac6be86290d0225447468c19132217c473b8cd692a33a3460c844f132124c62a3808909d6075c13480230442032c936893117020bac4d8494f83ae0fa413480890046127c24d8221036e058c0b28cf701de35bc05b80f909d6019c982493382c60594209491d85b253120b3c247049636f209bc13702cd240e71983211c3907860f0850491872dc4671487b97ae471a427c79f19f913de35284f6905b012c09a47e78482093c0df4781804200441568ac48a13259c91644bb8a4e27ea176c5df00664e720f4c4610c45043e2f380de800333c4000880910a6043c81084bb200e2b243e3844d05da38842198451203e4064805869f0f021c848098509203612cc0f447218bf604ec54185270a0216d4390954d099e11ca3c0c0011012214c25d90070f8e0bb4710845120164064219901f089a2b246788f191186145c293901b2a9a2554267891b0a910bb6176900f0002202442984bb200e1f1c2268ac9021e4084400914b02420a8480f844f2032402c032938b109e230c28b852720364ed425984c119d63a8a176c10f2042127c0f4c2c71d45043e256810f096a3a8a087d007021e0af47d2410f80022024429810f203e40640f484b1203507a62f08d8108661f1c28b8e21089e213c032900a821f190c13c869d19e2178ca84849d09622b243e3901b1e36142428b844d20263c648ef85bd0d5e36fc6b4878123c500060008cf103d2407c34f810f1d460b1c81085e30fce02247fd882d1f4a09e432187bb250e12b425884dd05da401c5de8577141d20b6087887a8fcf008c0f4901f021e3a8c16390210bc61a7c67882bd05863e9480186430f7612743a487450d921f9c6b487818f0251423f3c4792031043e08e84af200e17840879003096a408415f8fa5016216a478c8b8b1ff5043e162810e83d312ec80381e9089e115480590191c42019442781dd1ff507a625d90070fce2ef402080011eee17cc2ea841b10962134899913d237e07a47108ffb03ba0d8478c9019051a01449c541e980023ddc0f48ffa8fcf00047bb80fb0242388422a87ac897712bc75182c7095a40821c6c045036e287a1b9c05908a21f9a000c00105aa3e9443d800105aa0dca025c1b512a1000649980011e320a7480f8ffb03ba20243df89e1097500060008ea3058e0af48108fa51ad6265467880011d46012c1619003057a3e9416390210c8635ac1c6808912050e361c6838b07920fec1fe84b726ce06247a244bba016253c80c404b858e0af4810926f1f4900060258cf1000220b448e9003026a3c6425d81f10966406a48ec135122d20b60008fed03ce000480184bb040222f415d8fa48c0f1b6c8da44bb8536388414e901f1e3212ec0cf8ffa8097000414e901f0332181c78c89170096079c49984bb807a17549ef9163101200243df808308aa2472025c0010c0e245c044829d203e0a6c71093df1012214c2199007009612ec8ae9021057e3e92303c08919e201244168d270c0e4ad2416c055009209dc6788269040228cc0158607815a33dc80c40558112058c93d40018002022402a821723ce0dce7d282bf021f12d4810405580023fec14d8e21053a407c78c81c103ba20243df89e1129e402a000cffb053a407c14d8e21073e17540878f1903ba0cac0cf8809100e1efc41689e12016181c037936512ce0ce42248a0506e20dcc22686cd0f263714000805524ca2faa087ccf1021d25460448a22929f181c037896708c21122499c29b1c4124762579006909f3c643d7c121271518ce31986311fb11e2e77391f68f0b0f6c7d4476399ca24521b7ca2d06de2bd4582436f95e20dbc563471592421e5c30f862518a90fe620b83f88b831dbc48e41d38492074c2e04701a7fa089a353d3ab0eb114e65e685388adb0a4417a425b84b60bd229cc9f9044114d63ac928d0cfa3664916452b93762a1c5708ae5039e2afa24ac84f083d104e6b78cf685f70e8c55e42e39a021d3a12dc2db0545077e4d082e304b104362ef832d26a20a0207ac24f0a69023e34e8409093a197c25885e301ea12d4086825b08121a7404784eb093a043417a87590cbe12c407a84b50bc616d42d8829b26ae4bcc2d681de84b70bd42d685b505460a3c0efc3db077e358c12d410d811e102425885e301ea12d42f382e703be04341fd82fb066605ac29586a685f7483c771410d83be0b9c204808f0cbe12c407a84b505f6043420980f502d5104e2f182a3052a1a740478409093a197c27584b101ea12d42f385b9009e104c7ea922d0f5e42bc3f48e15129e3e4a209c5e7009e197c2dc802b1ade104c912926f0929104e2f385b50a0a43e43d787e9215d04362f185ad0bce16d4907829b252e4bd497986fb021a28b438093391fb90bee204849d0cbe12c42f185ad01ea12d42da825b05ce10240ef808f0d3a12d425884eb093a0bec90792f51756178c2f3841300ca134404e80450a7215b41fe831c8a7304348488701205d104e94b8bab09d616d420984d70492093c08685390df628b4380c36d0e2914e629e85390ede1ddc2ba89328827) (ReplayFast.packedGroup 6 0x12de49082691bc1111e5798a470b022b8a204c04d22610f1e313859285731e443c68b6e84df2c9c13781190a1a3b82137c50b0a3239e2064c12105d209bc2048643056a32bc13780c900323e1c93782790f7640143a484e509ba20d415186e31f123122064c2e904de0ae432182b50042006493780c904de09e49af8313222a0a8c75d84e51b7d032613c84470cbe0f1c123823f019212c411284470cbe0f1c25884ad032a09bc04482e90c860ad49af8ba1096e42446718ae2878f190c13c82e9056a49bc9af801900420f1c94a444784de0ae620487ba84df0ba432182b5003209bca6987bb0bce139426e84470022383c15c812105de0f6c3c28e0115a90f1e88a85cb052e0c4a137c12124de1c7c3218caf0962138413787971256178c37e86c9078d24ae937871f23c6190c15a8019195e1b8a137c4e504dd1b8e38f8749190e0a8a270c6e30112181c844926f0c860ad405c86e30c0e0a8c9f684e1024624aa270c08923a6460c3a4945f09c21542371c64308f209e42f186e324de1c7c6578089143e16f41e38dbe943f178c13c89971b9e3b142fe8d6485730ba4135864325ee287c25882b8943f4bdc135864304f24bd465793ed0022006425889291bc521363218caf26cd1f1e19286ea8eb7197c4c18ee68cff18f433f44bd808e11d404e44bb96d21e4c5984473857e3ee21a1cd03097a299a08ccf5f0232382455f8f4314e63dac2ec8343089a11e423087c71ed23d2442685f100b244f437593931e520db43db434386862b8408e8e82868729cc7b58abd14e63dac25d8abf1e86046470482c51e6e0afc78386eb08e63da41a182d519222c14794447394e63dac25d8abf1e860afc78380b124d20b1479b894d14463d343ad8c8508e6246c7a48a1f18da224c77e44bb94463d3455f8f430232382422a84511ed23d245708e8308e71d6c2598f650bf64ca45398f6b157e3d0c64282bf058a3c1c79b80b1129a49a423985b3240a2f3491b838525a2000425d827d1ead288e5398f6b093e2af208ccae11d0629c423d8ae11d06046402180230eb612cc7b28abf1e86321455c8f4900ca26ac0dc81b10f1200ac5438a2309a217bc7898f5704fa0002543c04314e63dac55f8f43190a1bac15f8ce325d63c1c543923695c329cc5704ad1930611ca539ca73024238245758ad11ed12bae5758a73023a3a0c3ad8c851ebe18b426e8659057a2ca47838ff30e8a247448d4aeb89ca29ce25a8e8315d629cc7048ad11ed212d4741849d157e1d6c6428f5f08f218b47f986590e8a246c5af82bd1e0d2d7e2f186e712392b4625a8e83157e3d0c22a83431e521bac15e8e6906323c1c568800094e7008c55f8f430eb6321453984b51d062ae47a4806527aa13ac258849d09823d947a680a516522d7ca698f5f26b23d5c8e6855728752d7e32f865927a2367a594ce8315d70b0c79b4ab9957e3d0c1508f69089e1f1c4258855109a44cc405913d1e52337c1508f69157e3d0c5e083611ef22ae2568c2d518552afe57584ad1ed51d6e34e8f6b157a2afc3ad8f2f1ed238247948f4308aa0bac5688f0719221bac6718b0586320e140004ad18d3a0afc7b54abf895e2afc741475b8eb601947a48ad123423dac575c4af157b0b1c741475b95d63a0c55e875a95d72af47a191a115c30b1c7b54abd85e6321455f8e8300862af422689ab1ebe06e40d8878905e6008c17580d309b64ba255ec2a11ed21a0455e4abf858e2afa568cf4300820a847b48681089e338255fc69d1ed52af68728ab985363bf2543c06505ae481464885bb070a4d648704a73853637ec7af4a71893e3d32511c089089a13aa50fcf290082178420d884b22661bac7bc82c7057e338c18c83391d063c1c4fa8000940b126c3ac475b895e3d0a042c2290eb6494404249f3849209041104069a45a4a3403493aa93c3476c26b46298c521bfc30f8a710c5906460c8835293bf1e747cf49db93b6517483349db93b6414c287903493b7446c28590308f9b0eac3f49084834b1f340d24365a7ca0d920b6c11d268e05b42718d7082db00b41418049101a0a8c0db8117252e05b239ac735205a409c398902a93134a5c97e49319a5a2d1a1b2caf115720d9456848ed852e4daa10cd4ab0432012a316c5e329a6253c316461b9652186a10fc8ed043e24c415081c091db24c42d647098112008c93641df816a077a10fc16502c624c40eb83e904d2022401185c7003226247ad821f186e1b6c14f88ed0e11087e1f481d713121bbc10f82691262058c0b285c7015a44748648089004600647ad89df251e16b439186351a321ab447687049313277c4988089223e276c1e485ad0c5218ac4c48ce909d5277e13483e903ae24c40b181650b8e087c05882ad219216b44c4c0890c520bd22e3c0890046167c45a421f82c624c40eb80890046086c63889890b8e276c4ef8219043605940b181d707d209a4044802301de0ab410f88b493bf022417a49db83ae29a41ca498982ca058c49881d707d209a40448023186e447c5bd8a3301de35bc6be829f23724c2a2e3c79d0b8e2efc1cc45c78b8e46e24b9c2f512ab0b54151494f8dfe1bf457549338d960a8a498c1d707d202240118931126624c426d808904d2075c39b83c9129e0bd24a8c4ff1932170c9f6494f9262151c4a7854503ae0fa413480f70eb2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x307e00592e49837002c9224c1180163dd2605c00b24b5301e00592a49803002c9444bf980163c4a10ac00b04292fc60058fa097db002c7274bcb80163fda5e0c00b246d2ede00591f8975b002c6cf4bab80163b9a5d0c00b1b792e7e00590de8e8f002c3a34b8780163d825b8c00b19ed2dbe0058cb896bf002c7f94b3b80163d12599c00b19e52ca60058cdc964f002c6924a33801628ca58bc00b18dd25660058958931b002c4c64005801600122ffc00b0bfd1a6e005869a9293002c4a449418016250249ec00b127924d600589349253002c494491b8016246a472c00b11c9237e00588de8b5f002c2d748658016219242fc00b10bd20d600588348f13002c3c4477b80161dea3b9c00b0ee51c1e0058706960b002c8a046ef80161bba364c00b0d911b0e00586c28d53002c35445ef801617ba2cfc00b0b3d166e005859a8953002c25442fd80160bf212cc00b04b1095e005825695ef002c7284aeb891e1d6208dc00b05321dcc08d92d08b8b2e7c98f85c5170913de28b84f6952f27445ad8b1b14be362454b4ae1889e306255fcc9126212af619681189573002c7fb802126692ad65e68b16955b0f040ab83ec955712bc95e4a5584c6498a3f2ca5518e21f9252acc37053a2952543c58f1503540438dc7191a021c6c6624a558c0e258c517c3db1457087c1e94a1184d20e0a406c00b04d21e2436247e58db630dc04487f715751e160cf83ec81f3002c9c180f91e19104e005816302ca081420947839bda39823bec00b12de437a3bac00b04d2320a001c18900051b161348c14894f002c9248c2a87db129c79583ed1e6a12bc36244a7882a129c1f68f3509661b161638e7489ef145408c44e180161a5c59944a79e623cac08c8ce316e62f4a1f6c4ad1e5604646718bd30962145479843e994aa2b0c1dd8a4287cf137467342e180160b541fd8f8707fa13cc0b38773224e0e148c182f11b7a2dec1a8878505c213642a843d587aa0b0c163909687ab3bd41628ec2851b002c2704285811606ea081c25f03561fb43f787e10f9e040c0d1424b84c6540c9734243932e4f1a0aec08b01222f5a016c02d175a28b2016ce2b145d002e00584ab005904ae0ee880711460cac37885190e621b12016c12b051a002c01682830efa0fa43ba824304960f9c151804728c21d3c0ae828507aa0f4c11243d5851a002c095802d05060a8c21385b50f061dd438183e907ce0f5c0b581b728450a160ae83ed07d20a34005812b005a0a0c15184270b660acc3ba877d008e51843a7824304960f9c11083d71991094640388a309ed07ce68f8c1e82bb12bc005412b80164d1c1258cd5101a1f947a3812b0efa0fa43ba83e7095a1d3c1eb81f3058e34ba095c80d19aa4d1c044800b04960f9c0958c27269a1f942568b3b04a104ae66a812b0fca2fe2095ccd5101a30cc2538bb7268e03ec01680310256143460593b3033e1ef43ec832b02b9094666a824304961f94110860b0efa0fa43ba83e70e9e0f549db8ce3050a1a7c128412b825604b4603934d184d2036255800a8fcb0a34365800a894f11dc00543eb95ee2844515428d801611b44064285805a33d419d8cd882db06dc55a40a781160244015400b8016029c146828502da30e2146c0a700162ab45f68a81014e002c1638dd0814f029c54380a7051a0b1c689428d814e2ab455540a7894e2a0405383eb0112129c04d87e5051a2eaa053c28502da029a146c03b0d0206640169467101a113c0db82c718fe35d41958baf1b42149c26d93b4814f029c1968c44814f00b42f987e5014e0a1402087b902da20046228c0722660cec14645d38ba64ab255ad38327150fae00583eb07ce312c5054aad801601cc9d74aab95022f2a543c28502da302a540c121186123ce23d9296894f002c9d74169a52e05a20f9c3e90486092c1f393208017002c0f9802d07d20fac1f384a7188a30440538c0706422aac60547ad82560562253c00b03e60b1c1618cbb1a5d09461f583ed07ce2a0455680cd156904c6293954c80174d1c07d82a103e61f9401683e907d60fb4128800b058e0af45f88d13199a0ac400c80210f5a384c2288cef101a35d418c89fd17a6376c2878da080174dcc3f2802d0eea090c1f68c451816029c61f8bb7180e0cb417694a1057e0cec4798801089a300461084a71836452c318800b2a3e04c2128c1f30fca094412183ed109a12c45438c451816130c6194a87857a32dc66384c319a107ce05f816d050907b60f68f351d0207cc7b141ed950e07c40f68eec950f3b040f7908e94e743ac28c850d21dd299e79e8dff0a2e43fa040c45300b2020219aca6706690d261a48818923b50843c240f5a466239486c942101ea0962169c66905a50a362538009051921ee06f85b126b11d562e58983126a1d52205c92110f50956205939083bf09540ef421982da08620b3c24902cd1916322891c809705b40254a718ba64e8a353c0f70d4d1576044855c88b7179422d482382da208a08ac16d022918560b6861491bb1d4446e40f58efe03d216fc06705bd288e3be8e86943f190c90240c985e603224f8c04901a6264e106816d132524ae1cf8b8686f709a4856434186f60d0242dd40928b51e161f392aa8b13162478d46e3924237822c9c16d13e104d60b6813483b724840ed40e590b60392270c96f0569) (ReplayFast.packedGroup 6 0x16540f84231807608bc2ee801f000e165422787692a7a468c28a8d8d1b46371c0f8c56516c5007e003822f0b2e007c118846d08f2118423d8d37295e35440f88bd48463001c6dd801f0462351c2378db48463007c11785d70b2e351c22c84711ace2f8c7478d06803f08c400f844d045e1774a9e803b000e10bc6c68d770ed2145424d8dc6885f1774a9e803b0bb2212c4289149112210bc6b0849b2a6235b2118c01f00761134003823108f211ec6b98dd317de17648c08cf28463113411785dd2a7a08c42cc843189b22dd200fc44d045e1774a9e8461003e08bc118d5450936360a00fc22f0bba54f401d8007003e21446dd8d83112254a424d8db0800f08bc00384ad08621774226864d0b32127427184b109ca1364118953d1b0e14545ba44319a8e001c117859708f2118423d8d511a6e2f542e881f19d1e33ea003c4ad000e1d84117849d0d2e12d460b81f118be12c46a5952510ce218c43c889110b2160c2188d430a1654ba218c13b091a34dc21885e30c7a10bc6a84431891a34dc2cc859709c210bc21887b31aa20164649829f17a9160e13c82bd197d13862468d371a96160c2d284e08c7b178c6a8845319da2f52270c13b0a0a123469b85cb0e4a18f491784e1071a35442298bd48b4b16642cb85eb086e014402c818317a9160e2ca85c30b6a1abc2c18bd5036e0e340f385870e5a198434786c28b0716642cb845300b254b46a840078ec21a5c11785dd000e2fd4a9e850f0a2a12c411c8d9b0276160c6b6848d9506149c24686ab0cba1c848da85488b0711446768be8800f1d8434b81f1096a08bc5fd80070a2a160a003c0070b0712c461a448582422ee2003c5990b2a165c564884b10a245248a588751122121c242952f0b06001c2d28c290e5a10dc2468c1c8ec31a5c25684b5045e12c46a385dd2a8a2fd46174183808a060a34bc49d045e12d461184ad1a7a07c463486970962361a34bc595117614544258851229221d4448952f0b0a35fc0f386971ac233cc5ee838d16f91a5e44785151176212c43a952f1afe1cb46c1848d9506149c2de928b239107c6256849d096a08bc2ca81f1091a34f428d8c76891b08bc25a849d095a1a5c2e881f1188e33bc34b85d103e2311c65843238b2a548a0f8c5990b2a305c611851b096245ac61a884b10a220848a58891091a121c24285851806027c31781f1056e304c1bb83850646302234bccf119a6305c6118c3b0bc61a5c258916b186a212c428914b112212343b08c030e5a1eea669ccf10b2a334c69e8c77896245ac6c38c7710a133c628d8cef8a3212c46a54cd3996217745fa4cb18b2a12c4a9295431a9531de0f7953e988f146c5fa488f8b2a22ec28a888e97eb54948bc8d8096fb177401d841f1096452ca928d828ed3113c00f9181085d1d862ca85828473145428d8c7684631da42cc823104721d844ec912316f908be6698ddd19622fd42568d5d093a364425a8c472a4a452c42584331bae1a5c431885919e635ec2588dcd19e208bc69d84f71b521c846e04cb199a637748d08d5d196233bc6c884b1096a373462395252296212c1178d3b09ee36a4aa38dc099df334c24e8ddc996335ec6698ddd234235742cc8597096a12746238d912a4a33bc431844f10b2375c14f89c1196133c62268cd31bba12d4256849d188e35746c88cef8bc254f22ecc5d90835334e6788cd31002452ca938cee99e716642cb805908a210c2669c11d0bb6334c0248d1b023133c61638c4699df127c6c84cd38b32165415f82c5093e334c6998d9122ba12bc10b8e370c62079c6ae8dcd090a13dcaa0430186760c6418043498692231a675c64712352476159891d11ca16ec2e181892139339e044824c99cb151c8b64ce19a06335a111c1d70792088a66fccd723c90d961b28b0a99bb51949824cd984ce538a078c089004605940d6877481d709a40448023049e017c07880ea99af0224011809101161dd266ac08900461344032877499a325e412b4ccf8daa1c12666d0611249331e0218ade9983001498b45619bee158265dca2d2aa629ba65cc2e9154132de8cb8a2c96db0b1c66d4b5785ba0bd2597cdeb18492b9618c832d00012ac61638e7094bf1ee47454a259eba0b1c73d49d1875e0bd21fad03715a62cbc52f8a2516ae27445b6814f039603141fa48f991f2280e08c831f000123e619088f8937707241c0467b98f20cdc77f82bd1ce50ebe33d83ae89d32b1c4dd8ae5140613a45584ca78536329a657c26f057a0b1c6574a7394e643ac08c850b1e9d32be7828fe30a1a3f6a653d23501391d6e0a783ec8017002c3ad475580161d5207ac00b01e93286005906e929f002c4a74c9980163c322e3c00b0b8d321e0058fc68c5b002c3164ad180162b42314c00b0c511c860058720990b002c9b8482d801620b24b7c00b12dd1e2e005878a9907002c8934c7f80163dba29ac00b0a6924460058910892f002c24b46e180161b8219ac00b066931be0058d68888b002c22245078016141a450c00b114131b6005940298cb002c8fb4c55801633022bbc00b0aed31260058c4898a3002c6284c4b801650da0e8c00b03a131160059042987f002ca08455b8016156a61cc00b27a114a60058528986f002c8534c33801644222b3c00b0acd30c60059050984f002c85e4c21801642aa4d1c00b1345)) (q (ReplayFast.packedGroup 6 0x20d4151860b21222c8658594fd28dd20d6321827917fa46f404d816b1416261447c8ae287eb0b64047849d0d3a162438f82790c862eac60f825917fa37ac25882e7163646f42568a1f019220d44aa8753212227e41fa86ef0dce4f121fac3f502d62f842744b1b870a1c7c580c4b10ea52b667f282bd1ddd2b5e13892a280bf06dc02f80611865281650284ea957f33ac6624645957e047426e82f30c8a48f43b8877f0e0a511255fc11d05de17dc179808909ba191414e82e90cfe431481f8ce6957b13742bb4a718e8e2a024f5cad90ca22b5a241c2eb19b90a7e241829f2609120e34e84af0d3e12cc26d849f09c617a417586950f3a0bcc38185ad0db619bc0f88abf0ffe26c459a81d70036120c612946893d3019c50d429f8d3e1a8427182f300460a6c2d6829f1daa003c00c92d10f124da24efc79319b127066f982c51bcd263602f84d6917f483c24692db00be27c20cdc5db0b421cc40cd489783661df2448c97d16022b4c58d82f90001223e8b292ec911b1bbc13a898c90f300cca4d487784d252322bfc03d0afd21ae285850d023115fe2d088090fb6200443a8337117e3c442bf916690cf0efc9858bf690c7483c02189ab232a22542cd485d86562af242ccc4f12790d461a8825685230a443eb4789835e06d43c48023009627c4033898a8bbb17749c245a58b4a217c010876117f1208e8668fb70fff02c497547f599d2470c3ac47b5899e510a3bad28d07cd1dae5b88b6f009d1da64f789eb06d627a23b0c2d705611a5e38f858f23191a3e34a82588887133c221467181121b7231ec90104b1176600780190036171c9c145d7802232322d2c2d928410d068f08e5919c1001e00383408b33001c95b4597800e1fd2093c007024d1656003933e8477001c11d4587800e1ed22c2c0070ed5160e00388968b03001c3ff456984d225bc64b455f84d2088464f824919bd143e38f867089e31c7c9f744959d9e1702246c06125b512160b2877488d7196432e85fb18dd10de0b88552885f06243ba438da0ce0c847fa432387b60efc1918b7316410c8e1ed83bf1b2d0bb679e8a6709ee3d6214fc2eb13bd08e65b589d514c62cc43c782319c1608d4278422f96d6298c2c08b5883e302b40578c8682db11ec5b7855280b715140b54053966605946b7401f824205b2003c01f00a6016c00384ab1869001e00f805b03e22fec0038c4100a608bc28c888d0932308a0f8c05b003e07c461480071882014c11784ab10ee30d20f8c053003e001c02d8c41045e16540f88bb90956126461a8c230e62549c6178867071a22440f3858683e3007c02d80531f7e30ec0268007188208bc2ca84990956308c61a95270e6221ac433880b11224dbc2c38c0903ce44d202dc4af00a7007c003822f00a6016c60b8d5703e220041768cfa83e3452c24f95271a79016e02d80530462001c11785150a1e55146e38d9b03e220048a4914b19e6549c6b6842f1b0d07c61768d0c80b7014c11781f10bba00d402d841f0472215440582ec80b708c40f88053006a1234003805b1b8d08e61178007086e34520f8c22f000e355c1188d4b111a34f400f849f182d014e118801f000e08bc0298c171aae352c0f8888d093e34f20f8c05317aa08c46a5801f182e121411785190a16351c62f81f11a85014e2428231045e125402985150a1e08e4aa28be91b3607c69c5838d013b018402f899280a71254118800700a6371c020805b8646157a029c495000e08bc2b4803f086e2fcc6dd8007045e00fc21b848500b6374c14f8cab0086177468a80531aee07c442e880b1715014e242802304621654235805300ca45545c2405b808608bc01f84370046001c3b48dbb1aee11ec032809d033206c40dc87891a2a00ac197812500b515a624a8007045e010421b8c8117e6208c6dd4495845e08c400f8c350a2a01042464485892a047400f848489c344f453844958462007c24a801f045e13842b48515023a30d22b4c035045e123419184370abf127c6c344378bba10da270c01f000e04746204495823a305a246c22f0bba007c0038c41186a10de24a95288647157ca934231803e001c11784b30936310460b8c232a4e21ac8a5880b109645ac5fd8ac9003e08bc2878c29185e007c0038c41045e0b14609821b181a0e341768bb883e316642cb89c0803f0b1c00f8007045e16642ca859703e2355c6dd82310956371c28585191b463204aa584990d9616d46c68dd3150602942438d7710c617c442c843713fe01443d78bf28463001c6dd81f11aae007c1918d770932363411884ab1b8d08c60528007045e16642ca8231090e3204433804d10f244eca9785b52a710c8e00383231ba636ec0f88d570956371c24684991b191236003822f0b3216542cb80a50462121c640886710c621e444888592a5e16144ff8da303ce0e345f94231814a16642ca82308647001c6dd81f11aae16642ca9157190212ac6e384991b1a0294118d521064507c60038dbb045e177400f800703e235dc1188da30a4e10bc6c68bf5188e145464091d51b8e4ef42de854b0ad206d45c3442f8a4e13245bc4231800e08bc2ee850f17ea54bc6c688790936214445d8dc683e3001c1188dd303e2114421741f1800e08c46e9803b045e177400f953d234636346d181f11b8e22ec425914919e610be1508bf283e3) (q (ReplayFast.packedGroup 6 0xb9c3a884ad095e0f6c66485e508de008c16c891b0c42191c942475185d211bc322891b22ae12b425584af0bca44ec008875105de21ac8b748df993e475a364c91b0d924e9a43dc9f7019a28d2435cc6b044d20d65588e71057a3c12274c33710ba13a22adc96f0ab5175e2eb90568287050c9fc479984b20e2442f477b90d643ec28c8f548ed71dcc15145d79e4e175c83647679102160a373cd5b29691b1636485ff08f9197604d91ae8cb70bd414e86768caf3c0415f8f628c431c8c48d45dda4f64574562437992e225b20cec0f10d8900de25584af033a10dc01b8eb11d5a14342bf84e8833b10dc01b829b08ee468427483790bba201c45184af1d62146439881811d3a4dfc28192f30339177619b803d14bd0de68d084af1d6900de2388121053611dc8d08437017e00dc2ee84e90956177c19b84270b6616d416390691ef64194688905f0f7207bc43d880106f2411489990cd218a04949b089f9240a14141658c8711b91776163843709d2468482b84ab09324194827833702bd175e2bf906489d312bc75b84ad058e41b221bc43709d23c9a21bc2c71ce612cc21b44a7889e519a21bc4371ce60b1c2538f26886f12d42578f1d00823c8c79381190bba215440582bf1dfe10dc5de45078112008c2d885bb11d913a625a8e73094f0af40168efe88c70e1447c422384da088a21bcce311f206361c28bcd016227d42e18761062a4c8c6058013031a2c5c47e427b930a09ec17643f590ba37e213dc9fd0a4e006c60886ff0a91026604c895481d303a41fa86590cbe09ec01191eb1d3218ac3cb89010e0a0a7481f824c84f70fd432f865901d209ec55e91ea84f703a474c827704f636b412643f58b1e03a474c91ef06ae0fd4a048ce687eb2a1c074435780462a02074ce9907ea163c07480d10196033c1ab91ef1d32034406580cf06ae008c4bd858f141a505414e8abb0f324e246334357804619747c48abb141903a674c83f5086e0f3407486e506ae118c7c4802309ca048498144638b1e47bc07443578eee1dbc179869f05d6197426d84e3206e15443bd8357056248f21abd20f04232db475f40e987ea10dc2c7821101d208fc2eb40e983aa00840088e99192a50241e6858f06ae49dc18a86b1281e0bd413580e912b23d1a108ce9907ea10dc1e6858f08c6084413582e90562129c14d829d09ba13a41ab85070e0213947b685c3206e312495e450784d6080c089825689d33a641fa843708c60844253829d05360a5c13594090b1e091c2728195193e25ec81b8553170e01340d444a784d60f342c78359141a0d5412784e5193e01146058dbf054508461fa8e9908c610dc1e6858f05ea2aec9c69277042228341aa8c9f277601341b7854d2121118e21b8799122219741e6923d29620d5c4748a8a886f163c74c8b152242089c1ac9277132a3b8c2a984e509c62aea108cd2d26ee23a48e1835506a61dfc10843ff852a06421face9914150e4e3cb88ea864705ec131807d0ecd0c3639191b885c3195c32d91ea84f32f6c1e191a51b65076e11e8eda815b011419e81170b52465405686ee82db140c9798228809f013c3b5816a805b00b497a80b90032032434e82f50c860acc50f816d23921984707808f03b609e418683231f3e0b82191c2a31bf6321a186d12908023404138843684f31db41fe839883b74bd405c802101920bd432182b3143e0e148a381db0f3e0ffc3768437160a15220edc0c904f2100413884370626090c399416da5ea02e4064869d05ea190c159879b16365562016c69d0c8612b4064827905ce0b5416c84b102da023c33081db054620d4226862b0c423cb44c1830d02e21d246d584a71bd6424401694fd1b710c3634e864302da023c13c82d503b60a8c41a846309b218ac24e84b105ce12b40648b8926d632741868161004246bc83c90910546182c1878b20861b05b416a81db0546023c41a846304f2190c64e936b171246bc34e86610c5612d424e84b105ce12b41fa90790e924244585914e83b705b4047849d0d3a190c33082d509620b6417384ad143e032413c82a11f9a0e4c38f878109d20c8c9b5808b01222e7c01581b3278a1b9c0ed830d05da3a94571432389d21a74321816d011e198416c84b1093a12b4321808f04f203249e2875900ca30e496d8bad064513a616c869d143e0b9c258816d011e1274321866104f20a847e683930192026c0b8874907e90e4e321808f0cc2162425680c904f2058401084e9013605c43a487450a0e37ac84888df005a0e4a274c1610c8640f404780c9241e1bbc9e286e70647338c1768ae282db0b5450f80c90c8637ec41a895502da058481e8c8682db1a740b6849d29a60b546fd883512aa032419193570eb213aa191c2d509621a740b6849d29a647246fd883512aa032417384ad143e4e341918b6f252e13ac3ac806526b254d44c2831309d2093447c44e989d22b4a191d38d05aa12c40b6849d0d1637ec41a895505ce12b450f80c9047a370c62881d71fda3e2c1df832309ce41ca0b6c2d51bf620d44aa865f106a1a7416c8a1f093a190c0648279278a1d640328c3923d62eb4064864304f210dc0b6815d207920d616c80c90c8609e4a84846b093a1d649e243f58e3e0b6412c82d509620b9c34e8b1b0c8612b40648279011e12746f58bab17fa162460f83f509b2) (ReplayFast.packedGroup 6 0xbf446780a10c5e170c3208fad19963ebc1d680168143005c45d8851114621543e0884b10ea452428a82bd0d3a0e0413e85bd0b6a17248e48719093a1cb43a48fad03023e7409c86b3165e3ebc05085571f5613d4230851d088509f68a59149057a1a741d68faf01423eac230849d1f5a02942ab827d090e3e742608ca3142d028643a9149057a32d401d8149089e17c46e5851f0806101c05084c1086a38441b980fd270e03fc2cc4435824206dc0228d8508f623cc9078023026e167a201c05100b21ebc70843ada3aa2a0c28e8fab089e17c44ff84351c2201443d743818d461a947d791d5150614747d5801f13fe384217ec8bb10a2228c28a85e10d3a005c23c862d16be1cb43a287490dd21bf448d86c1126a1914351802319890be686284ad086e09440f6912f0bc20af47d985171b02215440585a118f1094625890c483db431425890c5095a12747588eb71d4e1a747448eab03da10dc31c80ab0a2a2b2442588512296228c24584030aaa3ab409d937f0a0a3a748e4872d030107b67538eb722d6215440585a0833b1c4c17c83ad070105bea6082bb05863a5a0b4d4cb0fd21844240412b9242479c0588201041a31cc01588bd05ae0bf2067cf9110b5002623880cf008e518400484ab095e07b2004c4ab019e0fb4671847702d2340402394611a2e05bc095908d0012409a095c7310a322b9a004c0cf07da00f40239461227617340b486e902de338c3dc812b033a2004840829b1f0205b40048ffe82df425c25782c71d8505a62578477008e51840678ce315e20f5486686f124ad033e0238477019e25d40b481b71ac616b40b7813924c1033e4908251041a080406780cb0b36262c45f42518242011c4c4808b095612da0f6d08f212e0fb4113956b03da1464522419d84a2168204bc1b708f6011402f807880132084899833b176a002404b40eb84e203ac0ed87370a79057692b82c51de103ae3d0808909d609c42008771131a05740e180450972243429e80eb033912e6138815d038601143d0808909d62484266849301162e7a0aec7a1011213ac49084b912f2124c0ae44b9931a18ec29e415d8316093c3d0808909d609c4200877109ae091c60381ad131a057449084b8931b1e8404484eb04e210043b88921093e2634936853c931b09c43e6808903860454486882524f600aa486c06513192096065898a8f9b0044663463b82ca3dc20aec15d104a3dc229ec63b0122022429e915d096a3ef229ec7a1011213ac31d808b012209c4490890d173e124c20087710f9a14f44cf8e85037d14f6173827112de02e40c58b870b7614f41594a8b97ca287e016831c921b1e8404482e704e2093c3f38b530b263b8a3e6c08907562e7a31dc15d04e210043b887a1011224848c881c322f60b9c0c384b913f60eac56f8ee287570eac27544b984e245ec3b890092322070404481a9009a13ac45a83ab8926135a0aec15d04e210043b687a118e2241404482e7075607048c891af038621840c38017121618ec1cd8ca11ffa0c6418e804901a602cc3759071097215d43e6463ba3ce18ec15187bf1c1e2f9231dc90d0ee50eae173801702ba09c4200876d01220a8414d808b210e3dfc1d583ed0656358c31d490da9a62f921d5c089124206b42c9831d11ca2f5c89a839882bb09c4200876d120a24841d582e70a7a24340df81c30122022c0ae86ef07320e6c05a8c72921b09c420087710eda1e840448247049e0e6c919890c8a7b14f413884010eda1dbc9169235143e091c0c2839927ae2e1a50fc2e704e210043b68921037e070c0ae93570dde0e6c2dd93ec8a7b09c4200876d0ede24848db818b22ee14f414d815d2ad249c2412c16502c61e844908825011606b42428b5300552096173827108021dbc50f8c71120a058c3d091af0bb22a2c88b88249517242c18948ed8bf623b2543cfa31f9d1d363a689050c5605c21b3c36715e11d368e882410962008c47a846b27b909de17782e704ee19fe300867e84ef197c9e282e7150e3a6413b879b15160f2c3a6874507f613cc9148c010cb2172c24e8c4295170a743cd890504ee05c432c8d44950f0a5c33f8277150e197c4c14a8784ee1e6c7c48258943f218414d923481270624906408d811a024c5eb49fd926a48144b7816105b2427c12b478180421e0418a49f58c56181a4b8d357201125b62a98016923f2b7448f8aee865316dc52c40f58f360f2c07a432786520c9c08c401792da42a42578017206525b625a896d1d5d005e82f811d002e0b148128ba9096610dc82d8d31031a2f7a4b6c2bd005a3ec24acc5e5227123f657584ea91db119c99448a195ca276a417c203041e095a3e9c49908f91efe2dd8f0a8ea34f2c0b583ec888b2b544de8a8915e62bbc50380db226e1f4c52a407f8ea223b49a288ed0dfe1bf48ab84ad095612bc03f8227193e09b423b855f088a0dd441a88f7218a11be0cf8a0680ff23b437f86fd0d3e12b423784af0bca01fc200829d047a08fc6648c3d22e6228203fc3ef11da1d44011869f22ae11bc25785e507b211dc31084eb093212ac1ec868b0dd212b426788fd00fe0dd6274883480ff443c41a8c1911ee431402c819f06ea20bc3df807f15de2bb45238e0d15e523f633a9173056923b63a880230d3e455c255846f095e23b411382e707a6188433e84ea91db)))) (q (q (ReplayFast.packedGroup 6 0x2dfc5a58aa71a120ee43c785a886cb50ac1b5895f15262cdc5a186cd0ca618cc33688c7228a206440e87110e1e231443892af0de50b269f28f7315c60dac5c7420581e20812037c0f100e209a4164948f00dd0b2616480b301e20d940d7801686cb09a423081c2859302cc23080b301e2447c5858459016603c403884df01e202cc0388269235e17647e18089004605940e19191223e0754029816303321e8c57b8cc32122329410d84b104fe52bc87682c923fa4d9416a843a8593038472b87b700ae0b22059c1d501e2152488f80b283ab03c4038844d03aa01be151922d031601ba0eac44d01e2014c03883972a9616d40ea8549223e398c00b8a171c3e0d920eac44d072e552c2d985b102ca51840788071054609a40c5917705221e241f0877303aa075c28f43e18316058c0448023052a34ac4c592dd0b164b1a1cbc0f100e20a8c226805302c609a40448023075e01740a993db035e15241b28295185a34ac62e898b18aa0e5c96e821b258d01be0b181650112008c03786231ade12121d7c44d22ee101a078c1b701360224011808b104a262c1c687d704d225bc17a869d247902ce509801680a7058c0b282690112008c02981b70136022c1c6898b01e21f5c4b78d6f251e104c045829b013602246538def0dbe31fa029c089004602cc0c48205052a014c242420580e20a8a029c08902c6059407780b3223e074c0b181650112008c8c58549052a313c62a8053251e3522059c07101660ebc1518549035e0a449b284a3049208141018b15294e0f843ab44a3a6ca06bc134808900462dc45198773131616c42dd85bd016e14fc9bb91de875f02cc038816504d246bc2ec9177002e284c6c981a928c212bc10840b380e2022405981af0546074c148c08900460a420e9c4e305e902ce2718269038646448d785d9291e01c40b2808900460bd44aa83af24da0224011923d133e128c471407180e2026c31581d3223e02cc74c841289272e345ba93c3167902ce038809b03a6447c31580b308274e8400b40b380e218ac134809b03a6070c0b18165235e171c313869f05ce104c23580b3087a48f2235c1650112008c936899e882709a48d785d902c605942e380b10f76104c10d8be4882709a4864891d0dc5074e23c807081e7022401180f30fad01c6038869f02c609a4044802303a6086c27580530826301c50280eb05e9074e03881650d3e058c13480890046074c9368c8f04ad074e0e9807102ca53ec34f816304d20224011846b097e13ac6b7849319a111ae34f80890046178c3168e0f0f7619044cf92a683a701c40b2869f02c609a4044829d054219c40778b71160a17644fd81d3079a0dee3fa84ea83a719c44fd8165011228140448023091a0dea038c1650112008c1238249040a080c6278cd703a60a7403888f508d61d5a0e9c249048e335c0ea816504d20224011856903a622d22b4c249048e335c044802302ca313c0ec81d704060814a7d869f02c609a414e81c3231601c418787210d35074e0db816503a6075c1018201035e058c5fb8ecd07ba1efc2b48cc88d373fb41ffc57b178641ca1f0c2690112008c0b2824719ae075445a8c4f03b2075c1018a8f02c646740a1850107fe16f435786ab0a8a149c1ee869b27ba23d45fb802907c12256948801690f342445478a7290bf06dc4a0485195ca53f23f1c2c5291115fe285857e8f1302243c44285830e0a123dcc14914cd074e12381d286630b546414327864e0cc227ec13f09f913d600884f48d2f0f3434b4761816a1d823d7c04110f1059e11e81668d230924348463d849218f2314c5e30c510dee890837a8017196400547a192a21402390c4610e41065e0cb82588d830e7c52746a595ca4b820e9c1d503a50b8e3cb82e2892f197c24b45298a522bda348c23d18a118f611e8c4a88c7118c671463b984a0d343cc453387fa0f3c3ef885f062a1a442da940a89fb14cc79c84fc8ba748b4982434595ca0d122e4d1ed2969023604691ae849701f476b82370495036603b80d9265516a68bf8bea8b33154c138948c8ac323dc862819f106914f617382988a73070423b85ac8a3f0adc95e42c393820b1c1618e3e89eb00840588ac4899b036c6bc92470f921d7c91344b999c631c4578448d81963164134820100aa171a04ec0430ffe2ea404e812a85a719a43e487d122fa22dc24682d2896f4b049048a0906d628ea246c2830546182c344448b9bde1b7c22f436189162bf45668361169d122e58987e284c3098413389ac890f15c42b7824725b911d64f7836914b5110e77682bd1fc510d613a8256880f48b40d4440387ee2bcc523856115d90eb63cb863c871b06b424642e180460b8436e438185424f1a1bac08902d609ac64c40399cee12ac1c083ad221e39dc24c80df0b6a11dc6808545219e16cc1c695010072171411381b9043e15ec29c8374807300f401c8e7c875b443c73b83810242126423b93c708ea0eb42018e77221e0e0423a854a8807546c35084ea875b137448684bc871b39dc887810f070300f4a2c41e1a61a0f6a0e8c5ef03a2078412b43738be2174a17ecae5071909f62d4802325d6010c62c886284a31b6c506413188ce04c20f6c019001e225408b91950b350606050802d219902860f6944b18f2431417c84ad225e07b412882bd1f6622ec42591492296) (ReplayFast.packedGroup 6 0x1d142ff951b12e109e63da891a845b008c48080230f2e1d142ff81310e0a1c0c5d693290a96178c26a852723b6112c12b9427286904c6651941904f21e5c1168fa708b604c437e85e311da55342fd93170d324f8c49a8c450b9650cc4c182cb0d6a4e0c25884fb288e26141e583cd070e32e421a427985220b248f894c70c062eb413c42c984660a5631182a2852302249e242798aa6328c11693c5011224e411542338bf60f72116c5ad0f2e23acaa6422b9416005a112c5f907b9082e2d68af084131e5c77d420587f60bd2101c8f9065a280a0ecc9210f361d5c3a98719162a179c3aa41d5932e246a0a1c089047a091c2c991e4816f2b2c0ea8073016e02fc04489cd00a6076417b814319c60c9c1e68b1911d224c442b90b9106d050e0a1805323360464101832b002d080e0298143233604645a683c303b2022401180b703aa010c045809b03e200ac0a28b3d04062c3c14d918a840740b482c821d0a1a419a0ecc1d50286014c14d8def161e23e20eac053016e02240118ec683a7008c42c4143828602dc0e1c05302cb09a41a082090e6d058e0298d28828702dc10e821f011212d41ab83d2816f014c05b839f1596050c445883902c6087c58c8165168e162c9fb416590ae4b5417b91fb15f5058e029855f1696050c44288d3159602dc1cf85790b1e2d348e0871102c9050e0a18b4d0b1e03c20a1cb3d01e215e40a1821f1632058c0b2c58b168d058e46a875d168613b49f1414381e2162c5a580b701e2082c2bc8acb167a0e7c5a3871123822364462814316861b34119414396962cf4565805304d202240c581bf23ae150c2cd90a515f61b940488ca681e3014c2af40eb8cce09e205bcacb00a631340298d5f03b2089c2bc82692626481c7b88b3d169a1afc5968b471632014c05b8545168614042779082816f2d3438b8b4b2382234c418885705ee245a059c0530455027e44087d10a4608dc116810680e3395c722406f88860afc1638e9480a7014c17381650112008c05b848d016e014c038826900de03ac04d865d223e0a8c1129365095611f2037c0b700a60bc4038816302ca09a410183c90b8e02cc037911f03860a8c04f9365066216c423587d32a9502ce0b1816504d202dc10185c700a60bc4059806f813601ba059c0530792086c05b8e99016601c40b18269223e45dc15192d3013e4d941d785bd08fa1bec44840b7836e01c415180b701e2014c13484010ede06bc74c80b305e202243c4936503a6285c88b88e51992534c37687730286529a0e9c0b700a61e240d78e9905e209a42e191c9051a3322078c26900a610043b78e9905e248d464a924d0f123154861845f2392332205bc1af00a60f2407880b701e7122c1ac40b781e20224011816302ca09a44948d6f00a606bc1e488e50406085c05980711466262c05b80f305e2022401183fd1796033c8c185e908da1522079c16504d224a40448023040628cc4c580b701e2058c02981af0792239410b821b073e3a6405982f100e2472418a885b23064b7c5ff808905e203cc63c8ad915ca15ea079c54901e611b40508e4315ca4e02079cb9115461aec29540f180a60224011816302ca09a44948d6f036e0bc4275948f02ca09a449480530792080c10d81b71d3201c4044802305460ff43b98a3312862cec4c58c37235602dc8aa40b380a60bc40b1816504d202240118c710166151c079406f96a61bba029c05300e203c403740f3991e24a2037c08900e2014c0e9806f043e1f941e9911280df014c038808900de03cc57981d3a36a0b8424a40f380a601c4078c5ad00e206dc0d78291054501be565878f0e5a01c403792f100a602ce03885ac80df014c10f8bf7159601c403785ac813f1dcc691829880df0a0c10f8ac1011226f40d782911512036c5f5883d22fa0a9c166405382c6059413480890046014c07881d500de081414180b3035e03cc0e9942b013e0d941cb8ad5137a2b2c54493e5291e2ba436688cd27420a542178c4f131631546b780b715ba451438687110e262bb45608e5306124faa04fc05303a6027c0ea80f104d202241f0948f080e2d345c889e7059239345cd440784d203c4044805303aa081404f80b30f1201bc0d780f303a60f84a4786bb080e0dac915906d109a31e2203c0f103aa02cc1cb805303a650ac03781af01e6027c102828302c60594044802315262d0c3668407052a10bc627898b18aa35bc05b8b370cda104c4698739168e353c96e93eb0a06170c2da905c88272a4c1f285810b2a1c4458c8b471ca6445439444078d9a4e8457d93330de90f865b58b31118227520e9c1d516d201bc05981af01e602240e940b380de03c4038816504d2022401181c322ee02cc23e848d0932138c4b9899e813f027c00b8365013e08140ea80f10f120e5c9f283b9858e3ada1cbc26901122d645718b8f167a2774a478e5486cb014c5a6836503aa03c4029826901122bcc5b58b9113ce523c4e5436580a62e9a04fc053013e0b265798b4d06d62e9a04fc0890046058c0b293a1040a0a542178d6f051e0a0c0ea80f100a609a49cd809f15e22b5456e8acb151250aca47866d1a120f7c574917d10361b3441e85850e5e2faa04fc2c901124e6c02980f103aa081414193a1223e0a3c14a8c550046262c04f816302ca10bc6b780b701aa09a49df948f06ca)) (q (ReplayFast.packedGroup 6 0x4cda04cc0c315c601dc592825d13ba2cf405f80990fca2c2204cc053121220f441888450fa2099c0ce933d046a2e0c080854500e65552006ca2d15c6097459e80771e7e2e444ee8b8d01320032061ca6f171a097403b8b25074a4c545718b3d195220f441888450fe2210441381c913ba099c0fa814f145a030c5c880d916120d74a178397170503666548ae3108a1fc40e4826703ea053c3f28a2c818707246a9819d05ee47ec58440998ca2243c218407784ba0bd4571825d167a0ed406c8b8d04ba2cf43ca89dd01860664571836907f22114438883d04ce0f7c4bb86e901fa05ec03b849316ea199c487933b01ba248c5e884c5085a173c052802f0b0e31d444e914b0f4a0734a8e407781b201dc07b867d260e0ab4315828f2352026207ec0c300ee2e0c07e85412985036612e8b3d01862b8c1b4807701b20ed426c80fd971a097459e879513ba06641fc884510e21ba42498b75121e248c5e885cf0a6d03660618b09171a097459e879503322b8c1b483f9108622cc41f88ab108a1fc4420882725920364537814f076e29bc4ee82671c164c5490940d985ee2b8c8de8b91064223ea061cb8d04ba2774516821f14de2cf43ca8d05145a01dc4ee825d171a030c11a8b3d04ce087c5378ae3076e488442287f10a8e01cc07e81c503e9030e59e8b8d145a087c53787951c1501de4ee80771542036c5c6825d167a1e547058a6f15c6087c0068a2c80ef2d645c689dd04ba2cf43ca826712ee0b2c57183b524422104422887f104e1fc40068a2d043e5414537931516123414705835d00e600cc03b8235046e035c0fa8149029a07043d48545101e2e0c9928393051500364ee8267076a488442188b3107e22ac42287d110821f845ac879512ee0da403e8a5501b21d8c11b80d7262a030c0d0813102962e4400688fb199a2f6c2e886b70c1e19943fe425d8882112c516825d13ba11740b58a2d0f3e2e345378ae3029e10dc1af8b0905ce2a8433480db08d6231c8d382830fe608fc20082a7164a0f2c95f8b9088d72b8c0b58a6f145a053c21b835f161220643f0846b0c56258a235cb8302f6556c5ac445d889611040b589dd145a09745c68a6f15c6053c21b835f161210ec97982e716b20a0c550807d1b91116e36d89f50e061c14a13854a88972e343cf82e70fbe3a64550844b16491106220821f164a110474c82e7171a2a84225c3b117211106537844105ce2a845c88d8b08962e3222cc8e70509112e4ee8d891649110e3938705025e0eb48f74441971a0b9c550866918a627721bdc16b06f510ee315895686c7014c8eb40e7811228b465c8b3d0d3e182c13280e716b619a4154836915a5039e34f8b8d167a099465c80890c1625ac33488b7115a0aa4438917d06d20d8c56d80e7098a131c90c92831a1210a47bc881110d24d542aa8cb71a562e0a21ac5c51fb90e561ca9490885f014c89a440999fe014c204416982d205ba20dc6430519104e0328c64878b0bb465c437b878a1d6a12ec25d20f5090e2f2845d0ac504c61ab83af0f2e008c2c7850f0e36478c09886dd0486170c2da837b23d5090e011871b06ae090c1d6440780a609a41428da5012230521abc58f06ad0f863cb87152b1509be163826e875f1a7c34e858f05c50e5e3cb898687271b442fa852486cb1a7c36d86c6864f11cc83640a7837225bc05342e1822e1ffa164c0530381091624f84d683bb02242728d4083a30d7412241c5829207020dec6d50d69017e02f95348307008c0d881b90122022c4728bd71afa2dba0afd535036e156208fc053037904461638e9a80c74a5c96d8c85261d01063cf951a8003010423b8063022e44140208063059244340008047004654d40f889ab023200ac0cc812520da21749ae8ed280c7010424c8041220a12ac8858ef505920004874806321f6057ca9a8111023d057e08c84e902bd047e8748041008e4414255910b00c643ec2ab8ef50002047c16480df0b7245540e281831bc50716882885f02321dec0f78a6c80c744140008041023e011c06f85b30b6a16e403181d0823f06e408f84bc80c73bd415e92051fd5010688282c9038a42fc0318199036e06e408c906d10ba2e2c5d7880921f6214c02082a1221a113c86e93590a4e16f49da84d117d9010685f8041038a106a031d0bf220a000416481212a6a046402081c50542443483681dd1012214c03190dd089e106a031d10505923c3c9a990fa80030a8488680631f360b84193811900ca437488282c920da21740ee88012292000425790bf089e0e4c6ea400185c20c9c0318f9b00ca43740cc84af20da217408c81c5217e2e2c5d7880121f644cc7bc8339067608a400042e1864e0b8485f906d10ba12641b2439398c61eca1b2c32702323bd41b285790036006488290e902be43ec1ea82bd01be3fac2d985b5134227e492143658956442a170c3270232018c7cd806521ba17848368b8b1002202489988531ef20cec000836517660b821b2c1190a2205b487d4327803633b488242e185424432164c47b22090a4616e936484f30224505416186de005a098c06901121d1409880e902c208b62a5801682c31e5c0b040698f2e1d142ff8131045a0f340348161aa360e4c2208c9b123501a6224801902c24a2c03486dc845b1d141168023052209e475d422d8f2e261c11642918f2e) (q (ReplayFast.packedGroup 6 0x7fc6ac8227010103ae1778b4c818f0334076836915e603b413280cd077a03ac26e80c681db022406682ef049a137427280cd19460bbc01380150242022451c930101d6065c51389070ca207fc1138d5881d702241798e92819b033407580ed05de0f6c0448a59143a0dec5a640ed89ba0bbc07583bf0112512417980ed14f229f4063c651018d03b6177808901d651241df80ed0af213741ed80cd01f602241798751146903ee0448795018e194451c814f03f103ae07580ed802a009c08e83b7097d03ae07681230226033417785790b1603ac591866b18620fb404480fb1722055451c40fb85de022415686bf02aa186c50e40eb8af2137407680cd01120bcc0b980fb03b20ab435f81dd146a03ac51442ad85de0bcc65c8b8d167a194485b41dd82aa10da0ecc2ef01120bcc5a68b91174a28e40aa802481f70474013821b219903b606682ef076a0f0c5a640cd89ca0bcc06689eb09ba0bbc013801502420474050812301da0b1c69a40eda19a0f4c1c58cc1269103361778089131e0bcc26e891f159503261568910806b00d420e40298bc6187c37e8c44804f048c09082e905660bbc06680271a02032408982f32392137427280890b5a152c0ec912b16c22fdc68c864d002a0a8c752896700522672066c027024251e432c865f09ba0acc01381230226047406484e501123f342a581d901f60282013c2b305de139404486450bc603b425884dd0cb215dc30f8921125a009c5db839f03ba0332076c4b109ca1914091811305660bbc0648015011203b40b594491256033437f8529130a137407340cd8c16005417983c505da03345c640ed85e61274091811306ea48bc07685ef23921412076c4e50c8a12741c980ed05660dd448d82ef10f2039a1c9c11d05660bbc044886b09ba4e0c4bf43758bc60bcc97d42b385de139404482798aa64c0400b42278c8a1882063c2e9018d065e04482f3146a28e450e8a1905d253544fb40bd96a602f200ac015009a044c1ba402f8c8a4f1a00ac015095612bc25684dd09ca048404482f3032e0e7c01790c50ac201bc08882ef0e6228e40748a1d13da289c51a8a2918b6182c30882e3146d065e00a84ab095e12b4090808905e6433467182270eae0b0c43982ef077e1e12017c2e9005e12ac25784ad09ca0bbc7c38089032e54042a941d9994606549118256805f00bc00b414d8c3e16b2017c015095612b401782ef04f204bca8080891cca1944588402f83b200bc27286cb095a12ac36d940915020bbc257814c83b316b4017414d832e2f92017c2ef09ca12bc25682f3005e179465e8dbf0f7e0e4c94a9287047e093c605923d070a2f92017c4e50112137465184af095a04841089036802b12b426e84e502420224017801503b2053417782791946336c81b41d9802a16b40a6c02f0956126426e84e50112152c07d8ca3185a1a2c69540fb81120532063c93f0dcd02065a68a9307622c6200ac2ef005e12b426e84e50242022407d80812a9a0a7400a82b30b5617ac88290d11cc2514c7ca85df00660cb43d387ab17ce10aa00ac08105d200bc25584af095a1394090808929f61b2c2a580151a420824097886b09ca02242a586cb0956126439f80c70ade30141018a06818f0224a2481230226182c17981d910f62cf2040c02f0112509c126402f895612bc24c84ad09ca048404085e51c62413c75a802f2a963ad407d80c68103020437484ad09ca02242a98894810312ac2578499095a1374272812101f638c48278eb5005e005c06391572a9641a42e6808107f20a8a063c0a520ca41b421b81ef018e1f1440485a087f3188c822419790d60f6a00cc0190042065a13fd0ed058e09fa1dbd38f01410c1602980e884bb0bbc12e413382660c1204ec11701390e9616d82988743085c41643938bca17f49d342b38bca4e9a145c42f279901563858055067909ee026842e84e717e42fb8bad29a5087e1898c250f3a47220d9c2c71bbe0cac18c8f16835b022c0d681b3008a06dc044829b05ea13ac044802301ee1df494642098f2e110a0e6d1d90f75068635087a282fb0b9c1398c710c561a7c312821f19c609ec1f0861f0f3e100411e8ecd1242182c0d085c302fa073415986210cc611120e6c9211992127c2599577181e139a0d0c1cd04e618ac34f84eb0c4a087c13d879f080209044908cc51336124426b8209157e332425981a084131e7c4758221239e006c104427b8c561e7c200824104e6087c0e689210e9a2fc48e4862d0db208848e7801b041213aa110cf8504b9087e6388ecd02d50826393870502fa3f7c24884d683b3219453941cd8956187c0ec807f039312bc2568be4838b192433b41a184f609720ceca410ed20db423a41518f7e0ad2066c0cd16790536177824c829750a40a88155148d04ee029805522210406029892681fb0b1472440d98cd21e4434440998df6424409d82ec80ef006c4739318801b2b8c03b8b2501322e14061800d02622e3412e8b3d13ba099c1d09221107a20c496a89f5161102660068797018604c403b8b2513ba097459e8267171a08241cf922113ea18ac57188411612546c413835d285e2e0a006c25d167a277403b8b251722242441e8831108a1f4479f80c304ce2b8c006826900a6026406c8b09033a4b540e38b850b16088206cd1fb03120bdc1b1932700e6) (ReplayFast.packedGroup 6 0x52141608b1f12960f345b5414785e6072c1ad83ef0976051c4ea823114c5051e1ad83ef01c615e434e86a103c1038e1ad83ef0d3a038ca6c83e90d2e0ed417d40e383960d6c1f781950d3a3edc11c82a505e6072c1ad83ef032a0d7c41e917d0d3e014405f868104a60a8c71185d500660a0c07189b5153a1e4c66c84db028d038e16682cf01b6038c2f68bd886bf45c41f8826713ad08e634e8cc904720d6c1f783e90396065434e92588473072c1ad83ef032a1a741af90d904721a74845435f83960d6c1f781950d3a1a5c11cd4d924b1072e34f879d0e061b5c2d68ed5039608e4174805304d2120a11cc2f105e608e40e5822e86b70bc459841cb875e298c179835b13aa036c178835f16c60dac0e580c51f7615f45ac436b875e0fa21afc69d0f3a22221adc2eb15350d5e3cf854506b50d0634e93dc8603397c2a942ef87fa3b52140ccb7145a2be41af8ac68417039460c420180a60d0208bc11703e24baa0b7c68b11ba43649624051a05201443f1820a80a312cc846805107da05bc10090748417424c02883ed02de41d4258908d0403145c155416f82de12b4849416f895e5222028c16f096a01447e0909283f3358c105416f82ba00b40b74051813a38f40198015005a479c0959093041a08040288a331f06176c81482ef050207e440090012266208419d828906020b2c1bb8c9083f31f8c00a80b1009231cc8f3820d040228cc0fc42efa0520cb484a412b809204aa113c023071a089a13cc69d05e609e2174c2e9013600e2174c4e303210ace0d88cd683ff11ec00b41659d420b1c80e403982ca0984129869f03221a74179826b010e41242d68d0109b61b540d881b9036e00e402384ab084e1264a808f3b0b66433c0ff8caf00de03c45cb41ff92de0acc902837d056d00e60c8869f0b5a06dc135825305360ba401c81fe85d3064434f85ad037206c426d826105e60bac159c96f13622e8213cc35714550596178827927420592156ce7f058e3d9a13dc1b103721a441c2876104ad09e614d8191246a1dbc6f7826104f21a7414d819104a6462c91e4279870a461c132c3850b49098612981910d3a0bac66482f309b6060c5f24253895e094c14d869f03220bcc011869d04c248d424f85e91f2109861788165053e4e82129c04305e6457405884db04c10596129804305e605948ca819101160bac26d8a1b04c905960c8825305e6045434e81651045094e12982eb09b606441798183002d09ae0c8954f09b64e7c2a293b484cb2dbc00b42618322014c179802318b20bac0c142538d3a43120c8c2f303220454129869d0aa6018c5f2419184a60bcc14d82f10d3e483c34e868104c2218c132826b032a282c97981910aa252bc73b923d2ae216ec9ab93e905020b1c40190d122021384859419185e60bc4175825304c209ac50588630536483c34e91190aa606445cc923c84cb0bcc14d82530d3a0bc4130886312da282c979855106562892130c2f304a6483c94b829b04ca0982135c25312d90996178869d260202049798fb70626170cab8426184a60bc498082f305d6483c34e882312ca3eda129c2530d3e16b2129c54b0d3e1e74a8d41ff8d3a07fc7464227808a225a0ffc69d0d02264460c84a706f1045645f8053071a045497541f9813a0a8a0eec2d526c507663898252832f473c13f4195832a0bac5488a9d06d62a120cac1970976284c81b8189032a1a044b480db1662099c70581d900e6022c0488aff0f9e210c1fb839f14c6014c406854918b107660cb84bb01b640dc50981891662382c1b18a6506d6290a0cbc2f31391065681b8a1305e6065437286a10d2a096426d8ca31a561c741178238832b4bcc0ca8053142105de91684490c0648d207cc99501f105d602988de82c7099c492921f156d0556723943d08aa426a0a5c05310ed051e06d80dd152904de23482590a5a104a091c0e9002d048683f92d8823b282c4b641138baa44fa07dc96723f903b62a6801681bf29244df40c3a5f63462044c07f036a037a03fc07f1a520224026807f02c61c1a044c07f0a8e026c8c8407f80fe47ec04484eb0932030c06f954b22ae06dc2d880ed049203dc3b540eda2ae06dc2a293c72012135a06fc04d12b216b2061c53901121264275807f018603ec2a280df0376061c6c940df8956022424c84eb00fe030c26b87790a8a008c08980fb13c247942ba886481871514255808900462e0402380df08ee051c2da80ec80ff09ec29c84ab095a030c5fc807f0eae288ca80407f818602242a384eb01f612642a281bb00fe02242758187278e135c42485bd0125044e044854709d603ec8f285450b6217942128b87278e0eac5e340fb8932151406f8477278e16c426b890d1091030e04484ab0fce092424c85450a0615c425789f3007212b4127802303321ba40dd80df006e1734540885d2586030c1f783be8187363c061879510ba09842018ae909de2bb2076cd011e75039e0ba81770f61031e42e8d4c805f003c09b4027876a4f2200ac4dd09ca009c1778015011209e43cb80c70a9635040178ed504b21c7c6a4824d01d609ac2c7811301ce14a44ed40eb82d610dc066c14b1975031e013808905de09e43cb801719fa0932040c551002d009e1778027002a048404482f3019a031c075824d26022d244ae84e509ba328c3288b3105d2))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c96940bd85ce26049bd40b3810e1a740498dbf054612c435984ef05ce0c2487c80870d3a12b484881a90a1d024e18e80870d3a4c8c5af82a30126096c1e884ef07b614a4110871f0e92125c67c409387f60ff41738c6d052e0d3449a808f076d021e34e8087021e02f48e4809327524d3c14d855103b60f6c1ec82e725ea02cc991831307124bcc8e780df265e10d20edc10f01260a6c9d480b30a66034a059c2a1010e024c08780630aa2080c25680171e4212c401687b90556042a049c0870126014c13481bf0e1212c40594093812612c408780bd07b20bbc91285c4812712c4087869d010e02f48e482a107b616b41fd85ab15e20bf40499323037e095c2cd804516a631ca085d12d1d9102f634e8295017a043c3a287490cb2197c1a0867d00ca137a05ec2090cbe196434e829b091a043c10284b105ea438c048808b010e1d141cf80bd25a6468424e84a703b6042c84888510a49076e104869d012202f43389142817b12c4087865f0d3a0bd479982090122022c10280870fce076c23b84b5093a02f2104c10f0d3a0af40318087096208248d082ed171a2a845168375171e343c5ac42ef8d3a0a5215ec29b05ce034a0dcc69d048203dc8e882f4821f021c25a8a1e810f021c14d82a1021e0bbc069410f8542043c68083810d3a06e4020879f08261004120852a83730a6c069410f810e154a069c69d052a00b43ba4087837206c42d8829b0d3a534c04382e70b3e4d5c8f8852d0a8a4a343d189fc810f06c40dc841b0d3a0bd42d891c9012206dc14d808719c6080c8c583110792034c42e867a81bf12949a1408795aa021c25884b501e1021e34e85b129a602440db82a1021e034c043935726b215145788ae31c723d0430880de810f0244069869d036206e420d82f5036e16c4150810f052a12c404383d909ee12e2043c091036e022c150810f244a13ec5b782bd1c0e261463e87a10af6021c9c0943e857b1a7417a81b10372106c5e982bd04ba2bc215ec2a1021e0af405045b185360a84087869d0cbe12c432c8295096a00b43ba928d0f3616c40db81b9091a438c61084dd04062bc427bc0a1057a2f4c63e84f70de22b6215eca87057a39722d8c2a1060116ae82d941f21f916a661582e727a513ae05c84ea8b431a741a091690a550bee1d782fb247e0f120e7c38d15362d8c0e78b1e8b3f1a7414a83418cfa03dc1a045938e6a12cc86645778b260bc42bb45938fca0dec1ae82f106bd05be919816e8aff0704044847c86ff418c83584370afe4152153c839103e0a9c1bf8b648b0f099c1b54253887e1d6200ac01504a50d0600a8340825700540954227802a089a110c01513a1037e00a80de81f3005407c40a7802a0882011c023014d161600a9536830700540c1405f802a017a006c01500190236011808c8413008c104457d80461c6a098c0150261018e00a806283ab008c0ea415f802a057a102c015040901a600a806883a700540e94577802a4e62067c023019d0eb601183ac84fb005413e457580461f32186c02306190ca600a83288ae300549ec456d804618822b4c0150bb9158e00a865a8ac300543a6455f802a28122acc01511f9155e00a93448aab00544464115802a04522a8c01510c514fe0118a708a7300544f4453780462afa295c01527b914a600a8b568a4b0054295451f80462a02287c015152d000e01180028a1b005455c450580464da2005c02300150f1e01183c68a0700544f844fb80462f5a277c015157513ae00a8c8689d30054a1c44e780462b42272c0230c511386011872284b7005412d44df80461e2a26ec02323d5135600a856c898f00547e444978046125a262c0231d75130e01191da897b00544d444bb802a1bb2254c0231cb5129e0118e148947008ca1644a18046484216fc01505bd05c600a8170892b008c8c94493802a49ea246c02326d5122e00a8ace890b00549684483804646ca23bc023173d11d60118f8888e7008c6a2446d80461d02235c023165111a60118b2680d70054035445d802a349a225c0150b6d104600a8410888b005449e410b8046042a221c023198911060118cac882f005420b443180461c92217c0152a6510b600a89ae885700544d24427802a518a212c02313351076011859e8807008c25443f9802a45721f6c02312f50bd600a82f484eb005413a43e9802a26e21e6c015137900ae011802a878b00544e343b78046172a1d7c015136d0eae00a89d8872700544f2438d802a27521bec01513a50dee00a89c286eb00544ee436b802a26ca1afc01513990d6e00a89ce864700544f342fb802a278a011c01500450bce1e491170fbd0b3e19b903a83e3288459c83231689034e00a81f101a50a5600a84ea84d71944130423984d608e471a426b9c8209ac6f38e23065a2ef44048853117638ec25882c284d739042598e23098638ea130c0e316cd094e17a8223192108e625784ad1bce0b1c71f421184d6174a0f0d06d06423fe20e5c1111225065625984e30d3e136c25781cb032a188c01c82a2832b1a748c682eb1132038c130819483971a7434f84af01c612844a68039265a1a7c01c84db0529065634f869d2659051e34f869d0421038e17582f313aa2a6c17981cb06b60fbc0ca80e3028e0e7c1af883f115620f48be88450fa221044628d7915aa2da426d8b552506) (ReplayFast.packedGroup 6 0xffa049c98505020282046c087278e1a7417a896300820a8c91685a0805b024c017802d011a12d404a80f70cfa0b9c98394d907b6284c75e40958d3a2d9c15c94d30c9a2a6c0b082831bb20e32049c02d010e12b434e84b5004218b4478869d29a6024c916816081271a748e4809300422a0c01784cf005a023424e84b1096a18b4a69852d012a0f9c0b0936512ce04e424380a502d24542052c3fd0f31025601784d1099e00b4172869d2392024c0108a83011a12b4258862d012a2bc45718e4313b61844173930706c10256173869d07b61e8c27791ca8127023404384ad096200840498553012a5234671827107b502565718b410a91024e0468087095a1a7425884b5004218b40a9805d1bd205546fe832f03de291a046c087096212d401081750aa502060da83fb041e09d2017c081005e1a7414a808d012604e4010869d05ea37ec2778095259a285a04ac2dd0c75024e04083fd005e023409c869d052a00846fd82e70cfe18ea046c02f0962127493f84b5095a12c4016898504120be2040c02f01021a748e48021052a00b425d847908f63404151814112c60532040c0210d3a0a5432f865908f2137425d403b896a00b4050402f85de008434e844d010212b423c847b08c212d4258849d005a00bc2a38541278e34041d694d323923cec86780590af600ec04684ef0499023634e825d12c626149c1853c80b31a747f688a104ba3462017c081005a12d434e802f09de4e84050402f8102008434e84bb096a11ec2568c5708f22ddc24e84b108c211341f7827707f6534c8e4802f0332150c0ba83d90d1613fc2e2803b05fa0b9c22c8299067220ac1b8403b93b63ac482590411fea38b481a905300761064052805904aa212a017c4b5005a0284010854d23061a74a6983fb05ce00bc10183668103008423d9493004300844288081005a12d4256844d0dd6042a040c08d0bc6008434e8087053a024c1ee9407046608941aa852b049e46445ae808110a20d9a049c4ad01261e7c47580950d3a12c404c825c812b1a740978727075a4722049c0bd011b008406f8fed011a024c01080c30042037c049808d0d3a026c1018095040a136407c40df895a024c22680df0dd60a6c01080e081bf024c0468021018712b426c847d01f60a8a049c4ad012602340108087054614240d48ad481270084428402f853200bc3b9408d811a021c04685ad004212b4151895505ce0a3c04984b5002e282c5e780b30381024e15182830b5a008434e8b671426024c7f6820301660cf405040b3a35e0402049c5ad14262bc456183e9155e099ca3f8841104e4c7450091af0382014c36089271ac50236046869d095a11f425a84d905ce023c2d6802112aa0a8c08791fd0522024c7f6817103f21974203839481271a7424b80c2811b00b424e85ad004212d4173809b012a0a6c251822a8043023401080df062616d42e185bd061e1a7405980930a521354234829d0536063c08e40b38d3a04848e440938042037c189808d053a16b4043818f023e070409180b30092024a059c02101be0c4c34e808d053a16b40c7811f010e070402986ad061e14a426a80b3175a102a0c7c08d0042037c18986ad0b6a16f418782290d3a063c29d93650522091c66182d51e121d243d1408d8042037c18985b50b8616f434e808d0e4e11a2046c08d0042037c189830f0d3a472425889810455058604383dd0545048e34e91c8811b008406f83130b8616f4046808705460f742629508811b008406f830f1712026c8b6808d00a6464401680210452037c189869d239212c4187898105ea16d42de864d1e120b941cf8663226a108c8488b0b171a490459e411f9416020208ec4ad237503ce674855681bf12d4049916d02722e24010822b0d3a05c41fd8bf905ce13642b840218d3a0474079811f05ce048c0b081db01be004c010830704a228343b7817107f6136428641db8d3a047c14e834d1b3a023c5f883fd02e1037e047811d0d3a03cc091831502c21eec861811f02d6048c08e80f30d3a058418a81db0fe6047c0b893230f76430c97d816d002e037c539820990ba2b8a0edc69d0f76534c123834f1e120ff45f841618cbe19641db8297233208fc09e8f8e8247047407982e70d3a472418583090f3613645e541218962260208fc09b10c103ce08e869d09de0bd408f809b171246bc91a818906c6141c04780f30dbe076c6e78f08823f1a7427792f305ea45b40b881db024647242d48121023e179c211940b1589047e08f821b23ba05820edc3d107b60c2438f865f0cb211d43a4889f076d053634e84ee823f02640b0411d896a024a087c69d09de0a8a049c69d012616b40a687270bc60a742628469039a043c3f9884f049e158a087c69d012613148e485ad0e4e087c1148a17002602f4a7d80a6817b0a7406940b38c864814043869d05ea25546df8a172256070413a4093805a021c34e80b3012613bc1518b5f0639024e049869d1d32472405e90c308bd02f634e8e99239209b425887008167024c043869d01663a6417394d323920f743a582a28167024c34e82f50166178c14e8b5f280e0b9453483428167024c043869d054614a4059928f2392483408f811c81671a749698311129247243a48c4c8127021c34e8093239236fc38c86ad09620a8c05980bd0a522eb408e91af0382)) (q (ReplayFast.packedGroup 6 0xb1411c411982321934ab2840c8233105432690d71c4a0fd45e98e251c6638a428d8515086e38b410c801682070b1c6f240999616284c04c81a909fa424204ccdbf013104061ed8bba81cf03143f8809f0a26142c0fb40d5818a041a061cc7b01ce204203bc16b021e0f4417587f706ca1a7c36b86d90daa16b42a58dfb0e96080a038c44d0262043c3cb807101aa151400580a50202181c17184ab00ee08449ed8703278e11340af849b0b7e17a44a48385018501de06a80710016040417184ab0af21e5c38186d50c0e040c2268153014a04642a28131001a055c097835d086e01dc0db8fdf00b904be22681190206054c0a08b0c8203040c226807101aa054c34f800d0f2e002c44486fd0c16029408c810f073e147c3a386630fca487458681d117390356038844d0f2e053c0388103089a043c1cf811902a63504180860b01aa1d1c331921d14690356005851e80e301c40b080730f2e1c142d6869f004204bc3a78727089a04c40e0919111ce3f7c14a849b09ad01c60108797025e1d3c0b08101095615e438286d50db616b44758889002e13fc34f800d089a04c4010810f073e3e1403890ed0292285c2aa80d515ca0b1c3fc8a468207040c0cc8161889a04c43cb812f0e4e1ccc12680ea820701f42268131085a043c1cf8119014a040c1b494b92415053e34f8ed48207054c0528119029e01f4005810f073e147c2bc80c50205054e0528119143a2cf40ab8545168604c4016800b021e0e7c3cb930d0fca15e40628afb03561fb43f7887f0f9e0c0c9279275168e10a454982eb0ab10466098802d014a002c087839f0f2e298c52c81190a8a1f945378a7514960d741f8884110fe0c0c4448a7682330dac4f6807d06d20fc442087e1019a069a052c0a502620464523879715aa002c098930d0af2053457781950d3e0f3406280392a3612ac1088de8829b0f3456581418f2a08c208cc0a50262043c178811882430a5424c8758823f09bc3bd8f6321e6144c88540a5814a0bc408783cf02330fbc1738a47079a254c5778d89151102962a38541021e0e7c05289f5019a12f41268ae9140e2b2c8c291f5082102962a385410f2e0294074800b13ea04643a7871d09c62bbc5038acb1136210443f811d95c62acc576830315d104662bc858d110e2b8a087c79707c215f4580410da5de485c1608cd8821747448d3823d2541040611e8247049206fc2d791ae81f70bc412e40f99782085425f40e19d520d7a06fc3b303b1008e0d8802281a704c42a440c38d3a19ba052c00b09e1025634e918c8097014c0254001800239ba049c0650b09023e34e8696811b34442eb40879186080a034cbad0a7d016e971890280b3014c282404f889a19f414a402f8d421a3a00dc55f2a01002e00d802f00b2013c32f800b084a1a8c34e80411d3212b404384b10e5a008409080690dd2151402d825d019a381c08c87af0219002e00d802f00b2013c3cd800b00821a7424b81b90a55002e21f84cf001501a600d8059009e1e6c74c849d0082021c32c865f092a00bc010869d0aa6166448282710316239c3a28bad128a14d42678425185a242a027c4b5095a127400d8041010e016432c865f092a12c401780210d3a0f9c3ac867d271a094c29384970806139c02793c116161e1c721845512aa3a4475c404f8036016401783e7093a1d64010865f04a6196424a867d0806149c258869d095a01044ed8b8f06ea2d645c68f531679006e00d8058805316b42e285ab171d006e01784d90042152c25880690d3a00bc00d80f705ea26041278241010e00843a2865f0cb200a40dd8549277a13740ea87e525a606f200dc02f011a1a7433e84b105ea260474c8087004200a400d80110026079425684b5009d006e017808d0cf2006c22484b100d21a7433e82f51302081407a8087073e00a425684b5011e2d7c47881cf04c1023e25a849d005e023434e867d096201a417a8981040a03d432f86590052137414e84a9187e2194261401b8d3a00bc046867d09620bd44c0865f0efe00a400d8c95061e1404261408d810e008403487450e92197c34e86c9201214aa034c02f011a01a4010408d8372197c32c84b10d3a1374a2388f50bf61874295406980821522016c44b012500a6020802d053a034c258802d0bc61a74046827308624b1c5af808f0dfa1bfc488894f026219641cf829d0c16021c17383cb005201a42478d391b4e071c256854b04ba462c0b684ed012a029456082fd15ca271428a92e0814b12d434e80a515de02f657280a0814b193434288b110fe02945468919154902963268685115a45f445c84b5014a4b2c1bd40a5854e028204ac69d0c9a2d9c3428b03116221fc48c8a99163a29846c4837c811f12c401685e30d3a0234139843116be13148e4843d219d023601685e3053a12c434e8b93011a05f430f84e508d210c4a2381cd0c824ac42b1408d8bc61a743df86610ac2034a016c02d0cb2197c26e8549004100b6258869d239200b431f8641219d00b634e94d3005a0b9c33082ef011a1524047402d805a1a7417a849d0b121a9c01740938b0e0ca202cc02d00831364017402d8d3a00843168087054612c4256869d005a0084316802f29a602341a0922d008213bc47782d5265203dc01085450082340434e91c9096a12742b7809300b6285c417805910ce) (q (ReplayFast.packedGroup 6 0x42af40e1800219c206ac0010a510316000850c816f000427740ab8002096a04ec00109a9025600084c6811f00046df40778002242a035c00114290166000947c8087000417a403d80020a5201cc00115dd00ce0008ba2805f0fb41a9402d83e20d6a000c4e3007a1a7c34e80e3007204cc00081a9095e051a000c03909b6000416f930480030a9401c80e3005a02ac26d82eb0d2a1a84019869d0002071c11e8247050e059c472866b260a0a0c1339341005e041c3e487cb0f9e45f43f58843059a249451e8aa9077624ec0fd402fa68202fc06282c3147a29ac229809c80030a9401c80e3007a02ac01684db05d60bc4019869f0d3a01dc017800100d64ee425591ef0d3a1a7c01982eb09b602ac01680770002023c9a080430e863b5c5d340438d3a1a7c01982eb09b602ac016803d01c600e400082f1054a01ac9dc84ab2682010c03e84530302016408d83da811f02ac01684db05d64d04021802f0072038c178869d00e21b5c36d9305030204bc3b981dd010201f423183db04f2281a035d34104ce041c4ef8cd90f921d7c3c7917d05a207f40388aa8808702fc0ca829f13be4a7466c40018d3a1a7c01982eb00ee00bc000808f03323502000c4db0d420bac34e869f006602ac01680e3007201dc0179305008608fc13382f108a601ac161934102121f248be80950d3a0a9400086f103f901ae0718033089e114c2f88039260a00f401680ab09b60bac34f869d0d0202fc257806b1bfa03f43d7934106565374089408f80724c1415284db01c600f401680ab05d600cc34f869d0d02023c05f8195095e12cc3e1806b1ab237f40aa862f03360b1426680b7153e058c55440b788aa4282047c4db0d420bac34e869f006600b401e80e3007201dc0179305008608fc178808f012a02dc1ed940f0956428a05bc3630aa5025603886db07b60d8c126408f89b61a84175802f00724c14021823f0c0a038c01e80ab00661a7c34e92ff095605bc04a808f0daa1b6c0ee874b0731023e04786f107a9023e51b836314fe120483e407791323e1c86c839107aa06043788d0124c10166514809d13ed00f601e84db09c6188c982403d88ca00e2016c4db07560bac1d7869f05e202ac02c802d1a120a0c271803c805b0dac1dd802d22fa20f469f83f707e20c8c3c983930b5a02942bb807680b302ac26d82eb00b2023c1e283ab075e0e8ca72948508fe205c9bb883305f5016607082e9016e035441e917d05d601641d740e189b60eaa06ac32301561e3c7e283f3082e15dc1e640b781560ef419140ab85e20d7c08c84e30072038c17582f10d3e1a7406e8a9301c2066405b813f015600b43e480d481c312f40708aff0f9245f4436928324aa0a94214932d095e23da09fd17d10da4a0c92a82a5085204ce555932c82370d8c38481748233136c1788b368157287405b8a58813b19b492a94cd05a1016668482832609010e16f8a3306a248a2000cdf5058e000201ec039260900ce0198119007a1a7c34e804309b6138c0c882eb03064402021c0ab00b2010c34f803d0d3a0bac01984e30d2a12ac0789101013a1b0a055c04305d612ac05590d9281d02ae38f940e80b3010c34f803d0d3a0bac255910702de1712021c2eb260a00cc34e869f007a41a402184db09c63652019c2f1006601640ca83da80b31a7c02882f1006606541df40338d3e1a7401e906905d2032c068930505d639ac02c803300a20c9415d8fe71922075c0b0820d08de3d9a019c69f007a1a741748e6b0066046c1758141260a034406581e720d2087410b82070426441c7b38a3302c20cac0cf802b1fce0494055916302b2168c3ea914b10ea12245d884c121ee04fc0e9403d8d3e176c1628051029e0afc01e813303ce0ba406580d1042e081c109930505d628cc015812502c2054c7da416181a2032c44985bb1a3a136c29c41539c323c0c0cf916282671a7c162805102a600f6340811b0c621a7c1628051058e176c75982f1026639fc5c58805114e195439683db0bb61a7c08d82c71d6604cc73f8b8b10121f6c01e814f02320b1402882eb1f0e11fc0f382e927c237c40cf89470f5a3b7c9bf8ea082671a0408d8631029e1a7c34e82c500a204641638eb305e2055c0b282eb1f0e176c23f81610e5a0c1432a83d1114a22a41bb8821101604cc5de8edf08123b2a0b0c3db04364f842bd8eea82af4f3c1c2830507a5054e0ca8e26829f1a7c0a7832d06320cac1628051058e0afc7f48ef32aca063478a414f858a01441638eb3057e3ed40c695651e49046e34f811b00a20b1434f814e82371a7c08d814f8d3a053c873411b8236053e984849f0231046e2ed869f209a0b1c15f8ed91fae0bc417581951922559471787c306ee0e147a585bb236240345c5880110420bfc19c833b1f1a046c1098772828318bc31c939682331a7c34e8e8c813b05747c38e8c80871a54350869f0d3a42ec3e386eb00a20c641958e8d055a3e1c80e8139005e0d34612403b8c4650cc172401f802a0a840814015803e040c01d8c8b20723b4497c82c50086027405882e1204612cc21b81e705d2084c0f69035002a00ac16b85ef17f240c47f7831f22e900de19b8436803f040c01b801f002d040e0818e25023212b4718412f8206389425790d68233040c71282c7095e3792081c103001638c2081c1030232) (ReplayFast.packedGroup 6 0xe7c1fb88450fe200945798005009e281c0058a4701ae05346828e0b0af201cc11a81f50292070405293a1016e053a013c02515e60014006804f140e010c005810f2742170492f4025800a00340278a07079a2b2c13380390f2a1cb466683bd0ca23f14a5a85c9107e1d942bc88ab0e761bc45788a2f0402111a006c163004a00345798039079a19a406d88d707624afc4568ac1148e45f45e481d7234e1db495040258072003457986510f1a0f340128ac10792291c06b825f24f2058a012c039001a0594579400d82c60f3474c8a4704be035c1f7803924ea49743e48ac112a6001e8be871f0215001601c83cd000e2a2433480db000a2b2c3ca826702190016002800d0072002c57180eb1d322bcc9f29272801b001c5448017007202943cf8af301d62f241e483b11581001601c8007151219a41f2805d000a005c0058b8123ca4db41388b05004a31c4052807f073e2bcc0068e070f1a194408e80cd0aca3552012c05d0206001413881bb02e6001c01c8a890cd20f349b68ab3170247945828ae90da60d2402b819901b610dc0188af1004a020c3de80710fb21eb40ac8347025a049c41480ff013d00969188960800f0b9c1e680391596245442287d1108221fc02e8005002e10dc081804f140e001c5788f5315aa150c5748ae30d9a233428980e70a4614840bf8140800f013c5038acb002e00e400580a515e628bc32883bd205500160138a07009e0b9c1e68027140e098c0028149004a2b2c003843b15d201d440c87e1230901d61e68a8901b6009c50382630072052400280251596001c21d8ae902f601ec08380bf00e901ee13181a4800f0f3454480db00ba009c503826300722bc43c8800705a6041a03ad1a7054a0282003c03915e21e441e68a8901b619a41f28027140e098c0a4807b050601d48af80d915d222c445688b925e6209c8be8ab3234e1b3c9d28597054a001c2c082f7038e02a4560407b80722bc43c8802515960f3454480db0d0e00e406b86511d322bca03ac60b00ba4eb2012c3cd1512036c01c866900ba040c0138a0700f6098c0a489370f2a245497782a919b220f4051917d118e00940bc80c2804f009c0298a4700e30b9c01c83cd151219a406d8d89257e2b044978af2800b0f3402e810315aa01f4503800515e2009c00b81af04e200e4308805305ce012c06b8eb301421efc1464027879a014c523825f029200e45658795122a21143f8802701ae484c70540058112001202ecae300ba01d400b405d802e02940388af300ba2ba203ac073003e07fc56a803915e225b430881b7086e145c28d86f71196232441d88b308ae53a42148a890542038c831407183fe002c36c8545140e4d3c07581051d9a1e7c488855121890176039801f03fe14741168549036e10dc28b851b0a22017448c84f91565017601c83cd10fa220c4558847122a2b2c638839f1b650016002805300720f3456a807515962454038884110fe16b42a2815f11ce01740bb842914ad01d60298017148e00e41e680a515e60b9c9298a8880e30f3401c860b15aa0fbc0388ccd15e5001631581ff0a8e46bc03a91b902662b2c3cf835704e21b1400291ba80eb07fc01c83cd122a211443880750a8e04cc2148bd102a901d61f78a07009f0f3401c8acb033203741268915107e22ac42088270f2a013c559817900860b2c082816100ea01ec131893703e6005c0848af1014a2bcc0068651077a172428c919e82134c749d28b950be621ba06ec105079a03741e6826315960f7c01c8109122a2114021938d15d205ec11d8795009e02dc19c82cb020a058403a807b033224dc00581f3002e04a43d4880f01da0a2405292671ef504260828acb00721e541e681990212382c52380e915e619441de890f02a904261e680dd81ba0552082cacb00721e541e6826303322b5477b807d15e201c45798d050ca20ef47e28043148e172442088450af21f843e88109020a08dc05f824b034609340a486db193e49da0b0cacb00720f34131819901be4c040b087cf108648841cf810f124a2bca0b0c3cd04c62adc0aac4d915b9037e0ff8102819b0584523816915821c4c06f8af10f1a2acc1f180cd106e160c4dd86d3067e2ba41ab80ea819b0f340b08a4702d22b042bc80df15e2097c3f888811fa20554066835715d105a652383cd0d1615e45ed80d722a622da06fc65102c22acc3678a470f1a05a4560859511a6037c5714169948e0f34345857915c61ae406b88da82c305842c5868b158205961d8816385ce2a220b0c72d079a021456581610ca253b20b0c39f2aa20e9a0aacab312321b4c276925115821e342ca88ad17b504765748ab30da62bb408e87110ecd054e62b8e4b18323a341b98990829f47bc91a404183fe11ec226804108e221740a786f10dd642d20a7c85d02a501060ff885d08f601042268471029e054e88187fb2161053ea2a885d134e51dc52f85a70536201c77c8e031f2d051e1018463253d01660898dad00b10506018815903d64e1a01ac405023600d43279188827f09ac5b540d788720f32060c9c506423fc2027c0c101ae3362000c001009d006e000801a8133000404c4133800215fa090c00102410226000808880ff000403f412f800206b2053c001014d046e0008b8c801b0004006411980020812089c001096d03f6000836081c7)))) (q (q (ReplayFast.packedGroup 6 0x14098813f001e1e7c3ef80370436085c173826d25a604e413288e90ae6031419c92f30db632541bc8c1b0982082a033c0050016014c01b404980920a845b4800b1a024f1c2d68067008602043cb851f026e038a033c04916d20a842d6803100ce0206005813f000a057c01b40678f3e0b9c4b185ad278e002c08780a5191202244a4808480932da4005804900de182c03382e70f3e05f4040813f19120014044808700f6124c101830f0fca116a044c11901ea00f2043c0050016431419681108103002c0408c89000a00dc03d921518c21f9415892d3010b2b948624081873e15e41308b6b15361e343348683115e22ac6d980050d7e03ea033c06f16d218940058067021e009c09f852f2a9640ac84b9077065a1baa033c0430092003c0028081010a019c1014085800a0214163834509263292042c043001e019a040c00b000a00dc040906d15ca4f3c09c870b03950206002800b065a0c847fc93cf02721c2c862403790ba00dc836406f801e0a8a033d3cf00af4a3401e404996d2003c151800b0c16147c09f804902fa14bc117908e809304fc130839f07b60b9c54d8669009205bc117800b001e399c7cc9065221601bc02b85df00f6371432b404996d604fc13087e906362d8a015c0490009003e002800f010e002c0158049a18a20d419781ca801f021c005802b247a012404083fb07fa021c015809f001e019c042828b0942480429e408580ce012404083fb001600ac04f800f000a021c022804d218a12fc90a85470a8a1f94916853d0c3e026a033c04901020fec005802b013e003c0028087010a019c022804d218a022414e809b08c2326a033c00b0516216c8c180cf0dbe15242d98421078e17a2007c00f00ce24a2042c04901020fec04680850a7a003c494408d8102021c0058601011102060028049010e002c015809f0086027405b829d05360b6c14990c5011a0204494804d097e504c04d9215109211842a28a12811b0a742d68087001600ac862829b016e0274024809f141648ec0598c7304522c2c026827e80930124043c02b0016021c8668005065a0f52043c2d50536010c7c3816702320ff419884f30ee60f241c29183010e02340b5886116f60b7c26c8548811b1f940b5408785aa010c198804f870a028a024c00b0056332201ac917000900ae0158082804300847de402b85360a74027809d015600d410b8bc1014604f406880cb005500d601a804908ba013c02182d50516249a01ac04f00860b5414980b701aa0a6c14e809f095e002c1e885e916ee028c1c4864b010e4fec35186ad000a0f6c1fa84dd0e8e261408d8b0b171e0dfc97c808d0c22183401a40878c9617a41db404f85ce02a429c84d300f6028c17383fd015202bc1a6829d00ce3e7c14d8b8100521aa405f8087028a00fc447804f01d902fe03d80a307fa124c31d40af80524dea054c07b01460fec1fe802905ce02a412b834b1286309a054c4b3040e01ec05183fb17f200a405781e5053a0ff4274809f01521de4474856e815301ec0518029184e0a5c1a68259086212d42f440a38406001204fc29b000a127451f849f053a431424c809b099207a491e409b93223a3447b843310aa1f0462b8c1902a60db45e2408980f633241fe90c5000a022409c8ae48113431466480050c762b92043c3fd000a18ec101408580ce0e9201fc00500f6217404183fd0106032c068802904da3a64002807b0406087425788e9130a10dc04283ed178203ec01f82db069a14e414d83830b32515c076403f800a01ec10180291d32020c10e84af11d2261421b808501a2032c1f68bc111c20c5409282cf007e03ec0f392f3010e173420f88550fba056c0cc80ec810f032c0688a0d0efe1ddc1368029000a01ec10185a511c20c5424182e70ae21244005864a810b00141888edd02460cdc1934083804e01ee002813b00ef0cf403b81391fd901de09d8812807319f407b8244806311ec08b402980620f241e58493000a00a43cf8039280201c41868077010e0e744278bbe80ef01dc002407180620f242498039280200140388077870e080a038c03100720f241e580050052124ca00808700e218ac14e903f00620f242498029000a00e4a008203095e08a403ac0c701f501c63cf89631a024f1c612839c807300a43cf8031000a0f2c1e483570fca09c403f80390a8e20b408b80fb0286021c2498071239e12cc4c24071800a3f4c35980c6807315d418683f911fe333c31a4029806200a41e484930e1500a601c802903822e04138803107924db4002848500e2080c89582e7053a37ec03b4071807200a49b6803107921214002820305460e2417383fd245100a601c8031000a0f2424284930796026c220811704060a8456b8085096612bc176802880830a840204039806200141e48485007201741018389070e13646fd82e707f60ff4914834b0889017600b804f90ba001201cc00510ba25b2018c03103ae1f7c3b6839b0ede0bcc01c80b1192a0c1c002812b1cd2051a01cc03103ae1f7c3b6839b05ce1f0c2e182f3142e009a018c0272ac21864057839b0eda10041388134804f338c0024025844612cc4ad400d806228ba002c005001a013c503802515e6009c1828003274200c66728130800709a41428043271a5384001809b01a5009e0068acb079a099c01c8795004e) (q (ReplayFast.packedGroup 6 0x2ec01283d70146086c528402b805600bc0518019002a001c9e98131279d00be00c80388057005400780630545007e0078073054600640218015000e003c00f813107a205ac017401f800a00640218015000e0f4c270802b05b24f4c00f402b803203cc01e40258afa191c218872a803f001c48d88508033007c03d800b005648f401d802b004a007c03d801507f6001c3cf801900161bf41508e4b11da00f42648625099e134425f80690d9220bc2b582568077006400f807b004a00ac0058991000e1e7c38194131d1a553c570402b804a007c03d80070f3e002c01587030b5a17a436a86d723d212fc04b806f0057009400f807b002a001c3cf800b00561bf448881df017202ec5b890d5097d00ae00f8007109e1e7c38286d5142e00a64288004804b007c00a83fb000e1e7c03f86cb0e79007e00a83fb000e1e7c00f82650145007e00f84af001600aa00fc015000e003c0028203003e091c3f99434803f001c00a83fb0f3e00141018265001e00f4946801f0d6601d200fc01507f6001c3cf801f000a080c13280190016003c150861f004a44ac6058257109e00a49948e4a804b110c12787f304520c4c18880a70ae219d42b6401f802a0fec003879f00164f1c68085e9014611cc01e849104ca192a00ac015004e011400a800b003e33240128049001e001c01d804704a201440af803480a3002c66492690542003c34880270bd206dc04980970272107430484bf04ea1e7c2ce4049816a13aa023c015003e101c03c806500c2001c007800b003e332400a80251d9a010c16c82a10c120b5c203803b004e17a40288097097e07149fd8dae8077011c013828b00a100960058be5003f00cc00ac0830016001c00a8cc900de05f437f804300a20b643548536802b002c5f28015000e007c164805111a2009a00fc10f000a29741e183a9078200a45294015801601240038019001e51345dd817d0bf61c9c013804315160024946803a80130b5c00a8618800f002c00780070086009400f8009005a0b5c2e08051004e48d4348855d16e2019a004c0070086003c02b800700120094035806d001e028c151808f0f7e010c16c8081870a1e0415b406d8086003c15187bf005a0b5c4fc8b7080d7001c021800f00ae002401281c123221574033c00f000e0024151808f004a0704021801f00da46bc005803d1a722e3c8ef827e803f00240078081003e02241519157004d007e040806b00ce00940038043003e1efc1ed800b004e20b40da8cc905ae25bc12b82b703c65324028cfed0009007e00f8009000e010c16580190016003c0448239218e014422a85cf1efa17cc6859133113a184c3288ba68113001c03383da8103001c0218009003201b4033801f0202001c0218009004a070403681a12322002c007803d099219f4946855d097e159c13f8b8e80db003c1518243024101ae0128009000e0064035806d0382062c0c381891b260204043c0991c350206007893280db0094004806b0316061c0c28189000e00646c984ab0016386c0d48b0b011e12cc0cb406b804a06bc004948a80cf0094004814a803f00940048007003e052c5a8401f804a00240338007003d019e16483630316034a024c4af17c900964b680072601007e0128004802b08344c9806d0c29002600380490012005400f827507a24d3c9d4838b070a10740514049800e00e6021802d801e015a00ac01f000e010c00c800f012200540008568802b001c021800f00ae001c045804305ae00540db8226802b00540048007001e028c1c2803d012a55a44cc827b1f0a2e3a00ac2a1000e01cc021800f082a00540909569095604bc00580a30452047c585401f800e010c00f808b005a00e4078803d01c6163c07b858b034211b460d40398122010c01e867d01ee09143848cd4805b002400f800700a6010c01c803c803f00240038043001e007c0228047005a00be017803c8073003c017c04f251900b62a8934f0086002c016802f218a0b5c15b91c3002e16ec99480f8805f03a41e9402d801e00e200fc0090aa24d3c150800700e60064007807900ca3214016802f00160014505801f0366103a016c07900121544003800b009200b41c28a0b218900b603280090aa24d3c9d4839f000e00640078317012a4d2c2e186ad1cda0adc01680a100d610ac40a83ea809301e40308009000e010c9d480ef00ca003c1ac877f05ca0e1401cc095007900ce08a802680130024005803303860b840188fbc8067001c02180090c2e019401c803c801300140058007219a00242038a0f17ca003c6b24009800e010c0058cc905ae00245f2815f00662ab459f403380163324866815f006a2ab431e8b6f15e9002600380250012010c0058cc905ae43341508019001e067452d835d149a4bcc3398def196618f45b74025876a0f0452d400785ce0e4c0128033154e19a406d8531004a2a9c019848b14f6097c6c4927516561f241e58006804b00cc74c804900663a640298025154e2e9c1d88b2a80932a9c00c8393146e01f413192d7174d00665b48049026204fc0058019006e001200cc13100322dac09f800b000a536403380810b260cb484b4081800a002c10b93d3218a0cb40e5406795ca078200cc79f0fbe001476682e704da04c409f800b00ce00dc10b8081010a508486c82b100322392040cecd0016) (ReplayFast.packedGroup 5 0x6d4002800d00160004003801700de1ba43df808f056a3e3c4be81ca801b06dc000800700de1ba40a8800c8037000c00d80150006003c02981b50e0e0a2c02581b7000a0a8c3df920501790056001801480371ba4003401988f2005e0008042801b002c051807b0109002600180070dd20064002800d007e09b4004800b19920cd4370805300be0f54161897d146201f4213400d879200341fe826d0b4a001417382b10406014c4ca400d85ce00141e483fd007e09b4005800f218a0de404281cb018a0cbc260883500a6268c969845f067216d4006844d08f60394151846718310036007800700c61ba434982a28013000c00c813101c2154a001c00f1bf50006004801905ce001c374800d0016003c000801b247a3b943088017000601646f780fc8007055c08980fd27a6000c9e7401b80020064005923d0012001c374808f0f7e007c00c80288003002400386e900021efc00d9565009e2f3200dc0010036008c19e800880370b9c15080090032002c00781c123220b943b8877909661d3c31b400180120064006800f00de09f400084f48013002400c8033151500260048019001a006ca26800b058a3c7a00dc0190391002600c800b17ca001c006801905ce0a8401082d7004e1ba4058812b001210bc2818193003a12bc04340198032001400d8023009601da011c0070dd21efc04780a3004e007c674803c803700b40028019000e1ba43df808f05ce002c00782d7003627e400f8203068a2dc490a802323de0d5450782c724f9008e1738019000a001c374808f0f7e0b5c00d801f13f2080c5b89157242a008c0d08d410191008e0058ab4803f0b64007808080370014374800b219a2c1c7f6802707aa0e3c35e8b7106dd0036173800d000e1ba49e08016801b00f400386e9278200343058b31000e098437c891507190036007800c8033003c01e800da51a01bc0068019022a06dc17380070dd2002c866815d206e1844089401985ae00640068035071e2dbc00a4019801a012416b80070dd2003c8e182b70b66170c00d803500322dbc9d48d65062d006e00581152a96017c25f4019847a003416b80070dd2003c01a869117f24bcc011854e801b0b5c00682b3002b4d6c003400d85ce00149e7815f0405001e00c8043002a001c007801f145e00341e8801b0c3e189401e928d0cfa0abc235401b803e001c0058019002a28bc2be8797072e010c00782a30826006a012c00b202e0b1c74f401f8032010c00a8007003e00ac1508025005e0fd4002402f801e558c1d0872709e9009600c802b0542007c00386250c3e010c00a800b0f0623dc37f86fd05b21b2448880690192))) (q (ReplayFast.packedGroup 3 0x2b4002801500e6037c18c847b004a011414540178082005600a811500ba0054018803f002d00560058013808a000414580288017002c002885d006e10dc19b83b8801f002c91e400d800a0ccc0138001801e003400a805311ce3184001804b036e00140058001000e01bc3748d9325e61efc04782b5142e0212006c00f0036013400a81b7000a0034009805b0d4a114457280c0802700540b6800d000606dc00982a3011e462c50b4013803601340098003002a012c0db81b5035e014c002800b0fca0c4c96993db0d621ab437f891b007a156c26580f3097e49444978590801b006c009801500a63184001804b036e) (q (ReplayFast.packedGroup 1 0xe1434682b6800f000c02a8001001d000e02e800b002600640388003000e00243748493011e0c52009c06f000a005403980df002e004c7344017802e) (ReplayFast.packedGroup 0 0x280030002001a001c0030405001e4288003801a000c1458011000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35300 : (runProg 6 (evenMask 217) (s35300,get4 s35300 0) p35300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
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
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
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
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [40, 43] [30] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [30] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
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
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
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
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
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
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h44 h48 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112 h122
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3488,Z7585,(R u1 Z3 1)⟩,⟨Z702,(R Z4969 u90 90),Z702,Z702⟩,⟨(R Z1655 u92 92),Z6042,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2633 113),Z6742,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R Z164 u20 20),Z3722,Z7719,(R Z164 u20 20)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5418 u90 90),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z1885,Z6163,Z1885,Z1885⟩,⟨Z2859,Z6899,Z2859,Z2859⟩⟩,⟨⟨(R Z374 u24 24),Z4046,(R Z7846 u44 44),(R Z374 u24 24)⟩,⟨(R Z1257 u17 17),(R Z5610 u106 106),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R Z2131 u106 106),(R Z6464 u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3118 u122 122),Z7078,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4672 u106 106),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1470,(R (R Z5834 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2367,Z6608,Z2367,Z2367⟩,⟨(R u127 Z3258 127),Z7349,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,(R Z7632 u122 122),(R u65 Z28 65)⟩,⟨Z719,Z5010,Z719,Z719⟩,⟨(R u102 Z1750 102),Z6070,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u84 Z2683 84),(R Z6817 u122 122),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u1 Z199 1),Z3799,(R Z7740 u122 122),(R u1 Z199 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R u102 Z1955 102),(R Z6274 u44 44),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6968,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R (R Z4354 u48 48) u112 112),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R u18 Z1297 18),Z5671,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2210 u44 44),Z6496,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3162 127),(R (R Z7113 u44 44) u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z586,Z4732,Z586,Z586⟩,⟨Z1501,(R (R Z5865 u48 48) u112 112),Z1501,Z1501⟩,⟨(R u49 Z2509 49),Z6666,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),Z7414,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3616,(R Z7656 u92 92),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z744 79),(R Z5104 u90 90),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,Z6095,Z1809,Z1809⟩,⟨(R u113 Z2732 113),(R Z6838 u122 122),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u22 Z250 22),Z3854,(R Z7771 u44 44),(R u22 Z250 22)⟩,⟨(R u22 Z1086 22),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z1977,Z6314,Z1977,Z1977⟩,⟨Z2986,Z6990,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z449 65),Z4424,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1355,(R Z5737 u106 106),Z1355,Z1355⟩,⟨Z2276,Z6546,Z2276,Z2276⟩,⟨Z3202,Z7134,Z3202,Z3202⟩⟩,⟨⟨(R Z615 u92 92),Z4827,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u22 Z1517 22),Z5966,(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2533 113),(R (R Z6687 u44 44) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3359,Z7441,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3661,(R (R (R Z7681 u44 44) u92 92) u122 122),(R u65 Z116 65)⟩,⟨(R u15 Z761 15),Z5151,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u104 Z1849 104),Z6132,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R Z2801 u86 86),(R Z6876 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z315 15),Z3881,(R Z7807 u122 122),(R u15 Z315 15)⟩,⟨Z1168,(R (R Z5567 u90 90) u106 106),Z1168,Z1168⟩,⟨(R u104 Z2063 104),Z6420,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R u127 Z3061 127),(R Z7026 u122 122),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z485,(R (R Z4540 u48 48) u112 112),Z485,Z485⟩,⟨Z1398,(R (R Z5775 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2318,Z6571,Z2318,Z2318⟩,⟨(R u63 Z3235 63),Z7167,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4890 u48 48) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6008,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6713,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3434,(R (R Z7482 u44 44) u122 122),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3495,(R Z7600 u44 44),(R u1 Z9 1)⟩,⟨Z706,(R Z4976 u90 90),Z706,Z706⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6051,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2645,(R Z6747 u122 122),Z2645,Z2645⟩⟩,⟨⟨Z172,Z3739,(R Z7725 u44 44),Z172⟩,⟨(R (R Z938 u17 17) u20 20),(R (R (R Z5427 u48 48) u90 90) u112 112),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R Z1894 u38 38),Z6242,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6934 u92 92),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R Z4108 u48 48) u112 112),(R Z7850 u122 122),(R (R Z378 u24 24) u40 40)⟩,⟨Z1274,(R (R (R Z5634 u48 48) u106 106) u112 112),Z1274,Z1274⟩,⟨Z2141,(R (R Z6476 u44 44) u92 92),Z2141,Z2141⟩,⟨(R Z3122 u92 92),(R Z7095 u92 92),(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u79 Z544 79),Z4684,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1480,(R Z5845 u106 106),Z1480,Z1480⟩,⟨(R u102 Z2382 102),Z6616,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3263 127),(R Z7361 u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R Z7640 u92 92),(R u65 Z32 65)⟩,⟨Z723,(R (R Z5032 u48 48) u112 112),Z723,Z723⟩,⟨Z1765,Z6079,Z1765,Z1765⟩,⟨(R u84 Z2691 84),(R Z6823 u92 92),(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨(R u1 Z212 1),Z3817,Z7755,(R u1 Z212 1)⟩,⟨Z1037,(R (R Z5505 u48 48) u112 112),Z1037,Z1037⟩,⟨(R u102 Z1960 102),Z6282,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2932 49),(R Z6973 u92 92),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4376 u90 90),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1301,(R (R Z5698 u48 48) u112 112),Z1301,Z1301⟩,⟨Z2218,(R Z6514 u44 44),Z2218,Z2218⟩,⟨(R u127 Z3166 127),(R (R Z7117 u92 92) u122 122),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4747 u48 48) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u22 Z1505 22),Z5882,(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨(R u49 Z2516 49),(R Z6671 u122 122),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3319,(R Z7424 u92 92),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R (R Z7662 u44 44) u92 92),(R u65 Z66 65)⟩,⟨(R u79 Z748 79),(R Z5112 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1815,(R Z6100 u122 122),Z1815,Z1815⟩,⟨(R u113 Z2745 113),Z6846,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u102 Z277 102),Z3862,Z7785,(R u102 Z277 102)⟩,⟨(R u22 Z1096 22),(R Z5536 u90 90),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 Z2004 104),Z6336,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2990,(R Z6996 u44 44),Z2990,Z2990⟩⟩,⟨⟨Z459,(R (R Z4454 u48 48) u112 112),Z459,Z459⟩,⟨Z1366,(R (R Z5747 u48 48) u112 112),Z1366,Z1366⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6552 u44 44),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3218,(R Z7144 u122 122),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z621 15),Z4849,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,Z5980,Z1529,Z1529⟩,⟨(R u113 Z2538 113),Z6696,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R Z7448 u44 44),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3668,(R Z7685 u92 92),(R u65 Z127 65)⟩,⟨(R u79 Z785 79),(R Z5165 u106 106),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1853,Z6139,Z1853,Z1853⟩,⟨(R u63 Z2815 63),(R Z6880 u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3886,(R Z7817 u122 122),(R u79 Z328 79)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R Z5573 u48 48) u90 90) u112 112),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u104 Z2075 104),Z6436,(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z3071,(R (R Z7030 u44 44) u122 122),Z3071,Z3071⟩⟩,⟨⟨(R Z507 u106 106),Z4578,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1406,(R (R Z5784 u48 48) u112 112),Z1406,Z1406⟩,⟨Z2328,(R Z6584 u44 44),Z2328,Z2328⟩,⟨(R u63 Z3244 63),(R Z7171 u122 122),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z680,(R Z4907 u90 90),Z680,Z680⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6015,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2593 u82 82) u122 122),Z6721,(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,⟨Z3451,(R Z7487 u122 122),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,(R Z7618 u44 44),(R u65 Z20 65)⟩,⟨Z710,Z4983,Z710,Z710⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6058,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2664,(R Z6781 u92 92),Z2664,Z2664⟩⟩,⟨⟨(R u84 Z181 84),Z3746,(R Z7729 u122 122),(R u84 Z181 84)⟩,⟨(R u84 Z949 84),Z5454,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u102 Z1900 102),Z6254,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u88 Z2889 88),Z6940,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u104 Z386 104),(R Z4164 u106 106),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R Z1283 u90 90),(R (R Z5649 u48 48) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2145,(R Z6484 u92 92),Z2145,Z2145⟩,⟨(R u63 Z3127 63),Z7101,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z555 79),Z4700,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R (R (R Z5849 u48 48) u106 106) u112 112),Z1491,Z1491⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6627 u122 122),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3269 63),(R Z7387 u122 122),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,(R Z7646 u92 92),(R u1 Z37 1)⟩,⟨(R u15 Z730 15),(R Z5041 u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1787,(R Z6084 u44 44),Z1787,Z1787⟩,⟨(R u49 Z2706 49),(R Z6827 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3828,(R Z7760 u44 44),(R u65 Z226 65)⟩,⟨(R Z1070 u86 86),(R (R Z5514 u90 90) u106 106),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z6291 u122 122),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u113 Z2956 113),(R Z6978 u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4400 u90 90),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u18 Z1305 18),(R (R Z5713 u48 48) u112 112),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2229,(R Z6530 u122 122),Z2229,Z2229⟩,⟨Z3194,Z7124,Z3194,Z3194⟩⟩,⟨⟨Z600,(R Z4761 u106 106),Z600,Z600⟩,⟨(R u22 Z1509 22),Z5922,(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2525 113),(R Z6675 u44 44),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3325,(R (R Z7429 u44 44) u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z88,Z3637,(R (R Z7673 u44 44) u92 92),Z88⟩,⟨(R u79 Z752 79),(R (R Z5134 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1822,Z6112,Z1822,Z1822⟩,⟨(R u22 Z2768 22),Z6854,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u102 Z291 102),Z3868,(R Z7789 u44 44),(R u102 Z291 102)⟩,⟨(R Z1153 u24 24),(R Z5541 u90 90),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u104 Z2010 104),(R Z6346 u122 122),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u63 Z3035 63),(R Z7004 u44 44),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z472,Z4470,Z472,Z472⟩,⟨Z1387,Z5752,Z1387,Z1387⟩,⟨(R Z2293 u112 112),Z6559,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3225 u122 122),Z7159,(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨Z643,(R Z4861 u106 106),Z643,Z643⟩,⟨(R (R Z1547 u86 86) u90 90),Z5988,(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2543 49),Z6702,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R Z7456 u44 44),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z139,Z3686,(R Z7692 u44 44),Z139⟩,⟨(R u79 Z790 79),(R Z5175 u106 106),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R u104 Z1857 104),(R Z6150 u44 44),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2837 127),Z6886,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4000,Z7837,(R u79 Z341 79)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2095,(R Z6446 u122 122),Z2095,Z2095⟩,⟨Z3086,Z7034,Z3086,Z3086⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R (R Z4636 u48 48) u112 112),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨(R Z1415 u20 20),(R Z5817 u106 106),(R Z1415 u20 20),(R Z1415 u20 20)⟩,⟨Z2343,Z6590,Z2343,Z2343⟩,⟨(R u127 Z3250 127),(R Z7302 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,Z4920,Z690,Z690⟩,⟨(R Z1627 u24 24),Z6022,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2597 49),Z6728,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3456,(R Z7569 u92 92),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3539,(R (R Z7626 u44 44) u122 122),(R u65 Z24 65)⟩,⟨Z715,(R (R Z4998 u48 48) u112 112),Z715,Z715⟩,⟨(R Z1734 u38 38),Z6064,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2673 u20 20),Z6790,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u84 Z186 84),Z3773,(R Z7736 u44 44),(R u84 Z186 84)⟩,⟨Z969,Z5467,Z969,Z969⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6260,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u88 Z2898 88),Z6944,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 Z392 104),(R Z4316 u90 90),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u18 Z1290 18),(R (R Z5659 u48 48) u112 112),(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z2155,(R (R Z6490 u92 92) u122 122),Z2155,Z2155⟩,⟨(R u127 Z3151 127),(R Z7106 u122 122),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z565,(R (R Z4714 u48 48) u112 112),Z565,Z565⟩,⟨Z1496,(R (R Z5853 u48 48) u112 112),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6656 u44 44),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),Z7393,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3596,(R Z7650 u92 92),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z739 15),(R (R Z5053 u48 48) u112 112),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1796,Z6090,Z1796,Z1796⟩,⟨(R u49 Z2719 49),(R Z6834 u44 44),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3832,(R Z7765 u122 122),(R u65 Z237 65)⟩,⟨Z1075,(R Z5520 u90 90),Z1075,Z1075⟩,⟨(R u102 Z1968 102),(R Z6304 u92 92),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2977,Z6982,Z2977,Z2977⟩⟩,⟨⟨(R u65 Z440 65),(R (R (R Z4408 u48 48) u90 90) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1341,Z5730,Z1341,Z1341⟩,⟨Z2237,Z6536,Z2237,Z2237⟩,⟨Z3198,Z7128,Z3198,Z3198⟩⟩,⟨⟨Z609,(R Z4816 u90 90),Z609,Z609⟩,⟨Z1513,Z5955,Z1513,Z1513⟩,⟨(R u113 Z2529 113),(R Z6682 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3352,(R (R Z7433 u92 92) u122 122),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3644,(R (R Z7677 u92 92) u122 122),(R u1 Z92 1)⟩,⟨(R u79 Z757 79),(R (R Z5144 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 Z1845 104),(R Z6124 u92 92),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u102 Z2787 102),Z6870,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨(R u15 Z305 15),Z3876,Z7794,(R u15 Z305 15)⟩,⟨(R u88 Z1159 88),(R Z5550 u90 90),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6406,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R u127 Z3050 127),Z7013,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z480,Z4522,Z480,Z480⟩,⟨(R Z1392 u92 92),(R (R (R Z5770 u48 48) u106 106) u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2302,Z6564,Z2302,Z2302⟩,⟨(R Z3229 u122 122),(R Z7163 u44 44),(R Z3229 u122 122),(R Z3229 u122 122)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4879 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1551 u86 86) u90 90),Z5994,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),(R Z6708 u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3417,(R Z7467 u122 122),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z150,Z3703,(R Z7696 u122 122),Z150⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z5187 u48 48) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1861 104),Z6156,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z2849 127),Z6895,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z4030,(R Z7841 u122 122),Z349⟩,⟨Z1236,(R Z5601 u106 106),Z1236,Z1236⟩,⟨Z2108,(R Z6454 u92 92),Z2108,Z2108⟩,⟨(R Z3096 u44 44),Z7062,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4660 u48 48) u106 106) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1452,(R (R Z5824 u48 48) u112 112),Z1452,Z1452⟩,⟨Z2348,Z6596,Z2348,Z2348⟩,⟨(R u127 Z3254 127),(R (R Z7338 u44 44) u92 92),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z694,Z4964,Z694,Z694⟩,⟨(R Z1631 u24 24),Z6030,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2622 113),(R Z6736 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3463,(R Z7576 u92 92),Z3463,Z3463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3489,(R Z7587 u122 122),(R u1 Z4 1)⟩,⟨Z703,(R (R Z4972 u90 90) u106 106),Z703,Z703⟩,⟨Z1659,Z6043,Z1659,Z1659⟩,⟨(R u113 Z2634 113),(R Z6743 u44 44),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z165 u20 20),Z3724,(R Z7722 u122 122),(R Z165 u20 20)⟩,⟨Z917,(R Z5420 u90 90),Z917,Z917⟩,⟨Z1886,Z6164,Z1886,Z1886⟩,⟨(R Z2881 u24 24),(R Z6900 u122 122),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z375 u40 40),Z4048,(R (R Z7847 u44 44) u122 122),(R Z375 u40 40)⟩,⟨(R Z1259 u17 17),(R (R Z5613 u48 48) u112 112),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z2133 u106 106),(R Z6472 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R (R Z3119 u92 92) u122 122),Z7079,(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨(R u15 Z531 15),Z4676,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1471,(R (R (R Z5839 u48 48) u106 106) u112 112),Z1471,Z1471⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6611 u44 44),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R u127 Z3259 127),Z7350,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,(R Z7633 u92 92),(R u65 Z29 65)⟩,⟨Z720,Z5011,Z720,Z720⟩,⟨(R u102 Z1751 102),Z6071,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2684,(R Z6818 u92 92),Z2684,Z2684⟩⟩,⟨⟨(R u1 Z200 1),Z3808,(R Z7743 u44 44),(R u1 Z200 1)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R Z5492 u106 106),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨(R u102 Z1956 102),(R Z6276 u44 44),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2912,(R Z6970 u122 122),Z2912,Z2912⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R (R Z4356 u48 48) u112 112),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1298,(R (R Z5683 u48 48) u112 112),Z1298,Z1298⟩,⟨(R Z2212 u44 44),Z6498,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),(R Z7114 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z587 u44 44),Z4733,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u22 Z1502 22),(R (R Z5869 u48 48) u112 112),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2511 49),Z6667,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u112 112),(R Z7418 u44 44),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3617,(R Z7657 u92 92),(R u65 Z62 65)⟩,⟨(R u79 Z745 79),(R Z5105 u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1812,Z6096,Z1812,Z1812⟩,⟨(R u113 Z2733 113),Z6842,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u22 Z259 22),Z3858,(R Z7782 u44 44),(R u22 Z259 22)⟩,⟨(R u22 (R u18 Z1093 18) 22),(R Z5532 u90 90),(R u22 (R u18 Z1093 18) 22),(R u22 (R u18 Z1093 18) 22)⟩,⟨Z1989,Z6316,Z1989,Z1989⟩,⟨Z2987,(R Z6991 u122 122),Z2987,Z2987⟩⟩,⟨⟨(R u65 Z450 65),Z4432,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1356,(R (R Z5739 u48 48) u112 112),Z1356,Z1356⟩,⟨Z2277,Z6547,Z2277,Z2277⟩,⟨Z3203,(R Z7136 u122 122),Z3203,Z3203⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4834 u48 48) u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u22 Z1518 22),Z5968,(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2534 113),(R (R Z6688 u44 44) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3375,Z7442,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3663,(R Z7682 u92 92),(R u65 Z117 65)⟩,⟨(R u15 Z763 15),(R (R Z5153 u48 48) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z1850 104),Z6134,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2806,(R (R Z6877 u44 44) u122 122),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z317 15),Z3882,(R Z7810 u44 44),(R u15 Z317 15)⟩,⟨Z1171,(R (R (R (R Z5568 u48 48) u90 90) u106 106) u112 112),Z1171,Z1171⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6428,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u127 Z3062 127),(R Z7027 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z486,Z4550,Z486,Z486⟩,⟨Z1400,(R (R Z5779 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2319,Z6572,Z2319,Z2319⟩,⟨(R u63 Z3237 63),Z7168,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4894 u48 48) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6011 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2568 113),Z6716,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3437,Z7484,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3496,(R Z7604 u122 122),(R u1 Z12 1)⟩,⟨Z707,(R Z4977 u90 90),Z707,Z707⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z6054 u92 92),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2647,Z6764,Z2647,Z2647⟩⟩,⟨⟨(R u84 Z175 84),Z3741,(R (R Z7726 u44 44) u122 122),(R u84 Z175 84)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z5428 u90 90),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R Z1896 u38 38),(R Z6246 u92 92),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6935,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4136 u90 90),(R Z7851 u122 122),(R (R Z379 u24 24) u40 40)⟩,⟨Z1277,(R Z5636 u106 106),Z1277,Z1277⟩,⟨Z2142,(R Z6478 u92 92),Z2142,Z2142⟩,⟨(R (R Z3123 u92 92) u122 122),Z7096,(R (R Z3123 u92 92) u122 122),(R (R Z3123 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z545 79),Z4692,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1481,(R Z5846 u106 106),Z1481,Z1481⟩,⟨(R u102 Z2383 102),Z6620,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3265 63),(R Z7365 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3582,(R Z7641 u92 92),(R u65 Z34 65)⟩,⟨(R u15 Z726 15),Z5034,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1770,Z6080,Z1770,Z1770⟩,⟨(R u84 Z2693 84),(R (R Z6824 u44 44) u92 92),(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u1 Z213 1),Z3823,Z7756,(R u1 Z213 1)⟩,⟨Z1038,(R Z5509 u90 90),Z1038,Z1038⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6287,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u113 Z2952 113),(R Z6974 u92 92),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4379 u90 90),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u18 Z1302 18),(R (R Z5703 u48 48) u112 112),(R u18 Z1302 18),(R u18 Z1302 18)⟩,⟨Z2219,Z6520,Z2219,Z2219⟩,⟨Z3175,Z7118,Z3175,Z3175⟩⟩,⟨⟨(R Z591 u44 44),Z4749,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1506,Z5891,Z1506,Z1506⟩,⟨(R u49 Z2518 49),(R Z6672 u122 122),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7425 u92 92),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3632,(R Z7663 u92 92),(R u65 Z68 65)⟩,⟨(R u79 Z749 79),(R (R Z5123 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1817,Z6106,Z1817,Z1817⟩,⟨Z2750,(R Z6847 u122 122),Z2750,Z2750⟩⟩,⟨⟨(R u102 Z282 102),Z3863,(R Z7786 u122 122),(R u102 Z282 102)⟩,⟨Z1129,(R (R (R Z5538 u48 48) u90 90) u112 112),Z1129,Z1129⟩,⟨(R u104 Z2006 104),Z6338,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2991,Z6998,Z2991,Z2991⟩⟩,⟨⟨Z462,(R (R Z4456 u48 48) u112 112),Z462,Z462⟩,⟨Z1381,(R (R Z5748 u48 48) u112 112),Z1381,Z1381⟩,⟨(R (R Z2290 u106 106) u112 112),Z6555,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3219,Z7149,Z3219,Z3219⟩⟩,⟨⟨(R u15 Z622 15),(R Z4852 u106 106),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R Z5982 u92 92),Z1530,Z1530⟩,⟨(R u113 Z2540 113),(R Z6698 u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3393,Z7450,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3670,(R (R Z7686 u92 92) u122 122),(R u65 Z128 65)⟩,⟨(R u79 Z786 79),(R (R Z5168 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1854,Z6140,Z1854,Z1854⟩,⟨(R u63 Z2820 63),Z6881,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z3959 u48 48) u112 112),(R Z7833 u44 44),(R u79 Z331 79)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R Z5574 u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6438,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3073,Z7031,Z3073,Z3073⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),Z4580,(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1407,(R (R Z5785 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2331,Z6586,Z2331,Z2331⟩,⟨(R u63 Z3247 63),(R Z7172 u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z686,Z4910,Z686,Z686⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6016,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2594,Z6722,Z2594,Z2594⟩,⟨Z3452,(R Z7488 u122 122),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7622 u122 122),(R u65 Z21 65)⟩,⟨Z711,(R (R Z4987 u48 48) u112 112),Z711,Z711⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6059,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R Z2669 u20 20),Z6783,(R Z2669 u20 20),(R Z2669 u20 20)⟩⟩,⟨⟨Z182,Z3756,Z7730,Z182⟩,⟨(R u84 Z950 84),(R (R Z5460 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u102 Z1901 102),Z6255,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u88 Z2892 88),(R Z6941 u44 44),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),(R (R Z4174 u48 48) u112 112),(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1285 u90 90),Z5650,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2146,(R Z6486 u92 92),Z2146,Z2146⟩,⟨(R u63 Z3128 63),(R Z7102 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z556 79),Z4706,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1493,(R Z5850 u106 106),Z1493,Z1493⟩,⟨Z2401,(R Z6628 u122 122),Z2401,Z2401⟩,⟨(R u63 Z3271 63),(R Z7389 u44 44),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3591,(R (R Z7647 u44 44) u92 92),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z731 15),(R (R Z5047 u48 48) u112 112),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1788,Z6086,Z1788,Z1788⟩,⟨(R u49 Z2707 49),(R (R Z6828 u92 92) u122 122),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3829,(R Z7761 u44 44),(R u65 Z227 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z5517 u48 48) u90 90) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z6292 u122 122),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u113 Z2958 113),(R Z6979 u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4404 u90 90),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u18 Z1306 18),Z5715,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2230,(R Z6531 u122 122),Z2230,Z2230⟩,⟨Z3195,Z7125,Z3195,Z3195⟩⟩,⟨⟨Z602,(R (R Z4764 u48 48) u112 112),Z602,Z602⟩,⟨Z1510,Z5930,Z1510,Z1510⟩,⟨(R u113 Z2526 113),(R Z6676 u44 44),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3326,(R Z7430 u92 92),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3639,(R Z7674 u92 92),(R u1 Z89 1)⟩,⟨(R u79 Z753 79),Z5137,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1828,Z6118,Z1828,Z1828⟩,⟨(R u22 Z2771 22),(R Z6855 u122 122),(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R Z294 u86 86),Z3873,(R (R Z7790 u44 44) u122 122),(R Z294 u86 86)⟩,⟨(R Z1154 u24 24),(R (R Z5544 u90 90) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u104 Z2013 104),(R Z6347 u122 122),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u63 Z3037 63),Z7006,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z473,(R (R Z4498 u48 48) u112 112),Z473,Z473⟩,⟨(R Z1388 u92 92),Z5763,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2294 u106 106) u112 112),Z6560,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3226 u122 122),Z7160,(R Z3226 u122 122),(R Z3226 u122 122)⟩⟩,⟨⟨(R u79 Z645 79),Z4862,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1548 u86 86) u90 90),Z5990,(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),Z6703,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,Z7458,Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3688,Z7693,Z141⟩,⟨(R u79 Z792 79),(R Z5177 u106 106),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1858,(R Z6152 u44 44),Z1858,Z1858⟩,⟨(R u127 Z2840 127),(R Z6889 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4004,Z7838,(R u79 Z343 79)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2096,(R Z6448 u122 122),Z2096,Z2096⟩,⟨(R Z3092 u44 44),(R Z7035 u122 122),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z512,(R Z4652 u106 106),Z512,Z512⟩,⟨(R Z1418 u20 20),(R Z5818 u106 106),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨Z2344,Z6591,Z2344,Z2344⟩,⟨(R u127 Z3251 127),Z7305,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,(R Z4952 u90 90),Z691,Z691⟩,⟨(R Z1628 u24 24),Z6023,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2598 49),Z6729,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3458,(R (R Z7573 u44 44) u92 92),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3540,(R Z7629 u122 122),(R u65 Z25 65)⟩,⟨Z716,Z5004,Z716,Z716⟩,⟨(R Z1735 u38 38),Z6066,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2678,Z6791,Z2678,Z2678⟩⟩,⟨⟨(R u84 Z187 84),Z3774,Z7737,(R u84 Z187 84)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R Z5469 u48 48) u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R u104 (R u102 Z1952 102) 104),Z6264,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u88 Z2900 88),(R Z6945 u122 122),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u88 Z393 88),Z4320,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1292,(R Z5665 u106 106),Z1292,Z1292⟩,⟨Z2156,(R (R Z6491 u92 92) u122 122),Z2156,Z2156⟩,⟨(R u127 Z3152 127),(R Z7107 u92 92),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z568,(R (R Z4716 u48 48) u112 112),Z568,Z568⟩,⟨Z1497,(R (R Z5859 u48 48) u112 112),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6659,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7397 u122 122),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3613,(R (R Z7651 u92 92) u122 122),(R u1 Z42 1)⟩,⟨(R u15 Z741 15),Z5054,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1798,Z6091,Z1798,Z1798⟩,⟨Z2724,Z6835,Z2724,Z2724⟩⟩,⟨⟨(R u65 Z239 65),Z3847,Z7766,(R u65 Z239 65)⟩,⟨(R u22 (R u18 Z1081 18) 22),(R Z5521 u90 90),(R u22 (R u18 Z1081 18) 22),(R u22 (R u18 Z1081 18) 22)⟩,⟨(R u102 Z1969 102),Z6306,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2978,(R Z6987 u44 44),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z441 65),(R Z4412 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1343,(R Z5733 u106 106),Z1343,Z1343⟩,⟨Z2238,Z6538,Z2238,Z2238⟩,⟨Z3199,Z7131,Z3199,Z3199⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4819 u90 90) u106 106),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u22 Z1514 22),Z5956,(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2530 113),(R Z6683 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,Z7434,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3649,(R (R Z7678 u44 44) u92 92),(R u1 Z103 1)⟩,⟨Z758,Z5146,Z758,Z758⟩,⟨Z1846,Z6126,Z1846,Z1846⟩,⟨Z2790,(R Z6873 u122 122),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z308 15),Z3878,(R Z7795 u122 122),(R u15 Z308 15)⟩,⟨(R u88 Z1161 88),(R (R Z5559 u90 90) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6410,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z3051 127),(R Z7022 u44 44),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z481,Z4534,Z481,Z481⟩,⟨Z1393,(R Z5771 u106 106),Z1393,Z1393⟩,⟨Z2303,(R Z6566 u122 122),Z2303,Z2303⟩,⟨(R u63 Z3232 63),(R Z7164 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4884 u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R (R Z1552 u86 86) u90 90),Z5996,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 (R u18 Z2548 18) 49),(R Z6710 u122 122),(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3418,Z7477,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z152,Z3716,(R Z7700 u44 44),Z152⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5188 u48 48) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z1862 104),Z6158,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z2850 127),(R Z6896 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z4032,(R Z7842 u122 122),Z353⟩,⟨Z1247,(R (R Z5604 u48 48) u112 112),Z1247,Z1247⟩,⟨Z2125,(R Z6455 u92 92),Z2125,Z2125⟩,⟨(R Z3097 u44 44),(R Z7063 u44 44),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4664 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1464,(R (R Z5828 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2354,(R Z6599 u122 122),Z2354,Z2354⟩,⟨(R u127 Z3255 127),(R Z7341 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z695,(R Z4966 u90 90),Z695,Z695⟩,⟨(R u88 Z1646 88),Z6031,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2623 113),Z6737,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3464,(R (R Z7577 u92 92) u122 122),Z3464,Z3464⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3491,(R Z7592 u44 44),(R u1 Z5 1)⟩,⟨Z704,(R Z4973 u90 90),Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6044,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2635 113),Z6744,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z166 u20 20),Z3733,(R Z7723 u44 44),(R Z166 u20 20)⟩,⟨Z934,(R Z5421 u90 90),Z934,Z934⟩,⟨(R Z1892 u38 38),(R Z6166 u122 122),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6917,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4052,(R (R Z7848 u44 44) u122 122),(R (R Z376 u24 24) u40 40)⟩,⟨(R Z1260 u17 17),Z5615,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z2134 u106 106),(R (R Z6474 u44 44) u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R (R Z3120 u92 92) u122 122),Z7080,(R (R Z3120 u92 92) u122 122),(R (R Z3120 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z4678 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1478,(R (R (R Z5843 u48 48) u106 106) u112 112),Z1478,Z1478⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6612 u44 44),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R u127 Z3260 127),Z7356,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R (R Z7638 u44 44) u92 92),(R u65 Z30 65)⟩,⟨Z721,(R Z5014 u106 106),Z721,Z721⟩,⟨(R u102 Z1757 102),Z6072,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u84 Z2688 84),(R Z6819 u92 92),(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨(R u1 Z201 1),Z3810,Z7744,(R u1 Z201 1)⟩,⟨Z1023,(R (R Z5495 u48 48) u112 112),Z1023,Z1023⟩,⟨(R u102 Z1958 102),Z6278,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u49 Z2920 49),(R Z6971 u92 92),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z406,Z4368,Z406,Z406⟩,⟨(R u18 Z1299 18),(R (R (R Z5689 u48 48) u106 106) u112 112),(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R Z2214 u44 44),Z6504,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),(R Z7115 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z588 u44 44),Z4738,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1503,(R (R Z5870 u48 48) u112 112),Z1503,Z1503⟩,⟨(R u49 Z2514 49),Z6668,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7422 u122 122),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3618,(R Z7658 u92 92),(R u65 Z63 65)⟩,⟨(R u79 Z746 79),(R (R Z5108 u90 90) u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1813,(R Z6098 u122 122),Z1813,Z1813⟩,⟨(R u113 Z2739 113),(R Z6843 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u22 Z261 22),Z3860,Z7783,(R u22 Z261 22)⟩,⟨(R u22 (R u18 Z1094 18) 22),(R Z5534 u90 90),(R u22 (R u18 Z1094 18) 22),(R u22 (R u18 Z1094 18) 22)⟩,⟨(R Z2001 u40 40),(R Z6330 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z2988,Z6992,Z2988,Z2988⟩⟩,⟨⟨(R u65 Z452 65),(R Z4444 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1361,Z5741,Z1361,Z1361⟩,⟨Z2278,Z6548,Z2278,Z2278⟩,⟨Z3212,Z7141,Z3212,Z3212⟩⟩,⟨⟨(R Z617 u92 92),Z4836,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1519,Z5970,Z1519,Z1519⟩,⟨(R u113 Z2535 113),Z6692,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3378,(R Z7443 u122 122),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3665,(R Z7683 u92 92),(R u65 Z118 65)⟩,⟨(R u15 Z764 15),Z5155,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z1851 104),Z6136,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2808 63),Z6878,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3884,(R Z7814 u122 122),(R u15 Z318 15)⟩,⟨Z1181,(R (R Z5569 u90 90) u106 106),Z1181,Z1181⟩,⟨(R u104 (R u102 Z2069 102) 104),(R Z6430 u44 44),(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u127 Z3063 127),(R Z7028 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z496,(R Z4562 u106 106),Z496,Z496⟩,⟨Z1401,Z5781,Z1401,Z1401⟩,⟨Z2326,Z6580,Z2326,Z2326⟩,⟨(R u63 Z3238 63),(R Z7169 u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z669,(R (R Z4899 u48 48) u112 112),Z669,Z669⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6012 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2570 113),(R Z6719 u92 92),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3439,(R Z7485 u122 122),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3498,Z7609,(R (R u1 Z18 1) u17 17)⟩,⟨Z708,(R Z4978 u90 90),Z708,Z708⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6055 u92 92),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2652,(R Z6774 u44 44),Z2652,Z2652⟩⟩,⟨⟨Z176,Z3742,Z7727,Z176⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z5439 u48 48) u112 112),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z1897,(R Z6248 u92 92),Z1897,Z1897⟩,⟨Z2886,Z6936,Z2886,Z2886⟩⟩,⟨⟨Z380,Z4140,(R Z7852 u122 122),Z380⟩,⟨Z1280,(R (R Z5647 u48 48) u112 112),Z1280,Z1280⟩,⟨Z2143,(R Z6479 u92 92),Z2143,Z2143⟩,⟨Z3124,Z7097,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4694 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,(R (R (R Z5847 u48 48) u106 106) u112 112),Z1482,Z1482⟩,⟨Z2384,Z6623,Z2384,Z2384⟩,⟨(R u63 Z3266 63),Z7374,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z35,Z3585,(R (R Z7642 u92 92) u122 122),Z35⟩,⟨(R u15 Z727 15),(R (R (R Z5038 u48 48) u106 106) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1783,(R Z6082 u44 44),Z1783,Z1783⟩,⟨Z2694,(R Z6825 u92 92),Z2694,Z2694⟩⟩,⟨⟨(R u65 Z221 65),Z3826,(R Z7758 u122 122),(R u65 Z221 65)⟩,⟨Z1063,(R Z5510 u90 90),Z1063,Z1063⟩,⟨(R u104 (R u102 Z1962 102) 104),Z6288,(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u113 Z2953 113),(R Z6976 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4384 u90 90),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u18 Z1303 18),(R (R Z5704 u48 48) u112 112),(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z2223,Z6524,Z2223,Z2223⟩,⟨Z3177,Z7119,Z3177,Z3177⟩⟩,⟨⟨Z593,(R Z4754 u90 90),Z593,Z593⟩,⟨Z1507,Z5915,Z1507,Z1507⟩,⟨(R u49 Z2521 49),(R Z6673 u44 44),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3321,(R Z7426 u92 92),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7664 u92 92),(R u65 Z70 65)⟩,⟨(R u79 Z750 79),Z5125,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1818,Z6108,Z1818,Z1818⟩,⟨Z2753,(R Z6851 u44 44),Z2753,Z2753⟩⟩,⟨⟨(R u102 Z286 102),Z3864,(R Z7787 u44 44),(R u102 Z286 102)⟩,⟨(R Z1150 u24 24),(R Z5539 u90 90),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R u104 Z2007 104),Z6342,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z3024 63),Z6999,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z465,Z4460,Z465,Z465⟩,⟨Z1382,(R (R Z5749 u48 48) u112 112),Z1382,Z1382⟩,⟨(R (R Z2291 u106 106) u112 112),Z6556,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3223,(R Z7151 u122 122),Z3223,Z3223⟩⟩,⟨⟨(R u15 Z631 15),(R (R Z4855 u48 48) u112 112),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1536,(R Z5984 u92 92),Z1536,Z1536⟩,⟨Z2541,(R Z6699 u122 122),Z2541,Z2541⟩,⟨Z3394,Z7451,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3680,(R (R Z7687 u92 92) u122 122),(R u65 Z129 65)⟩,⟨(R u79 Z787 79),(R Z5173 u106 106),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u104 Z1855 104),Z6146,(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2826 63),(R Z6882 u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3992,(R Z7835 u44 44),(R u79 Z335 79)⟩,⟨(R u88 Z1216 88),(R (R (R Z5577 u48 48) u90 90) u112 112),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2083,Z6440,Z2083,Z2083⟩,⟨Z3082,Z7032,Z3082,Z3082⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R Z4624 u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1410,Z5786,Z1410,Z1410⟩,⟨Z2340,Z6587,Z2340,Z2340⟩,⟨(R u127 Z3248 127),Z7297,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R (R Z4917 u48 48) u112 112),Z688,Z688⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6018,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6726 u44 44),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3454,(R Z7567 u92 92),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3536,(R Z7624 u44 44),(R u65 Z22 65)⟩,⟨Z713,Z4988,Z713,Z713⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨(R Z2670 u20 20),Z6784,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R u84 Z183 84),Z3763,(R Z7731 u122 122),(R u84 Z183 84)⟩,⟨(R u84 Z951 84),Z5465,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u102 Z1906 102),Z6256,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6942,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨Z390,(R (R Z4176 u48 48) u112 112),Z390,Z390⟩,⟨(R Z1286 u90 90),Z5653,(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2153,(R Z6487 u92 92),Z2153,Z2153⟩,⟨(R u63 Z3138 63),Z7104,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4710 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R Z5851 u106 106),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6653 u44 44),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7390 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R Z7648 u92 92),(R u1 Z39 1)⟩,⟨(R u15 Z732 15),(R (R Z5051 u48 48) u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1789,Z6087,Z1789,Z1789⟩,⟨(R u49 Z2712 49),Z6829,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R (R Z7762 u44 44) u122 122),(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),(R Z5518 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6301 u92 92),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R Z2961 u122 122),(R Z6980 u92 92),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4406 u48 48) u90 90) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5716,Z1307,Z1307⟩,⟨Z2235,(R Z6532 u122 122),Z2235,Z2235⟩,⟨Z3196,Z7126,Z3196,Z3196⟩⟩,⟨⟨Z604,Z4803,Z604,Z604⟩,⟨(R u22 Z1511 22),Z5942,(R u22 Z1511 22),(R u22 Z1511 22)⟩,⟨(R u113 Z2527 113),(R Z6679 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3327,(R Z7431 u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3641,(R Z7675 u92 92),(R u1 Z90 1)⟩,⟨(R u79 Z754 79),Z5138,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1834,Z6120,Z1834,Z1834⟩,⟨(R Z2774 u38 38),(R Z6858 u44 44),(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z300,Z3874,Z7791,Z300⟩,⟨(R u88 Z1156 88),(R (R (R Z5547 u48 48) u90 90) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2022,(R Z6402 u92 92),Z2022,Z2022⟩,⟨(R u127 Z3045 127),Z7007,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z475,(R (R Z4500 u48 48) u112 112),Z475,Z475⟩,⟨(R Z1389 u92 92),(R (R Z5764 u48 48) u112 112),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2295,Z6562,Z2295,Z2295⟩,⟨Z3227,Z7161,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4864 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1549 u90 90),Z5991,(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6704,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3412,Z7459,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z146,Z3697,Z7694,Z146⟩,⟨(R Z810 u112 112),(R (R Z5179 u48 48) u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1859,Z6154,Z1859,Z1859⟩,⟨(R u127 Z2846 127),Z6890,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4012,(R Z7839 u122 122),(R u79 Z344 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5598,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2104,(R Z6450 u92 92),Z2104,Z2104⟩,⟨(R Z3094 u44 44),(R Z7036 u122 122),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z4658 u48 48) u106 106) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1420 u20 20),(R (R (R Z5819 u48 48) u106 106) u112 112),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨Z2345,Z6594,Z2345,Z2345⟩,⟨(R u127 Z3252 127),(R Z7327 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z692,Z4953,Z692,Z692⟩,⟨Z1629,(R Z6027 u122 122),Z1629,Z1629⟩,⟨(R u49 Z2610 49),(R Z6730 u122 122),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3460,(R Z7574 u92 92),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3542,Z7630,(R u65 Z26 65)⟩,⟨Z717,(R (R Z5008 u48 48) u112 112),Z717,Z717⟩,⟨Z1736,Z6067,Z1736,Z1736⟩,⟨Z2681,(R Z6806 u92 92),Z2681,Z2681⟩⟩,⟨⟨Z189,Z3793,Z7738,Z189⟩,⟨(R u88 (R u84 Z1003 84) 88),Z5471,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6270,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6959 u92 92),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4340,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R u18 Z1293 18),Z5666,(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2189,(R (R Z6492 u92 92) u122 122),Z2189,Z2189⟩,⟨(R u127 Z3153 127),(R Z7108 u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z577,(R (R Z4718 u48 48) u112 112),Z577,Z577⟩,⟨Z1499,(R (R Z5863 u48 48) u112 112),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6660,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7411 u92 92),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3614,(R Z7654 u92 92),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z742 79),(R (R Z5098 u48 48) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1800,Z6092,Z1800,Z1800⟩,⟨(R u113 Z2727 113),Z6836,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,Z3848,(R Z7767 u122 122),Z244⟩,⟨(R u22 (R u18 Z1082 18) 22),(R Z5522 u90 90),(R u22 (R u18 Z1082 18) 22),(R u22 (R u18 Z1082 18) 22)⟩,⟨(R u102 Z1970 102),Z6310,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2981,Z6988,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z446 65),(R Z4418 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1344,(R (R (R Z5734 u48 48) u106 106) u112 112),Z1344,Z1344⟩,⟨Z2240,Z6539,Z2240,Z2240⟩,⟨Z3200,(R Z7132 u44 44),Z3200,Z3200⟩⟩,⟨⟨Z613,(R (R (R Z4822 u48 48) u90 90) u112 112),Z613,Z613⟩,⟨(R u22 Z1515 22),Z5958,(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2531 113),(R Z6684 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3355,(R Z7439 u44 44),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3651,(R (R Z7679 u44 44) u92 92),(R u1 Z104 1)⟩,⟨(R u15 Z759 15),Z5147,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1847,Z6130,Z1847,Z1847⟩,⟨(R u102 Z2793 102),(R Z6874 u44 44),(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨(R u15 Z309 15),Z3879,(R Z7796 u122 122),(R u15 Z309 15)⟩,⟨(R u88 Z1162 88),(R (R (R Z5562 u48 48) u90 90) u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6412,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z3056 127),Z7023,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z483,(R (R Z4538 u48 48) u112 112),Z483,Z483⟩,⟨Z1395,(R Z5772 u106 106),Z1395,Z1395⟩,⟨Z2304,(R Z6567 u122 122),Z2304,Z2304⟩,⟨(R u63 Z3233 63),(R Z7165 u44 44),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z657 79),(R (R (R Z4885 u48 48) u106 106) u112 112),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1553,Z5999,Z1553,Z1553⟩,⟨(R u49 Z2549 49),(R Z6711 u122 122),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3420,(R Z7479 u44 44),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z159,Z3718,Z7701,Z159⟩,⟨(R u22 (R u18 Z881 18) 22),(R (R Z5189 u48 48) u112 112),(R u22 (R u18 Z881 18) 22),(R u22 (R u18 Z881 18) 22)⟩,⟨Z1868,Z6160,Z1868,Z1868⟩,⟨(R u127 Z2852 127),Z6897,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,(R (R Z4034 u48 48) u112 112),(R Z7843 u44 44),Z354⟩,⟨Z1248,Z5605,Z1248,Z1248⟩,⟨Z2128,(R Z6456 u92 92),Z2128,Z2128⟩,⟨Z3105,(R Z7067 u122 122),Z3105,Z3105⟩⟩,⟨⟨(R u15 Z524 15),(R Z4668 u106 106),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1465,(R (R Z5832 u48 48) u112 112),Z1465,Z1465⟩,⟨Z2355,(R Z6600 u122 122),Z2355,Z2355⟩,⟨(R u127 Z3256 127),Z7343,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z696,(R Z4967 u90 90),Z696,Z696⟩,⟨(R u88 Z1647 88),Z6032,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2624 113),Z6738,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3465,(R Z7583 u44 44),Z3465,Z3465⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3493,(R Z7596 u122 122),(R u1 Z8 1)⟩,⟨Z705,(R (R (R Z4975 u48 48) u90 90) u112 112),Z705,Z705⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6050,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2636 113),Z6745,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R Z167 u20 20),Z3735,(R Z7724 u44 44),(R Z167 u20 20)⟩,⟨Z935,(R (R Z5424 u90 90) u106 106),Z935,Z935⟩,⟨(R Z1893 u38 38),(R Z6168 u122 122),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6930,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4106 u48 48) u112 112),Z7849,(R (R Z377 u24 24) u40 40)⟩,⟨Z1273,Z5630,Z1273,Z1273⟩,⟨Z2135,(R (R Z6475 u44 44) u92 92),Z2135,Z2135⟩,⟨(R (R Z3121 u92 92) u122 122),(R Z7081 u122 122),(R (R Z3121 u92 92) u122 122),(R (R Z3121 u92 92) u122 122)⟩⟩,⟨⟨(R u79 Z543 79),(R (R Z4680 u48 48) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1479,(R Z5844 u106 106),Z1479,Z1479⟩,⟨(R (R Z2372 u38 38) u48 48),Z6615,(R (R Z2372 u38 38) u48 48),(R (R Z2372 u38 38) u48 48)⟩,⟨(R u127 Z3261 127),(R Z7357 u44 44),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3575,(R Z7639 u92 92),(R u65 Z31 65)⟩,⟨Z722,(R (R Z5017 u48 48) u112 112),Z722,Z722⟩,⟨(R Z1762 u106 106),Z6078,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2689 84),(R Z6820 u92 92),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u1 Z207 1),Z3813,(R Z7754 u44 44),(R u1 Z207 1)⟩,⟨(R u22 Z1025 22),(R (R Z5504 u48 48) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u102 Z1959 102),Z6280,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u49 Z2921 49),(R Z6972 u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4372 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1300,(R Z5691 u106 106),Z1300,Z1300⟩,⟨Z2217,Z6512,Z2217,Z2217⟩,⟨(R u127 Z3165 127),(R Z7116 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4740,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1504,(R (R Z5871 u48 48) u112 112),Z1504,Z1504⟩,⟨(R u49 Z2515 49),(R Z6670 u122 122),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,(R Z7423 u92 92),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R (R Z7659 u92 92) u122 122),(R u65 Z65 65)⟩,⟨(R u79 Z747 79),(R (R (R Z5111 u48 48) u90 90) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1814,(R Z6099 u122 122),Z1814,Z1814⟩,⟨(R u113 Z2744 113),Z6844,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3861,Z7784,(R Z269 u38 38)⟩,⟨(R u22 (R u18 Z1095 18) 22),(R (R Z5535 u90 90) u106 106),(R u22 (R u18 Z1095 18) 22),(R u22 (R u18 Z1095 18) 22)⟩,⟨(R Z2002 u40 40),Z6334,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z2989,Z6995,Z2989,Z2989⟩⟩,⟨⟨Z455,Z4452,Z455,Z455⟩,⟨Z1364,(R (R Z5743 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2288,(R Z6551 u44 44),Z2288,Z2288⟩,⟨Z3213,Z7142,Z3213,Z3213⟩⟩,⟨⟨Z618,(R (R Z4845 u48 48) u112 112),Z618,Z618⟩,⟨(R u22 Z1520 22),Z5972,(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2537 113),Z6695,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,Z7444,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3666,(R (R Z7684 u92 92) u122 122),(R u65 Z126 65)⟩,⟨(R u15 Z766 15),Z5156,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1852,Z6138,Z1852,Z1852⟩,⟨(R u63 Z2814 63),Z6879,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3885,Z7815,(R u15 Z320 15)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5571 u90 90) u106 106),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6434,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z3068,(R Z7029 u44 44),Z3068,Z3068⟩⟩,⟨⟨(R Z506 u90 90),(R (R Z4576 u48 48) u112 112),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1404,(R (R Z5783 u48 48) u112 112),Z1404,Z1404⟩,⟨Z2327,(R Z6583 u44 44),Z2327,Z2327⟩,⟨(R u63 Z3241 63),Z7170,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z671,(R (R Z4900 u48 48) u112 112),Z671,Z671⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6014,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2573 113),Z6720,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3445,Z7486,Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3500,(R Z7611 u122 122),(R u65 Z19 65)⟩,⟨Z709,Z4980,Z709,Z709⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6056 u92 92),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2653,Z6780,Z2653,Z2653⟩⟩,⟨⟨(R u84 Z177 84),Z3745,Z7728,(R u84 Z177 84)⟩,⟨(R u84 Z948 84),Z5441,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u102 Z1899 102),Z6250,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u104 Z2888 104),Z6937,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u88 Z382 88),Z4144,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1282 u90 90),(R (R Z5648 u48 48) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2144,(R Z6480 u92 92),Z2144,Z2144⟩,⟨(R u63 Z3125 63),Z7098,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4696 u48 48) u112 112),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1490,Z1490⟩,⟨(R u102 Z2394 102),Z6624,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3268 63),(R Z7383 u44 44),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3586,(R Z7643 u92 92),(R u1 Z36 1)⟩,⟨(R u15 Z728 15),(R Z5040 u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1786,(R Z6083 u44 44),Z1786,Z1786⟩,⟨Z2700,(R Z6826 u92 92),Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3827,(R Z7759 u44 44),(R u65 Z225 65)⟩,⟨Z1064,(R Z5511 u90 90),Z1064,Z1064⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6290 u122 122),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u113 Z2955 113),(R (R Z6977 u44 44) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u1 Z421 1),(R (R Z4396 u90 90) u106 106),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1304,(R Z5710 u106 106),Z1304,Z1304⟩,⟨Z2224,Z6526,Z2224,Z2224⟩,⟨Z3186,(R Z7123 u44 44),Z3186,Z3186⟩⟩,⟨⟨Z595,Z4757,Z595,Z595⟩,⟨(R u22 Z1508 22),Z5918,(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 (R Z2524 u17 17) 49),(R Z6674 u44 44),(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨Z3324,(R Z7428 u92 92),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3635,(R Z7665 u92 92),(R Z87 u82 82)⟩,⟨(R u79 Z751 79),Z5128,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1821,Z6110,Z1821,Z1821⟩,⟨(R u22 Z2757 22),Z6852,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u102 Z288 102),Z3866,(R Z7788 u44 44),(R u102 Z288 102)⟩,⟨(R Z1151 u24 24),(R Z5540 u90 90),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u104 Z2009 104),Z6344,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z3025 63),(R Z7000 u122 122),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z471,Z4468,Z471,Z471⟩,⟨Z1383,Z5750,Z1383,Z1383⟩,⟨(R Z2292 u106 106),Z6558,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3224 u122 122),(R Z7158 u44 44),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u15 Z634 15),Z4857,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1542,Z5986,Z1542,Z1542⟩,⟨(R u49 Z2542 49),(R Z6700 u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R Z7452 u122 122),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3683,Z7688,(R u65 Z130 65)⟩,⟨(R u79 Z789 79),(R (R (R Z5174 u48 48) u106 106) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 Z1856 104),Z6148,(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2834 127),(R Z6883 u122 122),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z3996 u90 90),(R (R Z7836 u44 44) u122 122),(R u79 Z340 79)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R (R Z5581 u48 48) u90 90) u112 112),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2084,Z6442,Z2084,Z2084⟩,⟨Z3084,(R Z7033 u122 122),Z3084,Z3084⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R (R Z4634 u48 48) u112 112),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1413,Z5788,Z1413,Z1413⟩,⟨Z2342,Z6588,Z2342,Z2342⟩,⟨(R u127 Z3249 127),Z7298,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,Z4919,Z689,Z689⟩,⟨Z1606,Z6019,Z1606,Z1606⟩,⟨(R u49 Z2596 49),Z6727,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3455,(R Z7568 u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3538,(R Z7625 u44 44),(R u65 Z23 65)⟩,⟨Z714,Z4989,Z714,Z714⟩,⟨(R Z1733 u38 38),Z6063,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2671 u20 20),(R Z6788 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R u84 Z184 84),Z3765,(R Z7732 u122 122),(R u84 Z184 84)⟩,⟨(R u84 Z952 84),(R Z5466 u106 106),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1923,Z6258,Z1923,Z1923⟩,⟨(R u104 Z2897 104),Z6943,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u88 Z391 88),Z4184,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1287,(R Z5656 u106 106),Z1287,Z1287⟩,⟨Z2154,(R Z6488 u92 92),Z2154,Z2154⟩,⟨(R u63 Z3140 63),Z7105,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z562,(R (R Z4712 u48 48) u112 112),Z562,Z562⟩,⟨Z1495,(R Z5852 u106 106),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6654 u44 44),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R (R Z7391 u44 44) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3595,(R Z7649 u92 92),(R u1 Z40 1)⟩,⟨(R u15 Z735 15),(R (R Z5052 u48 48) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1791,Z6088,Z1791,Z1791⟩,⟨(R u49 Z2717 49),Z6830,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3831,Z7763,(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),(R Z5519 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u102 Z1967 102),(R Z6302 u92 92),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2972,(R (R Z6981 u92 92) u122 122),Z2972,Z2972⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z4407 u48 48) u90 90) u112 112),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u18 Z1308 18),(R (R Z5728 u48 48) u112 112),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2236,Z6535,Z2236,Z2236⟩,⟨Z3197,(R Z7127 u122 122),Z3197,Z3197⟩⟩,⟨⟨Z606,(R (R Z4809 u48 48) u112 112),Z606,Z606⟩,⟨Z1512,Z5954,Z1512,Z1512⟩,⟨(R u113 Z2528 113),(R Z6680 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3328,(R Z7432 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3642,(R Z7676 u92 92),(R u1 Z91 1)⟩,⟨(R u79 Z755 79),(R Z5141 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z6122 u92 92),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨Z2781,(R Z6869 u44 44),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z302 15),Z3875,(R Z7793 u122 122),(R u15 Z302 15)⟩,⟨(R u88 Z1158 88),(R Z5548 u90 90),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2029,(R Z6404 u92 92),Z2029,Z2029⟩,⟨(R u127 Z3049 127),(R Z7011 u44 44),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z478,Z4502,Z478,Z478⟩,⟨(R Z1390 u92 92),(R Z5769 u106 106),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2300,Z6563,Z2300,Z2300⟩,⟨(R Z3228 u122 122),(R Z7162 u122 122),(R Z3228 u122 122),(R Z3228 u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4866,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1550 u86 86),Z5992,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2546 49),(R Z6707 u122 122),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3413,Z7465,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z148,Z3701,Z7695,Z148⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z5183 u48 48) u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1860,Z6155,Z1860,Z1860⟩,⟨(R u127 Z2847 127),Z6891,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4024 u106 106),Z7840,(R u79 Z346 79)⟩,⟨Z1235,Z5600,Z1235,Z1235⟩,⟨Z2107,(R Z6452 u92 92),Z2107,Z2107⟩,⟨(R Z3095 u44 44),Z7058,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u15 Z517 15),(R (R (R Z4659 u48 48) u106 106) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1447,(R Z5822 u106 106),Z1447,Z1447⟩,⟨Z2347,Z6595,Z2347,Z2347⟩,⟨(R u127 Z3253 127),(R Z7331 u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z693,(R (R Z4962 u48 48) u112 112),Z693,Z693⟩,⟨(R Z1630 u24 24),(R Z6028 u122 122),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2621 113),Z6735,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3462,(R Z7575 u92 92),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3543,(R Z7631 u122 122),(R u65 Z27 65)⟩,⟨Z718,Z5009,Z718,Z718⟩,⟨(R Z1737 u38 38),Z6068,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u84 Z2682 84),(R Z6813 u44 44),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨Z194,Z3794,Z7739,Z194⟩,⟨(R u84 Z1006 84),(R (R Z5484 u48 48) u112 112),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6272,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z6966 u44 44),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u104 Z397 104),(R Z4344 u106 106),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R u18 Z1296 18),(R (R Z5668 u48 48) u112 112),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨Z2204,Z6494,Z2204,Z2204⟩,⟨(R u127 Z3154 127),(R Z7112 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z579,(R (R Z4720 u48 48) u112 112),Z579,Z579⟩,⟨Z1500,(R (R Z5864 u48 48) u112 112),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6664,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3297 127),Z7413,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3615,(R (R Z7655 u44 44) u92 92),(R u1 Z44 1)⟩,⟨(R u79 Z743 79),(R Z5102 u90 90),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1808,Z6094,Z1808,Z1808⟩,⟨(R u113 Z2731 113),Z6837,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3849,(R Z7768 u122 122),Z247⟩,⟨(R u22 (R u18 Z1083 18) 22),(R (R Z5525 u90 90) u106 106),(R u22 (R u18 Z1083 18) 22),(R u22 (R u18 Z1083 18) 22)⟩,⟨(R u102 Z1975 102),Z6311,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2984,Z6989,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z447 65),(R Z4420 u90 90),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1345,(R Z5736 u106 106),Z1345,Z1345⟩,⟨Z2241,Z6540,Z2241,Z2241⟩,⟨Z3201,Z7133,Z3201,Z3201⟩⟩,⟨⟨(R Z614 u92 92),(R Z4823 u90 90),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1516,Z5960,Z1516,Z1516⟩,⟨(R u113 Z2532 113),(R (R Z6686 u44 44) u122 122),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3357,Z7440,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3658,(R (R Z7680 u44 44) u92 92),(R u65 Z115 65)⟩,⟨(R u15 Z760 15),(R Z5150 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1848,Z6131,Z1848,Z1848⟩,⟨(R u102 Z2796 102),(R Z6875 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨(R u15 Z314 15),Z3880,Z7804,(R u15 Z314 15)⟩,⟨Z1167,(R Z5563 u90 90),Z1167,Z1167⟩,⟨(R u104 Z2062 104),Z6416,(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u127 Z3057 127),Z7024,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z484,(R (R Z4539 u48 48) u112 112),Z484,Z484⟩,⟨Z1397,(R Z5773 u106 106),Z1397,Z1397⟩,⟨Z2312,(R Z6568 u122 122),Z2312,Z2312⟩,⟨(R u63 Z3234 63),(R (R Z7166 u44 44) u122 122),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4888 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6000,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 (R u18 Z2550 18) 49),(R Z6712 u122 122),(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3432,(R Z7481 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3719,Z7702,(R Z162 u20 20)⟩,⟨(R u22 (R u18 Z882 18) 22),Z5192,(R u22 (R u18 Z882 18) 22),(R u22 (R u18 Z882 18) 22)⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨Z2855,Z6898,Z2855,Z2855⟩⟩,⟨⟨Z364,(R (R Z4036 u48 48) u112 112),(R (R Z7845 u44 44) u122 122),Z364⟩,⟨(R Z1256 u17 17),Z5606,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨(R Z2130 u106 106),(R Z6460 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3114,(R Z7070 u92 92),Z3114,Z3114⟩⟩,⟨⟨(R u15 Z525 15),(R Z4670 u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1468,(R (R Z5833 u48 48) u112 112),Z1468,Z1468⟩,⟨Z2358,Z6607,Z2358,Z2358⟩,⟨(R u127 Z3257 127),(R Z7348 u44 44),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z697,(R Z4968 u90 90),Z697,Z697⟩,⟨(R u88 Z1652 88),Z6040,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2632 113),Z6739,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3467,Z7584,Z3467,Z3467⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35300 ok35300)
