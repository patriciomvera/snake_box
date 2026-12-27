import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s25367 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1116982328255512604) (lf 57349) (lf 57349)) (node (lf 12282290311) (lf 9150548914451132366872) (lf 12282290311) (lf 12282290311)) (node (lf 1089990970954113218) (lf 860285395295158292) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 17249050813) (lf 7305793452179133595690) (lf 17249050813) (lf 17249050813))) (node (node (lf 11476787339) (lf 117661167542358) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 119854284357678) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980336797) (lf 1004413780731969604) (lf 16980336797) (lf 16980336797)) (lf 3490077)) (node (node (lf 3691175955) (lf 85766202163216) (lf 3691175955) (lf 3691175955)) (node (lf 12685107357) (lf 963870382258569270) (lf 12685107357) (lf 12685107357)) (node (lf 1621357445551800420) (lf 12348489736) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3490133)) (node (node (lf 12684861595) (lf 113256140750864) (lf 12684861595) (lf 12684861595)) (node (lf 99740291179273090748661770) (lf 963882477960216652) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 129752305074196) (lf 8121147479) (lf 8121147479)) (lf 107212584452112))) (node (node (node (lf 1597575) (lf 117660831105076) (lf 1597575) (lf 1597575)) (node (lf 1548459) (lf 837755296893321244) (lf 1548459) (lf 1548459)) (node (lf 103366625961301253300994070) (lf 122608163455012) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 2056439) (lf 118759201898546) (lf 2056439) (lf 2056439))) (node (node (lf 10537246853) (lf 113260637192270) (lf 10537246853) (lf 10537246853)) (node (lf 9076653869361651925142) (lf 102261024309300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 876645) (lf 13288128575) (lf 876645) (lf 876645)) (lf 3309867)) (node (node (lf 48932092846089) (lf 102258474123280) (lf 48932092846089) (lf 48932092846089)) (node (lf 11806492703664705568800) (lf 7896125300132025040954) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7181262891) (lf 828739301008506892) (lf 7181262891) (lf 7181262891)) (lf 3539297)) (node (node (lf 778267) (lf 702645109048705048) (lf 778267) (lf 778267)) (node (lf 59928551710789) (lf 1135024762163822678) (lf 59928551710789) (lf 59928551710789)) (node (lf 9150697582724241866934) (lf 1062947375842476068) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 112163272884240))) (node (node (node (lf 4630683653) (lf 107214598307894) (lf 4630683653) (lf 4630683653)) (node (lf 1466419) (lf 918820093407363100) (lf 1466419) (lf 1466419)) (node (lf 5973401625) (lf 12819152934) (lf 5973401625) (lf 5973401625)) (node (lf 8658034785) (lf 8707746011679214305340) (lf 8658034785) (lf 8658034785))) (node (node (lf 3422724115) (lf 119859854573658) (lf 3422724115) (lf 3422724115)) (node (lf 136901614297241) (lf 138551887888436) (lf 136901614297241) (lf 136901614297241)) (node (lf 1990851) (lf 14497079384) (lf 1990851) (lf 1990851)) (lf 3473723)) (node (node (lf 972878685320454294) (lf 1116992771199516688) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 1026930679425286276) (lf 1135019264605519936) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 13429734148749317144652) (lf 8707691942095406694412) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3482023)) (node (node (lf 1564815) (lf 1116976278525083672) (lf 1564815) (lf 1564815)) (node (lf 15906480269) (lf 107764957872136) (lf 15906480269) (lf 15906480269)) (node (lf 1153058410315186360) (lf 1062958370958917668) (lf 1153058410315186360) (lf 1153058410315186360)) (lf 878304192119652376))) (node (node (node (lf 891803995751956615) (lf 107214866874426) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 1089971177395601554) (lf 102262098051118) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 136354006106264) (lf 11946156082) (lf 136354006106264) (lf 136354006106264)) (node (lf 3178761) (lf 129755526299716) (lf 3178761) (lf 3178761))) (node (node (lf 1946361877) (lf 83565970915344) (lf 1946361877) (lf 1946361877)) (node (lf 9224227824150620029098) (lf 7527109351664846848054) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7047274535) (lf 9932275720) (lf 7047274535) (lf 7047274535)) (lf 3162439)) (node (node (lf 14698111115) (lf 112163608428560) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 1135019269706186828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7584211053) (lf 882786895388770324) (lf 7584211053) (lf 7584211053)) (lf 3359103)) (node (node (lf 303139) (lf 1116976278525181976) (lf 303139) (lf 303139)) (node (lf 5302231057) (lf 860280996711710732) (lf 5302231057) (lf 5302231057)) (node (lf 16846315739) (lf 7453331373773036159014) (lf 16846315739) (lf 16846315739)) (lf 1135014318682636312)))) (node (node (node (node (lf 155655) (lf 10939531310) (lf 155655) (lf 155655)) (node (lf 1908903) (lf 1134990677303361560) (lf 1908903) (lf 1908903)) (node (lf 8929206034056095482002) (lf 972882532805312532) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056887) (lf 127554758180906) (lf 1056887) (lf 1056887))) (node (node (lf 7453250302387237781643) (lf 13423370352) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 65424633258023) (lf 136347495825454) (lf 65424633258023) (lf 65424633258023)) (node (lf 16913219740) (lf 1062972120760156228) (lf 16913219740) (lf 16913219740)) (lf 3522847)) (node (node (lf 10268893319) (lf 85768349646864) (lf 10268893319) (lf 10268893319)) (node (lf 138551150198940) (lf 109963645550650) (lf 138551150198940) (lf 138551150198940)) (node (lf 136904835915977) (lf 909834881834975240) (lf 136904835915977) (lf 136904835915977)) (lf 3359067)) (node (node (lf 12684894365) (lf 117654187327504) (lf 12684894365) (lf 12684894365)) (node (lf 113813212455051) (lf 1135019264605683788) (lf 113813212455051) (lf 113813212455051)) (node (lf 7986798679) (lf 891803990382395428) (lf 7986798679) (lf 7986798679)) (lf 3489947664))) (node (node (node (lf 1335443) (lf 13087014964) (lf 1335443) (lf 1335443)) (node (lf 15906201741) (lf 9297996768450533867548) (lf 15906201741) (lf 15906201741)) (node (lf 119311441748119) (lf 111063492804644) (lf 119311441748119) (lf 119311441748119)) (node (lf 2023663) (lf 103366441533496) (lf 2023663) (lf 2023663))) (node (node (lf 1171471) (lf 1135020368882270286) (lf 1171471) (lf 1171471)) (node (lf 35737953558581) (lf 112155286831156) (lf 35737953558581) (lf 35737953558581)) (node (lf 106994141370981130044981282) (lf 1044946177043005514) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506479)) (node (node (lf 84628054252200188107194376) (lf 113254932578320) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 614467) (lf 927843785336537146) (lf 614467) (lf 614467)) (node (lf 15906726059) (lf 972854491231846412) (lf 15906726059) (lf 15906726059)) (lf 3342691)) (node (node (lf 1319067) (lf 9297861658262689251352) (lf 1319067) (lf 1319067)) (node (lf 5167947789) (lf 138546787516512) (lf 5167947789) (lf 5167947789)) (node (lf 13872528070710259417176) (lf 891813885987192868) (lf 13872528070710259417176) (lf 13872528070710259417176)) (lf 117660831105040))) (node (node (node (lf 13221666949) (lf 1135007172595253302) (lf 13221666949) (lf 13221666949)) (node (lf 63225878454323) (lf 85769423945756) (lf 63225878454323) (lf 63225878454323)) (node (lf 8120967257) (lf 1004410480452206634) (lf 8120967257) (lf 8120967257)) (node (lf 8657838145) (lf 111063291478076) (lf 8657838145) (lf 8657838145))) (node (node (lf 10403094675) (lf 10939662432) (lf 10403094675) (lf 10403094675)) (node (lf 33539064487979) (lf 1135019264605519924) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315726437) (lf 15570821224) (lf 7315726437) (lf 7315726437)) (lf 3350935)) (node (node (lf 1946378251) (lf 102261024309264) (lf 1946378251) (lf 1946378251)) (node (lf 12027664488512300269574) (lf 117654187327552) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16980484331) (lf 8707709956493916209164) (lf 16980484331) (lf 16980484331)) (lf 3424633)) (node (node (lf 2214830097) (lf 819738702581776408) (lf 2214830097) (lf 2214830097)) (node (lf 7449731147) (lf 122609103093768) (lf 7449731147) (lf 7449731147)) (node (lf 1153058409375531192) (lf 14093533220) (lf 1153058409375531192) (lf 1153058409375531192)) (lf 927848735823216664))) (node (node (node (lf 9739988966106397196292) (lf 13423108160) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 31339638579237) (lf 7516717102) (lf 31339638579237) (lf 31339638579237)) (node (lf 12765570287405265141786) (lf 891817741928415288) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326217) (lf 118760812511306) (lf 3326217) (lf 3326217))) (node (node (lf 83417800140907063963435012) (lf 109961363521552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1548349) (lf 100062001102902) (lf 1548349) (lf 1548349)) (node (lf 16577798375) (lf 103358119837704) (lf 16577798375) (lf 16577798375)) (lf 3342663)) (node (node (lf 33537319477269) (lf 13422690320) (lf 33537319477269) (lf 33537319477269)) (node (lf 128106595147973) (lf 117661166862422) (lf 128106595147973) (lf 128106595147973)) (node (lf 7986896947) (lf 9932406804) (lf 7986896947) (lf 7986896947)) (lf 3473791)) (node (node (lf 1368227) (lf 109961364242456) (lf 1368227) (lf 1368227)) (node (lf 7584096333) (lf 1004410478438940684) (lf 7584096333) (lf 7584096333)) (node (lf 16846119099) (lf 8707755006783841157158) (lf 16846119099) (lf 16846119099)) (lf 837759151358033948)))) (node (node (node (node (lf 1106053) (lf 13087146030) (lf 1106053) (lf 1106053)) (node (lf 1400875) (lf 85769423536156) (lf 1400875) (lf 1400875)) (node (lf 5973254165) (lf 9932890132) (lf 5973254165) (lf 5973254165)) (node (lf 974943) (lf 8560136024794692288562) (lf 974943) (lf 974943))) (node (node (lf 81000833945388945089052676) (lf 981896882039767116) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 93696104730989123407855638) (lf 109963377033268) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 778331) (lf 14966882372) (lf 778331) (lf 778331)) (lf 3260709)) (node (node (lf 14429642899) (lf 102258474074128) (lf 14429642899) (lf 14429642899)) (node (lf 516151) (lf 102262098100282) (lf 516151) (lf 516151)) (node (lf 16712016101) (lf 14093533192) (lf 16712016101) (lf 16712016101)) (lf 3490139)) (node (node (lf 12684861581) (lf 119853210615824) (lf 12684861581) (lf 12684861581)) (node (lf 8043708269824413548682) (lf 9150548944137946316878) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16712130791) (lf 11140382756) (lf 16712130791) (lf 16712130791)) (lf 107214597963792))) (node (node (node (lf 872488965) (lf 878304194132918326) (lf 872488965) (lf 872488965)) (node (lf 15906349197) (lf 85769423683612) (lf 15906349197) (lf 15906349197)) (node (lf 9076798002144061571270) (lf 129755190755364) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1958079) (lf 107764488110136) (lf 1958079) (lf 1958079))) (node (node (lf 5301985295) (lf 117658683834454) (lf 5301985295) (lf 5301985295)) (node (lf 66524816023607) (lf 7516717108) (lf 66524816023607) (lf 66524816023607)) (node (lf 1876163) (lf 13556768842) (lf 1876163) (lf 1876163)) (lf 3375413)) (node (node (lf 101715631349909) (lf 7516618768) (lf 101715631349909) (lf 101715631349909)) (node (lf 1728707) (lf 112163608428608) (lf 1728707) (lf 1728707)) (node (lf 16846250155) (lf 6936723446222775697420) (lf 16846250155) (lf 16846250155)) (lf 3309929)) (node (node (lf 1826977) (lf 1116976278525034520) (lf 1826977) (lf 1826977)) (node (lf 130305886871749) (lf 105012755791880) (lf 130305886871749) (lf 130305886871749)) (node (lf 113643749955258445145505848) (lf 12348489764) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 13087014928))) (node (node (node (lf 4764803079) (lf 918836589504331834) (lf 4764803079) (lf 4764803079)) (node (lf 92487031319405306755432466) (lf 102258474123310) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 136903762043081) (lf 11409285162) (lf 136903762043081) (lf 136903762043081)) (node (lf 3187075) (lf 127555966140476) (lf 3187075) (lf 3187075))) (node (node (lf 14161207443) (lf 138549404860512) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665754) (lf 117655261069364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7315693605) (lf 15838576735) (lf 7315693605) (lf 7315693605)) (lf 3506497)) (node (node (lf 3959644171) (lf 112155286831120) (lf 3959644171) (lf 3959644171)) (node (lf 127007486189767) (lf 136347495694400) (lf 127007486189767) (lf 127007486189767)) (node (lf 16980484301) (lf 107761535320076) (lf 16980484301) (lf 16980484301)) (lf 3187075)) (node (node (lf 4362346521) (lf 9297996766251510611992) (lf 4362346521) (lf 4362346521)) (node (lf 131405532717199) (lf 127556167467016) (lf 131405532717199) (lf 131405532717199)) (node (lf 8389615675) (lf 1062977062656868388) (lf 8389615675) (lf 8389615675)) (lf 981891931351760920))) (node (node (node (lf 1188963496839159812) (lf 119857706909760) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 29140480991253) (lf 112157702848558) (lf 29140480991253) (lf 29140480991253)) (node (lf 16846119123) (lf 12348809272) (lf 16846119123) (lf 16846119123)) (node (lf 3326221) (lf 127557442535506) (lf 3326221) (lf 3326221))) (node (node (lf 702645114753925252) (lf 981868287690473488) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33539064504349) (lf 918844287360794678) (lf 33539064504349) (lf 33539064504349)) (node (lf 16040911015) (lf 127550328438792) (lf 16040911015) (lf 16040911015)) (lf 3293515)) (node (node (lf 10478020867438799962132) (lf 963882476215304208) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 118760746303684) (lf 136352864600160) (lf 118760746303684) (lf 118760746303684)) (node (lf 16577880243) (lf 101165002326036) (lf 16577880243) (lf 16577880243)) (lf 89620667195420)) (node (node (lf 1315106069256880132) (lf 918817894384107544) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 1513271053890732108) (lf 1004418175020449804) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 14020102025499227553852) (lf 127554489745446) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 918823944650850332)))) (node (node (node (node (lf 1597573) (lf 107214866432052) (lf 1597573) (lf 1597573)) (node (lf 12550758539) (lf 918820090991247388) (lf 12550758539) (lf 12550758539)) (node (lf 186922882859028) (lf 105015306240036) (lf 186922882859028) (lf 186922882859028)) (node (lf 2105591) (lf 107764085456946) (lf 2105591) (lf 2105591))) (node (node (lf 9887797112474236461060) (lf 1117004868713644108) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 100617327796375) (lf 1116992771199516724) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827031) (lf 972886383981690950) (lf 1827031) (lf 1827031)) (lf 3211559)) (node (node (lf 7896026202252887867526) (lf 7516569616) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11806208975238779568160) (lf 109963645812794) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255283307) (lf 666609713080860684) (lf 8255283307) (lf 8255283307)) (lf 3408225)) (node (node (lf 270351) (lf 138546787385360) (lf 270351) (lf 270351)) (node (lf 1679437) (lf 1117005965339525198) (lf 1679437) (lf 1679437)) (node (lf 16577880247) (lf 1044928579017981988) (lf 16577880247) (lf 16577880247)) (lf 13086752784))) (node (node (node (lf 1409392645) (lf 927848737836482614) (lf 1409392645) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 109961632677916) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 9076798001593970114710) (lf 1826852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8658067569) (lf 127555697705016) (lf 8658067569) (lf 8658067569))) (node (node (lf 1140973581) (lf 1135024766928781398) (lf 1140973581) (lf 1140973581)) (node (lf 66524279119897) (lf 113263120072756) (lf 66524279119897) (lf 66524279119897)) (node (lf 1892515) (lf 14094426194) (lf 1892515) (lf 1892515)) (lf 3522871)) (node (node (lf 828750302635278484) (lf 100059853537296) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 112713432342661) (lf 138551887888448) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930667) (lf 7231925394598193938444) (lf 68727060930667) (lf 68727060930667)) (lf 3244397)) (node (node (lf 1826971) (lf 109961363750936) (lf 1826971) (lf 1826971)) (node (lf 130305886871693) (lf 105014769303560) (lf 130305886871693) (lf 130305886871693)) (node (lf 141303956185305) (lf 909834881834975268) (lf 141303956185305) (lf 141303956185305)) (lf 136352529055760))) (node (node (node (lf 13355835527) (lf 981886984287633466) (lf 13355835527) (lf 13355835527)) (node (lf 133602945163411) (lf 6442876974) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354006221000) (lf 909832140035276850) (lf 136354006221000) (lf 136354006221000)) (node (lf 3252619) (lf 115461874925636) (lf 3252619) (lf 3252619))) (node (node (lf 7748434236364146507923) (lf 138549404860528) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138001394393267) (lf 136347495694388) (lf 138001394393267) (lf 138001394393267)) (node (lf 15906676933) (lf 882782497342062600) (lf 15906676933) (lf 15906676933)) (lf 3195205)) (node (node (lf 12550643867) (lf 6442975248) (lf 12550643867) (lf 12550643867)) (node (lf 127008023109831) (lf 1135043453861691456) (lf 127008023109831) (lf 127008023109831)) (node (lf 7449731119) (lf 127552744914956) (lf 7449731119) (lf 7449731119)) (lf 3416479)) (node (node (lf 6510092321) (lf 963853888912883736) (lf 6510092321) (lf 6510092321)) (node (lf 1071978770998050958) (lf 778248) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16980599027) (lf 6936777503711955402790) (lf 16980599027) (lf 16980599027)) (lf 107212585173016))) (node (node (node (lf 5033517067) (lf 13087146048) (lf 5033517067) (lf 5033517067)) (node (lf 33538661720085) (lf 117654187327534) (lf 33538661720085) (lf 33538661720085)) (node (lf 120410684874907) (lf 12617244732) (lf 120410684874907) (lf 120410684874907)) (node (lf 3424537) (lf 129757942218856) (lf 3424537) (lf 3424537))) (node (node (lf 85772108734596) (lf 1134990677302771728) (lf 85772108734596) (lf 85772108734596)) (node (lf 68723839311925) (lf 7896125297933001785398) (lf 68723839311925) (lf 68723839311925)) (node (lf 9076870068535266164902) (lf 846770192460890120) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3342673)) (node (node (lf 86322065875085) (lf 1117004865827602448) (lf 86322065875085) (lf 86322065875085)) (node (lf 127557845983428) (lf 1135043458961997944) (lf 127557845983428) (lf 127557845983428)) (node (lf 1126035163082014898) (lf 111060607123476) (lf 1126035163082014898) (lf 1126035163082014898)) (lf 13087014947)) (node (node (lf 30239724199943) (lf 927825093638864920) (lf 30239724199943) (lf 30239724199943)) (node (lf 6107619411) (lf 12818939916) (lf 6107619411) (lf 6107619411)) (node (lf 1711438235534458940) (lf 6936804527508742930474) (lf 1711438235534458940) (lf 1711438235534458940)) (lf 981874339434151964))))) (node (node (node (node (node (lf 90117) (lf 1134996726765027356) (lf 90117) (lf 90117)) (node (lf 15503646887) (lf 981868288093667352) (lf 15503646887) (lf 15503646887)) (node (lf 981902380672499858) (lf 860288693830090772) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980484285) (lf 107763548586026) (lf 16980484285) (lf 16980484285))) (node (node (lf 13624270987) (lf 119860190797914) (lf 13624270987) (lf 13624270987)) (node (lf 31339772698647) (lf 7516979246) (lf 31339772698647) (lf 31339772698647)) (node (lf 16980222109) (lf 1004418178778546244) (lf 16980222109) (lf 16980222109)) (lf 3522845)) (node (node (lf 3691175943) (lf 109961631989776) (lf 3691175943) (lf 3691175943)) (node (lf 16980091067) (lf 9150548930943806783542) (lf 16980091067) (lf 16980091067)) (node (lf 1621361843598311524) (lf 882808885621522440) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3359063)) (node (node (lf 88521223348365) (lf 113257214492688) (lf 88521223348365) (lf 88521223348365)) (node (lf 99740291233316286277107722) (lf 9150548943038434689100) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121147447) (lf 828753594659684388) (lf 8121147447) (lf 8121147447)) (lf 89620666875920))) (node (node (node (lf 1204363) (lf 6442876963) (lf 1204363) (lf 1204363)) (node (lf 1400973) (lf 837755299040804892) (lf 1400973) (lf 1400973)) (node (lf 103367511432038939215151126) (lf 107764957872164) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056431) (lf 127555295051826) (lf 2056431) (lf 2056431))) (node (node (lf 112710479093893) (lf 113262784675918) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651826838) (lf 102262098051124) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 827459) (lf 13289119814) (lf 827459) (lf 827459)) (lf 3359023)) (node (node (lf 84628054144109948558278664) (lf 4295393296) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1597507) (lf 918836585008037946) (lf 1597507) (lf 1597507)) (node (lf 16040960235) (lf 882782497342259212) (lf 16040960235) (lf 16040960235)) (lf 3162467)) (node (node (lf 188431) (lf 900805697581842456) (lf 188431) (lf 188431)) (node (lf 42336231399437) (lf 1117010363386036310) (lf 42336231399437) (lf 42336231399437)) (node (lf 2039929) (lf 11945787428) (lf 2039929) (lf 2039929)) (lf 113260637044752))) (node (node (node (lf 4630814725) (lf 100066497790006) (lf 4630814725) (lf 4630814725)) (node (lf 32439284441139) (lf 9298077833243826683932) (lf 32439284441139) (lf 32439284441139)) (node (lf 66526963769431) (lf 11140849702) (lf 66526963769431) (lf 66526963769431)) (node (lf 8658034753) (lf 107764756545596) (lf 8658034753) (lf 8658034753))) (node (node (lf 3422773267) (lf 1117012565295038554) (lf 3422773267) (lf 3422773267)) (node (lf 16711622809) (lf 963882476215304244) (lf 16711622809) (lf 16711622809)) (node (lf 1990819) (lf 14496292952) (lf 1990819) (lf 1990819)) (lf 3506491)) (node (node (lf 972878685320454292) (lf 102258876825616) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 1026932878448541828) (lf 113256140750912) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 13429788193594314408012) (lf 101164465455116) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3539313)) (node (node (lf 8191210140627507527822) (lf 819738699360550936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1062962225558880396) (lf 122608700391432) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153058410315055288) (lf 13288128548) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 89620398735384))) (node (node (node (lf 13745036271623) (lf 1116994973108994106) (lf 13745036271623) (lf 13745036271623)) (node (lf 1089973376418857106) (lf 13422297134) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1794139) (lf 14966734898) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 111063962566726) (lf 3211529) (lf 3211529))) (node (node (lf 3556974613) (lf 83566373568528) (lf 3556974613) (lf 3556974613)) (node (lf 9224227824150620029082) (lf 837769593765707830) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7986798631) (lf 91262015537160) (lf 7986798631) (lf 7986798631)) (lf 3211591)) (node (node (lf 14698373275) (lf 113263120072720) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 113263120220238) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7584194665) (lf 972858889278357524) (lf 7584194665) (lf 7584194665)) (lf 3383707)) (node (node (lf 319523) (lf 1134990677303099416) (lf 319523) (lf 319523)) (node (lf 7584096335) (lf 860285394758287372) (lf 7584096335) (lf 7584096335)) (node (lf 16846315707) (lf 8707709970787567370278) (lf 16846315707) (lf 16846315707)) (lf 89620667072540)))) (node (node (node (node (lf 548871) (lf 6442999854) (lf 548871) (lf 548871)) (node (lf 15637880999) (lf 1116976278525575192) (lf 15637880999) (lf 15637880999)) (node (lf 5973368901) (lf 1044940126843371540) (lf 5973368901) (lf 5973368901)) (node (lf 1007735) (lf 6936804531906789441586) (lf 1007735) (lf 1007735))) (node (node (lf 1155085) (lf 136352864952440) (lf 1155085) (lf 1155085)) (node (lf 65424633258007) (lf 138546787516462) (lf 65424633258007) (lf 65424633258007)) (node (lf 138553096503452) (lf 13153894463) (lf 138553096503452) (lf 138553096503452)) (lf 3178789)) (node (node (lf 12282175639) (lf 85769423388688) (lf 12282175639) (lf 12282175639)) (node (lf 1564735) (lf 918836583665762362) (lf 1564735) (lf 1564735)) (node (lf 16712016103) (lf 972885277557686280) (lf 16712016103) (lf 16712016103)) (lf 3391835)) (node (node (lf 103914386137229) (lf 117655261069328) (lf 103914386137229) (lf 103914386137229)) (node (lf 129207314800843) (lf 1117004865827897420) (lf 129207314800843) (lf 129207314800843)) (node (lf 7986798647) (lf 972868784883023908) (lf 7986798647) (lf 7986798647)) (lf 10939170832))) (node (node (node (lf 1597587) (lf 10939662388) (lf 1597587) (lf 1597587)) (node (lf 1548429) (lf 109961632284700) (lf 1548429) (lf 1548429)) (node (lf 135804250415303) (lf 122609103093796) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023647) (lf 7453367412465659838520) (lf 2023647) (lf 2023647))) (node (node (lf 3154255887) (lf 981902379597906006) (lf 3154255887) (lf 3154255887)) (node (lf 31339772813337) (lf 117653516058676) (lf 31339772813337) (lf 31339772813337)) (node (lf 1892581) (lf 1062960575552520266) (lf 1892581) (lf 1892581)) (lf 3522863)) (node (node (lf 101715094462613) (lf 117653515960336) (lf 101715094462613) (lf 101715094462613)) (node (lf 1614019) (lf 981886979791339578) (lf 1614019) (lf 1614019)) (node (lf 16040943819) (lf 1044912086343516172) (lf 16040943819) (lf 16040943819)) (lf 3178857)) (node (node (lf 1319063) (lf 963853888912736280) (lf 1319063) (lf 1319063)) (node (lf 7315496973) (lf 1135043453861691488) (lf 7315496973) (lf 7315496973)) (node (lf 13872528070710259417144) (lf 972878680487821348) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 119857706909712))) (node (node (node (lf 107762072780933) (lf 1135014320695902262) (lf 107762072780933) (lf 107762072780933)) (node (lf 63225475784723) (lf 1116978477548699676) (lf 63225475784723) (lf 63225475784723)) (node (lf 6510288921) (lf 909832139498405930) (lf 6510288921) (lf 6510288921)) (node (lf 17249050873) (lf 115461338054716) (lf 17249050873) (lf 17249050873))) (node (node (lf 12013707411) (lf 13087146080) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 113256140750900) (lf 32439015923739) (lf 32439015923739)) (node (lf 7047258181) (lf 15570108511) (lf 7047258181) (lf 7047258181)) (lf 3375425)) (node (node (lf 3959660571) (lf 102262098051088) (lf 3959660571) (lf 3959660571)) (node (lf 12027736546106338197510) (lf 1117010363385823296) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726093) (lf 103363488743436) (lf 15906726093) (lf 15906726093)) (lf 3449251)) (node (node (lf 4362346525) (lf 9150404799263056248856) (lf 4362346525) (lf 4362346525)) (node (lf 7449731143) (lf 115461539381256) (lf 7449731143) (lf 7449731143)) (node (lf 2056315) (lf 1044953867785797668) (lf 2056315) (lf 2056315)) (lf 963859940656201752))) (node (node (node (lf 1188959098322862084) (lf 112161125400640) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339638579221) (lf 13422559278) (lf 31339638579221) (lf 31339638579221)) (node (lf 12765696389844703002650) (lf 909832140437930040) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3178765) (lf 127556905664586) (lf 3178765) (lf 3178765))) (node (node (lf 86321931657363) (lf 918817891967762448) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738222026805) (lf 100063074844726) (lf 35738222026805) (lf 35738222026805)) (node (lf 15638257863) (lf 107756703219720) (lf 15638257863) (lf 15638257863)) (lf 3162443)) (node (node (lf 33537050976269) (lf 136352864600080) (lf 33537050976269) (lf 33537050976269)) (node (lf 128107668906183) (lf 1117010368754810966) (lf 128107668906183) (lf 128107668906183)) (node (lf 8255332403) (lf 91269397528596) (lf 8255332403) (lf 8255332403)) (lf 3506559)) (node (node (lf 1400995) (lf 1117002668952191000) (lf 1400995) (lf 1400995)) (node (lf 6510190609) (lf 891817738975625228) (lf 6510190609) (lf 6510190609)) (node (lf 9298289549712696230074) (lf 108862791794726) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 878304192388087836)))) (node (node (node (node (lf 1138821) (lf 138551552344110) (lf 1138821) (lf 1138821)) (node (lf 32438747488267) (lf 837755296490618908) (lf 32438747488267) (lf 32438747488267)) (node (lf 186922882973764) (lf 14966489108) (lf 186922882973764) (lf 186922882973764)) (node (lf 909407) (lf 8707709977384637136946) (lf 909407) (lf 909407))) (node (node (lf 9887797105876965343236) (lf 112161125564492) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407757334) (lf 918834384642424884) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 778327) (lf 909835989198389318) (lf 778327) (lf 778327)) (lf 3309861)) (node (node (lf 12282159239) (lf 4295344144) (lf 12282159239) (lf 12282159239)) (node (lf 516143) (lf 1116994970222854202) (lf 516143) (lf 516143)) (node (lf 15638241481) (lf 14496235528) (lf 15638241481) (lf 15638241481)) (lf 3539291)) (node (node (lf 6936696433977169445004) (lf 119854284357648) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8634004080183119200394) (lf 113257214640206) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16712130775) (lf 828755793682972708) (lf 16712130775) (lf 16712130775)) (lf 102265520603152))) (node (node (node (lf 1409359877) (lf 100066497396790) (lf 1409359877) (lf 1409359877)) (node (lf 129754989936780) (lf 1116978477548437532) (lf 129754989936780) (lf 129754989936780)) (node (lf 8191327264458147414166) (lf 129757338239012) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 9445859000902036996286) (lf 108863999754296) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13892706443) (lf 117660831318102) (lf 13892706443) (lf 13892706443)) (node (lf 66524279136281) (lf 136347495432244) (lf 66524279136281) (lf 66524279136281)) (node (lf 1876131) (lf 14966931530) (lf 1876131) (lf 1876131)) (lf 3424565)) (node (node (lf 119307817394325) (lf 136347495333904) (lf 119307817394325) (lf 119307817394325)) (node (lf 1613893) (lf 13422559296) (lf 1613893) (lf 1613893)) (node (lf 15772246187) (lf 8707610877302113878028) (lf 15772246187) (lf 15772246187)) (lf 3342697)) (node (node (lf 1269911) (lf 819738698689445912) (lf 1269911) (lf 1269911)) (node (lf 112713566560397) (lf 105013292728328) (lf 112713566560397) (lf 112713566560397)) (node (lf 13872528070709319761976) (lf 972880879511109668) (lf 13872528070709319761976) (lf 13872528070709319761976)) (lf 10939662352))) (node (node (node (lf 2617434119) (lf 918841538850160698) (lf 2617434119) (lf 2617434119)) (node (lf 92487031319406406267060242) (lf 4295393326) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311441666201) (lf 14966669354) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195139) (lf 8707755023276515573828) (lf 3195139) (lf 3195139))) (node (node (lf 12013756563) (lf 138551552344160) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 119853210615860) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6778560549) (lf 15839518828) (lf 6778560549) (lf 6778560549)) (lf 3522881)) (node (node (lf 6107389979) (lf 113254932676624) (lf 6107389979) (lf 6107389979)) (node (lf 113812943986823) (lf 138546787385408) (lf 113812943986823) (lf 113812943986823)) (node (lf 1135037413930598604) (lf 111060070252556) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3219847)) (node (node (lf 6509830169) (lf 109961363849240) (lf 6509830169) (lf 6509830169)) (node (lf 131405532684431) (lf 129755190755336) (lf 131405532684431) (lf 131405532684431)) (node (lf 8255332443) (lf 15570108452) (lf 8255332443) (lf 8255332443)) (lf 89620398997528))) (node (node (node (lf 2885787659) (lf 10939531328) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286629) (lf 1117004865827602478) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698569883) (lf 14966784056) (lf 14698569883) (lf 14698569883)) (node (lf 3490065) (lf 129756465823826) (lf 3490065) (lf 3490065))) (node (node (lf 85772108734610) (lf 83569326358544) (lf 85772108734610) (lf 85772108734610)) (node (lf 68723570860085) (lf 109963377377334) (lf 68723570860085) (lf 68723570860085)) (node (lf 16577781959) (lf 129749620129800) (lf 16577781959) (lf 16577781959)) (lf 3178833)) (node (node (lf 10478020867438799962124) (lf 981896874993221648) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 127556839325892) (lf 138551887888480) (lf 127556839325892) (lf 127556839325892)) (node (lf 16846315731) (lf 103364025614356) (lf 16846315731) (lf 16846315731)) (lf 100066497421366)) (node (node (lf 10773348927598900822020) (lf 9150503878454858579992) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1513262256589733904) (lf 1044940126306500620) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 1711438235534573628) (lf 129753513033766) (lf 1711438235534573628) (lf 1711438235534573628)) (lf 918841536836894748)))) (node (node (node (node (lf 1138823) (lf 10939269172) (lf 1138823) (lf 1138823)) (node (lf 15772115115) (lf 85768349843484) (lf 15772115115) (lf 15772115115)) (node (lf 1761367) (lf 105015708942372) (lf 1761367) (lf 1761367)) (node (lf 2105583) (lf 108863597101106) (lf 2105583) (lf 2105583))) (node (node (lf 10537246859) (lf 1135019269370642508) (lf 10537246859) (lf 10537246859)) (node (lf 135801968418983) (lf 102258876825652) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827023) (lf 1044943978019749958) (lf 1827023) (lf 1827023)) (lf 3309863)) (node (node (lf 1253401) (lf 136347495284752) (lf 1253401) (lf 1253401)) (node (lf 11806492703664705601592) (lf 109963645943866) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7315742795) (lf 81373255860236) (lf 7315742795) (lf 7315742795)) (lf 3440993)) (node (node (lf 221207) (lf 136347495825424) (lf 221207) (lf 221207)) (node (lf 5167996997) (lf 1135020364117442638) (lf 5167996997) (lf 5167996997)) (node (lf 16577781975) (lf 1062942977795899428) (lf 16577781975) (lf 16577781975)) (lf 13423108112))) (node (node (node (lf 2483134469) (lf 981884785264377910) (lf 2483134469) (lf 2483134469)) (node (lf 11142328850567594852366) (lf 1117002669220626460) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1777753) (lf 846767995786592294) (lf 1777753) (lf 1777753)) (node (lf 8658067553) (lf 129754720993336) (lf 8658067553) (lf 8658067553))) (node (node (lf 1140957193) (lf 119857706958938) (lf 1140957193) (lf 1140957193)) (node (lf 66524816023577) (lf 117661166649396) (lf 66524816023577) (lf 66524816023577)) (node (lf 1990891) (lf 14093639762) (lf 1990891) (lf 1990891)) (lf 3359035)) (node (node (lf 972865490711134356) (lf 109963377033232) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1026932878649893058) (lf 112156629106752) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 68727060930661) (lf 97865930522636) (lf 68727060930661) (lf 68727060930661)) (lf 3309933)) (node (node (lf 1237135) (lf 918817891967991832) (lf 1237135) (lf 1237135)) (node (lf 15906480325) (lf 105015306240008) (lf 15906480325) (lf 15906480325)) (node (lf 141303956054201) (lf 1044942872669356068) (lf 141303956054201) (lf 141303956054201)) (lf 138549404860432))) (node (node (node (lf 11208417415) (lf 102265520914490) (lf 11208417415) (lf 11208417415)) (node (lf 133603213598867) (lf 7516618798) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311374549144) (lf 1062954527366152242) (lf 119311374549144) (lf 119311374549144)) (node (lf 3293443) (lf 118760409858116) (lf 3293443) (lf 3293443))) (node (node (lf 1220629) (lf 138551552344176) (lf 1220629) (lf 1220629)) (node (lf 138001394393259) (lf 138546787385396) (lf 138001394393259) (lf 138001394393259)) (node (lf 129757943210180) (lf 9395339272) (lf 129757943210180) (lf 129757943210180)) (lf 3227973)) (node (node (lf 14698127515) (lf 7516717072) (lf 14698127515) (lf 14698127515)) (node (lf 118211393151111) (lf 112163608592460) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943823) (lf 129751768203276) (lf 16040943823) (lf 16040943823)) (lf 3441021)) (node (node (lf 10805813401) (lf 981868287690801176) (lf 10805813401) (lf 10805813401)) (node (lf 1071978770998018190) (lf 1826824) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16980599019) (lf 97867675353126) (lf 16980599019) (lf 16980599019)) (lf 1116982327987077144))) (node (node (node (lf 9597722763) (lf 136350381572160) (lf 9597722763) (lf 9597722763)) (node (lf 11363464596172608782356) (lf 117655261069358) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9224371956382669815962) (lf 14966816828) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3490073)) (node (node (lf 1237015) (lf 85764994203664) (lf 1237015) (lf 1237015)) (node (lf 68723839311901) (lf 918834385984782390) (lf 68723839311901) (lf 68723839311901)) (node (lf 1908841) (lf 882798990016725000) (lf 1908841) (lf 1908841)) (lf 3375445)) (node (node (lf 103914386186389) (lf 1135019264605519888) (lf 103914386186389) (lf 103914386186389)) (node (lf 1663051) (lf 927853679867445324) (lf 1663051) (lf 1663051)) (node (lf 2023543) (lf 115458653700116) (lf 2023543) (lf 2023543)) (lf 10939531331)) (node (node (lf 56628540203047) (lf 9298086838244058185752) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361377491) (lf 9396019212) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980599021) (lf 101166478721066) (lf 16980599021) (lf 16980599021)) (lf 89620667432988))))) (node (node (node (node (node (lf 548869) (lf 1135014318951071772) (lf 548869) (lf 548869)) (node (lf 1035927981061849222) (lf 83570400690200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1089988771729391762) (lf 1004410478975811604) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1153060609606910140) (lf 111062083518506) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 11476885643) (lf 13423108192) (lf 11476885643) (lf 11476885643)) (node (lf 65424767508519) (lf 136347495694382) (lf 65424767508519) (lf 65424767508519)) (node (lf 16913219788) (lf 1044942878508122180) (lf 16913219788) (lf 16913219788)) (lf 3359007)) (node (node (lf 5838921751) (lf 918820090991050768) (lf 5838921751) (lf 5838921751)) (node (lf 139100906021021) (lf 1116992771199860790) (lf 139100906021021) (lf 139100906021021)) (node (lf 1621361844068098150) (lf 1044938474622779400) (lf 1621361844068098150) (lf 1621361844068098150)) (lf 3408215)) (node (node (lf 10805813397) (lf 1117005965339246608) (lf 10805813397) (lf 10805813397)) (node (lf 120410416455883) (lf 112157703012428) (lf 120410416455883) (lf 120410416455883)) (node (lf 7986896983) (lf 846767993437601828) (lf 7986896983) (lf 7986896983)) (lf 107212852920336))) (node (node (node (lf 1335435) (lf 10939531316) (lf 1335435) (lf 1335435)) (node (lf 1941675) (lf 837755300114546716) (lf 1941675) (lf 1941675)) (node (lf 103367511432038939215052822) (lf 122608700391460) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2056415) (lf 129754318340146) (lf 2056415) (lf 2056415))) (node (node (lf 13758603405) (lf 113260637323342) (lf 13758603405) (lf 13758603405)) (node (lf 9076653868811560468630) (lf 1135009369000722484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 876647) (lf 13288333382) (lf 876647) (lf 876647)) (lf 3440943)) (node (node (lf 84628054252200188107210772) (lf 13422198800) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 565315) (lf 9298077849736501100602) (lf 565315) (lf 565315)) (node (lf 16846266603) (lf 891789696731217932) (lf 16846266603) (lf 16846266603)) (lf 3195235)) (node (node (lf 778263) (lf 702645111196188696) (lf 778263) (lf 778263)) (node (lf 59928551710733) (lf 9298276023513268551766) (lf 59928551710733) (lf 59928551710733)) (node (lf 66528440295513) (lf 846777889042399268) (lf 66528440295513) (lf 66528440295513)) (lf 113262784528400))) (node (node (node (lf 10000375941) (lf 107214598438966) (lf 10000375941) (lf 10000375941)) (node (lf 30240126951443) (lf 927827291588378652) (lf 30240126951443) (lf 30240126951443)) (node (lf 53332287348761) (lf 14966636582) (lf 53332287348761) (lf 53332287348761)) (node (lf 8657969249) (lf 7969885255928744820796) (lf 8657969249) (lf 8657969249))) (node (node (lf 5570453523) (lf 1135026963804553306) (lf 5570453523) (lf 5570453523)) (node (lf 136351858475160) (lf 112156629106740) (lf 136351858475160) (lf 136351858475160)) (node (lf 8929278100447367282850) (lf 14967046232) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3522875)) (node (node (lf 1269787) (lf 109963645501456) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 113257214492736) (lf 1630279) (lf 1630279)) (node (lf 13429788191944845590604) (lf 7231970430594467725324) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3252619)) (node (node (lf 1318945) (lf 900819991233216536) (lf 1318945) (lf 1318945)) (node (lf 1695823) (lf 108864469516296) (lf 1695823) (lf 1695823)) (node (lf 1121531562716496056) (lf 1062960569982205988) (lf 1121531562716496056) (lf 1121531562716496056)) (lf 918823944382414872))) (node (node (node (lf 13745036271621) (lf 1135009371618508858) (lf 13745036271621) (lf 13745036271621)) (node (lf 8929061901273685835922) (lf 112155286831150) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 67626072694859) (lf 846777891391242296) (lf 67626072694859) (lf 67626072694859)) (node (lf 3227913) (lf 115462009143366) (lf 3227913) (lf 3227913))) (node (node (lf 1946329093) (lf 819738698689216528) (lf 1946329093) (lf 1946329093)) (node (lf 9224227824150619963546) (lf 109963377115190) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6912794663) (lf 93461307228168) (lf 6912794663) (lf 6912794663)) (lf 3227975)) (node (node (lf 8043618171440365453450) (lf 119860189937680) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 8486466157489704943750) (lf 113263120351310) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323242088) (lf 1044916484390027284) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3408255)) (node (node (lf 352291) (lf 963880281621315608) (lf 352291) (lf 352291)) (node (lf 6510206993) (lf 860288693293219852) (lf 6510206993) (lf 6510206993)) (node (lf 16846250203) (lf 103365233573926) (lf 16846250203) (lf 16846250203)) (lf 819744752848519196)))) (node (node (node (node (lf 155659) (lf 13087014958) (lf 155659) (lf 155659)) (node (lf 1908921) (lf 1134990677303492632) (lf 1908921) (lf 1908921)) (node (lf 5973368853) (lf 1062954525352886292) (lf 5973368853) (lf 5973368853)) (node (lf 1007727) (lf 101167015591986) (lf 1007727) (lf 1007727))) (node (node (lf 15944059559941) (lf 138551888470140) (lf 15944059559941) (lf 15944059559941)) (node (lf 65424633159703) (lf 837769590141796404) (lf 65424633159703) (lf 65424633159703)) (node (lf 16913105052) (lf 13154902084) (lf 16913105052) (lf 16913105052)) (lf 3195173)) (node (node (lf 14429659287) (lf 1134992876326060048) (lf 14429659287) (lf 14429659287)) (node (lf 532543) (lf 981886979388473402) (lf 532543) (lf 532543)) (node (lf 15638257865) (lf 13153894408) (lf 15638257865) (lf 15638257865)) (lf 3440987)) (node (node (lf 10537312397) (lf 1117010363385823248) (lf 10537312397) (lf 10537312397)) (node (lf 120410416439435) (lf 1135019264605814860) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986667575) (lf 1044926379994693668) (lf 7986667575) (lf 7986667575)) (lf 4496719888))) (node (node (node (lf 7158066364012550996100) (lf 138549404860468) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1941693) (lf 918820090991345692) (lf 1941693) (lf 1941693)) (node (lf 119311441649815) (lf 118760074313764) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023615) (lf 7969876246530466807864) (lf 2023615) (lf 2023615))) (node (node (lf 3154239499) (lf 117658683703382) (lf 3154239499) (lf 3154239499)) (node (lf 66524279136309) (lf 119852807749684) (lf 66524279136309) (lf 66524279136309)) (node (lf 1925349) (lf 1062972121162809418) (lf 1925349) (lf 1925349)) (lf 3162419)) (node (node (lf 119307280507029) (lf 119852807651344) (lf 119307280507029) (lf 119307280507029)) (node (lf 1630403) (lf 1135009369001033786) (lf 1630403) (lf 1630403)) (node (lf 16040943787) (lf 1062926485121433612) (lf 16040943787) (lf 16040943787)) (lf 3211625)) (node (node (lf 1319055) (lf 83569326538776) (lf 1319055) (lf 1319055)) (node (lf 59928551661581) (lf 1135043453861691504) (lf 59928551661581) (lf 59928551661581)) (node (lf 13872528070710259286072) (lf 1044936275599491108) (lf 13872528070710259286072) (lf 13872528070710259286072)) (lf 119859854393360))) (node (node (node (lf 1105927) (lf 102265520652346) (lf 1105927) (lf 1105927)) (node (lf 32439284424723) (lf 1134992876326617116) (lf 32439284424723) (lf 32439284424723)) (node (lf 8120901657) (lf 1044940128319766570) (lf 8120901657) (lf 8120901657)) (node (lf 17249042680) (lf 118759872987196) (lf 17249042680) (lf 17249042680))) (node (node (lf 14161191059) (lf 136350381572192) (lf 14161191059) (lf 14161191059)) (node (lf 67623924949035) (lf 113257214492724) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258149) (lf 15571083368) (lf 7047258149) (lf 7047258149)) (lf 3408193)) (node (node (lf 6107144219) (lf 1116994970222805008) (lf 6107144219) (lf 6107144219)) (node (lf 12027736550504384708614) (lf 119853210615872) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16980484325) (lf 7453367388276404027404) (lf 16980484325) (lf 16980484325)) (lf 3506553)) (node (node (lf 6509830173) (lf 9297978751853001097240) (lf 6509830173) (lf 6509830173)) (node (lf 131405532717255) (lf 122609640030216) (lf 131405532717255) (lf 131405532717255)) (node (lf 8389615731) (lf 1062968266563715108) (lf 8389615731) (lf 8389615731)) (lf 963877532842246168))) (node (node (node (lf 1188963496369373188) (lf 112163272884288) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 33538661834789) (lf 13422690350) (lf 33538661834789) (lf 33538661834789)) (node (lf 12765696389844702937114) (lf 1044940129259290680) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3244301) (lf 129755928952906) (lf 3244301) (lf 3244301))) (node (node (lf 86321931657349) (lf 927825091356721168) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738222026781) (lf 1116992771199598646) (lf 35738222026781) (lf 35738222026781)) (node (lf 15638257831) (lf 111055640756232) (lf 15638257831) (lf 15638257831)) (lf 3195211)) (node (node (lf 85835946946058649289785356) (lf 138551887888400) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 128107668906181) (lf 119860190117978) (lf 128107668906181) (lf 128107668906181)) (node (lf 7718199347) (lf 93468420816916) (lf 7718199347) (lf 7718199347)) (lf 3539327)) (node (node (lf 1466531) (lf 7896125281440327368728) (lf 1466531) (lf 1466531)) (node (lf 7583932433) (lf 1004411577950584844) (lf 7583932433) (lf 7583932433)) (node (lf 2072701) (lf 115459861659686) (lf 2072701) (lf 2072701)) (lf 89620667170844)))) (node (node (node (node (lf 1204357) (lf 100066497314868) (lf 1204357) (lf 1204357)) (node (lf 58827831894059) (lf 85766202359836) (lf 58827831894059) (lf 58827831894059)) (node (lf 186922882973716) (lf 105014769303588) (lf 186922882973716) (lf 186922882973716)) (node (lf 115457138689183988937637950) (lf 103366038880306) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 9887797112474236461066) (lf 112163273048140) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 101717107957911) (lf 100062001020980) (lf 101717107957911) (lf 101717107957911)) (node (lf 778319) (lf 1004413780866187334) (lf 778319) (lf 778319)) (lf 3326245)) (node (node (lf 14429642887) (lf 13422149648) (lf 14429642887) (lf 14429642887)) (node (lf 1564859) (lf 1135009369000771642) (lf 1564859) (lf 1564859)) (node (lf 16712016073) (lf 15570108424) (lf 16712016073) (lf 16712016073)) (lf 3318163)) (node (node (lf 270363) (lf 7516979216) (lf 270363) (lf 270363)) (node (lf 8634058123378647646346) (lf 1117005965339394126) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130743) (lf 846770192460890148) (lf 16712130743) (lf 16712130743)) (lf 107214866432016))) (node (node (node (lf 2483101701) (lf 109963377926198) (lf 2483101701) (lf 2483101701)) (node (lf 25841409253391) (lf 1134992876326354972) (lf 25841409253391) (lf 25841409253391)) (node (lf 9076798002144061571222) (lf 1564708) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105473) (lf 115461069619256) (lf 2105473) (lf 2105473))) (node (node (lf 13892706439) (lf 1117010366271782998) (lf 13892706439) (lf 13892706439)) (node (lf 35737953542169) (lf 138546787123252) (lf 35737953542169) (lf 35737953542169)) (node (lf 1925351) (lf 1062972121699680338) (lf 1925351) (lf 1925351)) (lf 3359031)) (node (node (lf 119309428007061) (lf 138546787024912) (lf 119309428007061) (lf 119309428007061)) (node (lf 11953940561512599404548) (lf 13422690368) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9224444023324234301610) (lf 91268860657676) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178861)) (node (node (lf 1269903) (lf 837753097467363352) (lf 1269903) (lf 1269903)) (node (lf 15906480331) (lf 12818087944) (lf 15906480331) (lf 15906480331)) (node (lf 136905775456473) (lf 1044938474622779428) (lf 136905775456473) (lf 136905775456473)) (lf 13087146000))) (node (node (node (lf 4765048839) (lf 963872585778118714) (lf 4765048839) (lf 4765048839)) (node (lf 102816619585683) (lf 13422198830) (lf 102816619585683) (lf 102816619585683)) (node (lf 136903762043033) (lf 846774592856358962) (lf 136903762043033) (lf 136903762043033)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847))) (node (node (lf 14161240211) (lf 136350381572208) (lf 14161240211) (lf 14161240211)) (node (lf 103916399648939) (lf 119854284357684) (lf 103916399648939) (lf 103916399648939)) (node (lf 15906709733) (lf 666609712007053320) (lf 15906709733) (lf 15906709733)) (lf 3547567)) (node (node (lf 10537361555) (lf 117653516058640) (lf 10537361555) (lf 10537361555)) (node (lf 127008023060679) (lf 136347495825472) (lf 127008023060679) (lf 127008023060679)) (node (lf 1957999) (lf 115458116829196) (lf 1957999) (lf 1957999)) (lf 3375485)) (node (node (lf 4362346513) (lf 918817891968090136) (lf 4362346513) (lf 4362346513)) (node (lf 1071978770998051014) (lf 129757338238984) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8255266907) (lf 15838576676) (lf 8255266907) (lf 8255266907)) (lf 107212585041944))) (node (node (node (lf 5033271307) (lf 13087014976) (lf 5033271307) (lf 5033271307)) (node (lf 33538930286613) (lf 113256140750894) (lf 33538930286613) (lf 33538930286613)) (node (lf 16846119115) (lf 1044940129527726140) (lf 16846119115) (lf 16846119115)) (node (lf 3293461) (lf 127557845188696) (lf 3293461) (lf 3293461))) (node (node (lf 83572884127876) (lf 83570400100368) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723570860061) (lf 109963377508406) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 294920) (lf 16577781927) (lf 16577781927)) (lf 3211601)) (node (node (lf 10478020865789331144716) (lf 112156629106704) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1044953874296258756) (lf 136352864600176) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16846315699) (lf 107762072190996) (lf 16846315699) (lf 16846315699)) (lf 10939293760)) (node (node (lf 10773348927598900822020) (lf 7896134288639582126104) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1513271052682756112) (lf 1062954524816015372) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 14020102025499227553852) (lf 6936777505910978658346) (lf 14020102025499227553852) (lf 14020102025499227553852)) (lf 963859940924637212)))) (node (node (node (node (lf 1204359) (lf 112163272884276) (lf 1204359) (lf 1204359)) (node (lf 15771984011) (lf 85769423585308) (lf 15771984011) (lf 15771984011)) (node (lf 48934106587207) (lf 105015977410596) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105567) (lf 111062620389426) (lf 2105567) (lf 2105567))) (node (node (lf 112710479093899) (lf 963883583041880142) (lf 112710479093899) (lf 112710479093899)) (node (lf 7010591510958326464662) (lf 109963645501492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12987084341976450662432) (lf 1062958376529264710) (lf 12987084341976450662432) (lf 12987084341976450662432)) (lf 3326247)) (node (node (lf 31337759285257) (lf 138546786975760) (lf 31337759285257) (lf 31337759285257)) (node (lf 96718788228421268288241696) (lf 1117002671233892410) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7315742763) (lf 747674506507878412) (lf 7315742763) (lf 7315742763)) (lf 3490145)) (node (node (lf 221199) (lf 138546787516432) (lf 221199) (lf 221199)) (node (lf 7315497035) (lf 117655261151318) (lf 7315497035) (lf 7315497035)) (node (lf 16577781943) (lf 11408850980) (lf 16577781943) (lf 16577781943)) (lf 13423370256))) (node (node (node (lf 4630618117) (lf 981891933365026870) (lf 4630618117) (lf 4630618117)) (node (lf 11142328850567594819598) (lf 1135017067730141212) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 6510288983) (lf 1004413778718703654) (lf 6510288983) (lf 6510288983)) (node (lf 8658067521) (lf 7453367414664683094076) (lf 8658067521) (lf 8658067521))) (node (node (lf 10035172900632860393480) (lf 119859854442586) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12416639129) (lf 13422559284) (lf 12416639129) (lf 12416639129)) (node (lf 1925315) (lf 14966997074) (lf 1925315) (lf 1925315)) (lf 3391803)) (node (node (lf 7969822190145161576596) (lf 963870381587218448) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 918844288368394372) (lf 112157702848576) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 68727060930637) (lf 7231952416195958210572) (lf 68727060930637) (lf 68727060930637)) (lf 3342701)) (node (node (lf 1564823) (lf 83569326587928) (lf 1564823) (lf 1564823)) (node (lf 13758931085) (lf 105015708942344) (lf 13758931085) (lf 13758931085)) (node (lf 136904835801273) (lf 1062957271447273508) (lf 136904835801273) (lf 136904835801273)) (lf 819744752580083736))) (node (node (node (lf 13355901063) (lf 107214866743354) (lf 13355901063) (lf 13355901063)) (node (lf 837769598262853778) (lf 100062001020974) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354006220952) (lf 1062972119552196658) (lf 136354006220952) (lf 136354006220952)) (node (lf 3318163) (lf 8707908145663846449220) (lf 3318163) (lf 3318163))) (node (node (lf 1946329107) (lf 1135043456478969976) (lf 1946329107) (lf 1946329107)) (node (lf 102816351084699) (lf 136347495825460) (lf 102816351084699) (lf 102816351084699)) (node (lf 1892455) (lf 81366276538376) (lf 1892455) (lf 1892455)) (lf 3293509)) (node (node (lf 12550627475) (lf 136347495432208) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 112163608723532) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040911055) (lf 747678904554389524) (lf 16040911055) (lf 16040911055)) (lf 3506557)) (node (node (lf 10805805208) (lf 83569326686232) (lf 10805805208) (lf 10805805208)) (node (lf 6510207053) (lf 860268902083624972) (lf 6510207053) (lf 6510207053)) (node (lf 16980599003) (lf 6936804525309719674918) (lf 16980599003) (lf 16980599003)) (lf 1116999920173121560))) (node (node (node (lf 10403029131) (lf 138549404860480) (lf 10403029131) (lf 10403029131)) (node (lf 11363464596172608667668) (lf 1117010363385823278) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 16980336845) (lf 891820491177246788) (lf 16980336845) (lf 16980336845)) (lf 3375389)) (node (node (lf 3691192343) (lf 85765396856848) (lf 3691192343) (lf 3691192343)) (node (lf 68723570810909) (lf 9150503894947532996662) (lf 68723570810909) (lf 68723570810909)) (node (lf 66528037642343) (lf 846774590507466760) (lf 66528037642343) (lf 66528037642343)) (lf 3391829)) (node (node (lf 10537361557) (lf 963883575726948368) (lf 10537361557) (lf 10537361557)) (node (lf 99740291233317385855918146) (lf 927853680941187148) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8121147507) (lf 118757188632596) (lf 8121147507) (lf 8121147507)) (lf 10939662403)) (node (node (lf 10847144907794593103878) (lf 963853889584152600) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 133605092909203) (lf 14966423564) (lf 133605092909203) (lf 133605092909203)) (node (lf 16980598973) (lf 7453331375972059414570) (lf 16980598973) (lf 16980598973)) (lf 107212853477404))))) (node (node (node (node (node (lf 90119) (lf 6442827811) (lf 90119) (lf 90119)) (node (lf 1515687) (lf 1116976278525444120) (lf 1515687) (lf 1515687)) (node (lf 1089990970752647314) (lf 909832138022010900) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056891) (lf 118758665027626) (lf 1056891) (lf 1056891))) (node (node (lf 13624500363) (lf 13423370336) (lf 13624500363) (lf 13624500363)) (node (lf 30239992635415) (lf 138546787385390) (lf 30239992635415) (lf 30239992635415)) (node (lf 14631403676) (lf 1062957277017636932) (lf 14631403676) (lf 14631403676)) (lf 3490079)) (node (node (lf 10268893331) (lf 927827290380009488) (lf 10268893331) (lf 10268893331)) (node (lf 16980091037) (lf 1116992771199991862) (lf 16980091037) (lf 16980091037)) (node (lf 1621361844068098148) (lf 12616957960) (lf 1621361844068098148) (lf 1621361844068098148)) (lf 3424599)) (node (node (lf 10805813389) (lf 1135020364117164048) (lf 10805813389) (lf 10805813389)) (node (lf 129206509478091) (lf 1117004865827766348) (lf 129206509478091) (lf 129206509478091)) (node (lf 7986896951) (lf 882796790993436708) (lf 7986896951) (lf 7986896951)) (lf 10939121680))) (node (node (node (lf 1597579) (lf 6442999860) (lf 1597579) (lf 1597579)) (node (lf 12684976269) (lf 9150422815860589019164) (lf 12684976269) (lf 12684976269)) (node (lf 119311441748167) (lf 108864469516324) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056383) (lf 7231970454783723536440) (lf 2056383) (lf 2056383))) (node (node (lf 918820095354028164) (lf 113262784806990) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 1515577) (lf 13422297140) (lf 1515577) (lf 1515577)) (node (lf 843843) (lf 14966898758) (lf 843843) (lf 843843)) (lf 3457327)) (node (node (lf 84628054252196339615170568) (lf 112155286732816) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 581699) (lf 927843784262795322) (lf 581699) (lf 581699)) (node (lf 15906726091) (lf 909804095509135372) (lf 15906726091) (lf 15906726091)) (lf 3309923)) (node (node (lf 86441664369572614215221262) (lf 702645112269930520) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 7315497029) (lf 136347495825504) (lf 7315497029) (lf 7315497029)) (node (lf 66527500640313) (lf 882806686598234148) (lf 66527500640313) (lf 66527500640313)) (lf 117658683621392))) (node (node (node (lf 13221601413) (lf 1116992774085738550) (lf 13221601413) (lf 13221601413)) (node (lf 63225610018867) (lf 927827292662120476) (lf 63225610018867) (lf 63225610018867)) (node (lf 66526426882073) (lf 882810541734133802) (lf 66526426882073) (lf 66526426882073)) (node (lf 8657969217) (lf 7969903270327254335548) (lf 8657969217) (lf 8657969217))) (node (node (lf 10134659219) (lf 1135026965952036954) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 112157702848564) (lf 1531963) (lf 1531963)) (node (lf 1876069) (lf 1062977068226936936) (lf 1876069) (lf 1876069)) (lf 3277117)) (node (node (lf 1946378259) (lf 963872580610506768) (lf 1946378259) (lf 1946378259)) (node (lf 12027736550504854511682) (lf 1135020364117164096) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 13429788193594314358860) (lf 8560136003903971360780) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3375481)) (node (node (lf 2214830105) (lf 819738701508034584) (lf 2214830105) (lf 2214830105)) (node (lf 5302214727) (lf 111063492804616) (lf 5302214727) (lf 5302214727)) (node (lf 9445854497302006923448) (lf 13556596772) (lf 9445854497302006923448) (lf 9445854497302006923448)) (lf 918841536568459288))) (node (node (node (lf 9739988966106397196292) (lf 1135014320964337722) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 33538930286643) (lf 6442975278) (lf 33538930286643) (lf 33538930286643)) (node (lf 12765696389844703002698) (lf 882810542673657912) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293449) (lf 115462277578826) (lf 3293449) (lf 3293449))) (node (node (lf 3557007381) (lf 83567178874896) (lf 3557007381) (lf 3557007381)) (node (lf 9224227823600260169882) (lf 918834384642506806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040927463) (lf 101158828146696) (lf 16040927463) (lf 16040927463)) (lf 3293511)) (node (node (lf 1286173) (lf 13422559248) (lf 1286173) (lf 1286173)) (node (lf 119310502125765) (lf 117661166731350) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990771) (lf 1062930883167944724) (lf 1990771) (lf 1990771)) (lf 3441023)) (node (node (lf 417827) (lf 109961364111384) (lf 417827) (lf 417827)) (node (lf 7583948817) (lf 882810539720867852) (lf 7583948817) (lf 7583948817)) (node (lf 16846250171) (lf 107763280150566) (lf 16846250171) (lf 16846250171)) (lf 878301993364799516)))) (node (node (node (node (lf 77978150488493595035746308) (lf 10939662382) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15570763942) (lf 85768349794332) (lf 15570763942) (lf 15570763942)) (node (lf 5570600981) (lf 12819005460) (lf 5570600981) (lf 5570600981)) (node (lf 974959) (lf 7305757427780161077298) (lf 974959) (lf 974959))) (node (node (lf 42333143965709) (lf 963882483530252364) (lf 42333143965709) (lf 42333143965709)) (node (lf 93696104730989123407855654) (lf 100059853537332) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 794719) (lf 13154115652) (lf 794719) (lf 794719)) (lf 3227941)) (node (node (lf 12282159251) (lf 3490037776) (lf 12282159251) (lf 12282159251)) (node (lf 516155) (lf 102261024358458) (lf 516155) (lf 516155)) (node (lf 136904835899593) (lf 13556596744) (lf 136904835899593) (lf 136904835899593)) (lf 3473755)) (node (node (lf 12684861589) (lf 1135024762163740688) (lf 12684861589) (lf 12684861589)) (node (lf 8634058124478226456770) (lf 963883576398102606) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16712130803) (lf 1062940778772611108) (lf 16712130803) (lf 16712130803)) (lf 100066497314832))) (node (node (node (lf 1089541) (lf 837769597188259894) (lf 1089541) (lf 1089541)) (node (lf 1941645) (lf 85768349941788) (lf 1941645) (lf 1941645)) (node (lf 135804116066455) (lf 127556167467044) (lf 135804116066455) (lf 135804116066455)) (node (lf 1958111) (lf 8707746009480191049784) (lf 1958111) (lf 1958111))) (node (node (lf 3154239495) (lf 117660831187030) (lf 3154239495) (lf 3154239495)) (node (lf 35737953558553) (lf 6442975284) (lf 35737953558553) (lf 35737953558553)) (node (lf 1990885) (lf 13556596799) (lf 1990885) (lf 1990885)) (lf 3195187)) (node (node (lf 119309428007063) (lf 6442876944) (lf 119309428007063) (lf 119309428007063)) (node (lf 1663171) (lf 9298276008120105762874) (lf 1663171) (lf 1663171)) (node (lf 16846250187) (lf 9395535884) (lf 16846250187) (lf 16846250187)) (lf 3228009)) (node (node (lf 1564833) (lf 83570400280600) (lf 1564833) (lf 1564833)) (node (lf 13758980293) (lf 127556167467103) (lf 13758980293) (lf 13758980293)) (node (lf 13872496543862660726840) (lf 1062950674377408548) (lf 13872496543862660726840) (lf 13872496543862660726840)) (lf 10939531280))) (node (node (node (lf 2617319431) (lf 109964250529850) (lf 2617319431) (lf 2617319431)) (node (lf 63225878470707) (lf 9298275991627431346204) (lf 63225878470707) (lf 63225878470707)) (node (lf 66526963769369) (lf 12819185706) (lf 66526963769369) (lf 66526963769369)) (node (lf 3162371) (lf 8707908141265799938108) (lf 3162371) (lf 3162371))) (node (node (lf 12013723795) (lf 136352529055840) (lf 12013723795) (lf 12013723795)) (node (lf 67623924883483) (lf 117654187327540) (lf 67623924883483) (lf 67623924883483)) (node (lf 7315693637) (lf 15839256684) (lf 7315693637) (lf 7315693637)) (lf 3440961)) (node (node (lf 3959644179) (lf 13422297104) (lf 3959644179) (lf 3959644179)) (node (lf 118211393167559) (lf 7516979264) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676941) (lf 7969876222341210996748) (lf 15906676941) (lf 15906676941)) (lf 3539321)) (node (node (lf 2214797329) (lf 837753097870065688) (lf 2214797329) (lf 2214797329)) (node (lf 113813078204559) (lf 118760074313736) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389615707) (lf 14496235556) (lf 8389615707) (lf 8389615707)) (lf 981874339165716504))) (node (node (node (lf 1188963496839159814) (lf 117658683621440) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 33538661834773) (lf 112156629106734) (lf 33538661834773) (lf 33538661834773)) (node (lf 14698569931) (lf 1062954527768805432) (lf 14698569931) (lf 14698569931)) (node (lf 3293453) (lf 118761349382226) (lf 3293453) (lf 3293453))) (node (node (lf 702645114753925252) (lf 963853888912556048) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723839311931) (lf 1135007169977516086) (lf 68723839311931) (lf 68723839311931)) (node (lf 16040911047) (lf 118753161674760) (lf 16040911047) (lf 16040911047)) (lf 3244363)) (node (node (lf 10477894764999764770828) (lf 927853678659469328) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1044953874296258756) (lf 13422690400) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16577880275) (lf 97866467393556) (lf 16577880275) (lf 16577880275)) (lf 10939293712)) (node (node (lf 1315079680977813508) (lf 918817893310365720) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 7584096273) (lf 909832137485139980) (lf 7584096273) (lf 7584096273)) (node (lf 1711438235534573676) (lf 118758396592166) (lf 1711438235534573676) (lf 1711438235534573676)) (lf 109962102800412)))) (node (node (node (node (lf 1335429) (lf 102265520603188) (lf 1335429) (lf 1335429)) (node (lf 10994736881380117200906) (lf 109961632186396) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 186922480205844) (lf 122606955348004) (lf 186922480205844) (lf 186922480205844)) (node (lf 2105595) (lf 8707746006181656166450) (lf 2105595) (lf 2105595))) (node (node (lf 9887797112474035109892) (lf 112161125695564) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 135802102669491) (lf 100063074762804) (lf 135802102669491) (lf 135802102669491)) (node (lf 1827035) (lf 945864786217418822) (lf 1827035) (lf 1827035)) (lf 3162407)) (node (node (lf 14429905047) (lf 6442827792) (lf 14429905047) (lf 14429905047)) (node (lf 1564855) (lf 918844287629230138) (lf 1564855) (lf 1564855)) (node (lf 1117020816129425608) (lf 15838576648) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3375457)) (node (node (lf 270359) (lf 136347495694352) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 1135020364117311566) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880279) (lf 909820588183601188) (lf 16577880279) (lf 16577880279)) (lf 10939269136))) (node (node (node (lf 4630585349) (lf 918834390481076278) (lf 4630585349) (lf 4630585349)) (node (lf 61026049810471) (lf 109961632546844) (lf 61026049810471) (lf 61026049810471)) (node (lf 9076798002144061472918) (lf 778276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8658067577) (lf 118759604551736) (lf 8658067577) (lf 8658067577))) (node (node (lf 113259295359110) (lf 1135024764781297750) (lf 113259295359110) (lf 113259295359110)) (node (lf 66524816023605) (lf 112163608428596) (lf 66524816023605) (lf 66524816023605)) (node (lf 1990887) (lf 14093533247) (lf 1990887) (lf 1990887)) (lf 3424567)) (node (node (lf 119309428072601) (lf 837769590141796368) (lf 119309428072601) (lf 119309428072601)) (node (lf 125907840344261) (lf 136352864600128) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941613) (lf 6936777489418304241676) (lf 1941613) (lf 1941613)) (lf 3195245)) (node (node (lf 1564827) (lf 83567179104280) (lf 1564827) (lf 1564827)) (node (lf 13758980237) (lf 14965571592) (lf 13758980237) (lf 13758980237)) (node (lf 136905775325369) (lf 12616957988) (lf 136905775325369) (lf 136905775325369)) (lf 136350381572112))) (node (node (node (lf 11208351879) (lf 963877535123947578) (lf 11208351879) (lf 11208351879)) (node (lf 133603213631667) (lf 112155286732846) (lf 133603213631667) (lf 133603213631667)) (node (lf 136903761928345) (lf 882810542271004722) (lf 136903761928345) (lf 136903761928345)) (node (lf 3227907) (lf 111063828348996) (lf 3227907) (lf 3227907))) (node (node (lf 14161436819) (lf 136352529055856) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648923) (lf 7516979252) (lf 103916399648923) (lf 103916399648923)) (node (lf 15638241477) (lf 76968229961736) (lf 15638241477) (lf 15638241477)) (lf 3178821)) (node (node (lf 10537361547) (lf 119852807749648) (lf 10537361547) (lf 10537361547)) (node (lf 118210990497927) (lf 138546787516480) (lf 118210990497927) (lf 118210990497927)) (node (lf 7584210991) (lf 118756651761676) (lf 7584210991) (lf 7584210991)) (lf 3391869)) (node (node (lf 6509830161) (lf 927825091357048856) (lf 6509830161) (lf 6509830161)) (node (lf 999912930287337614) (lf 1564680) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8255135803) (lf 93469628776486) (lf 8255135803) (lf 8255135803)) (lf 89620399128600))) (node (node (node (lf 2885902347) (lf 10939662400) (lf 2885902347) (lf 2885902347)) (node (lf 31339638464533) (lf 113257214492718) (lf 31339638464533) (lf 31339638464533)) (node (lf 14698504347) (lf 12819333180) (lf 14698504347) (lf 14698504347)) (node (lf 3326229) (lf 129756868477016) (lf 3326229) (lf 3326229))) (node (node (lf 85771907383428) (lf 1116976278524854288) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738221977629) (lf 1117002670965456950) (lf 35738221977629) (lf 35738221977629)) (node (lf 15503777959) (lf 846767993437601800) (lf 15503777959) (lf 15503777959)) (lf 3293521)) (node (node (lf 10478020867438799912972) (lf 112157702848528) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127557845983430) (lf 138551887888496) (lf 127557845983430) (lf 127557845983430)) (node (lf 16309182643) (lf 108861583835156) (lf 16309182643) (lf 16309182643)) (lf 112161125400643)) (node (node (lf 1368103) (lf 927825092565123096) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1062972117002059788) (lf 1728595) (lf 1728595)) (node (lf 1711436586065690684) (lf 97867943788586) (lf 1711436586065690684) (lf 1711436586065690684)) (lf 963877533110681628)))) (node (node (node (node (lf 1335431) (lf 117658683621428) (lf 1335431) (lf 1335431)) (node (lf 1053944578863022218) (lf 1134992876326256668) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 103367511432038939215151174) (lf 103360468844580) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2105535) (lf 115460666966066) (lf 2105535) (lf 2105535))) (node (node (lf 13758472331) (lf 981897981551394894) (lf 13758472331) (lf 13758472331)) (node (lf 9076653869361651925158) (lf 918836583665713204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 843877) (lf 1062972120894373958) (lf 843877) (lf 843877)) (lf 3162411)) (node (node (lf 48929945329673) (lf 100059182432272) (lf 48929945329673) (lf 48929945329673)) (node (lf 11806492703664705601568) (lf 1135017069743407162) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8255266891) (lf 765688905285795852) (lf 8255266891) (lf 8255266891)) (lf 3514795)) (node (node (lf 516123) (lf 6862891440528599253016) (lf 516123) (lf 516123)) (node (lf 5167996941) (lf 1117010363385905238) (lf 5167996941) (lf 5167996941)) (node (lf 16577650871) (lf 846774590507466788) (lf 16577650871) (lf 16577650871)) (lf 112161125400592))) (node (node (node (lf 2483200005) (lf 100066497658934) (lf 2483200005) (lf 2483200005)) (node (lf 91277957943849737030778894) (lf 918820092333621276) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8120901719) (lf 1062972118746890278) (lf 8120901719) (lf 8120901719)) (node (lf 8658034801) (lf 7969876248729490063420) (lf 8658034801) (lf 8658034801))) (node (node (lf 1204243) (lf 119857707090010) (lf 1204243) (lf 1204243)) (node (lf 16711622839) (lf 13422690356) (lf 16711622839) (lf 16711622839)) (node (lf 1925283) (lf 1044953873624399960) (lf 1925283) (lf 1925283)) (lf 3440955)) (node (node (lf 972878684850667668) (lf 100062001020944) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 8412634141899923931268) (lf 1117004865827602496) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 110016824881924623630630988) (lf 7453313345080875483148) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3285391)) (node (node (lf 1826967) (lf 83570400329752) (lf 1826967) (lf 1826967)) (node (lf 130305886822541) (lf 105015977410568) (lf 130305886822541) (lf 130305886822541)) (node (lf 1153058410315186392) (lf 13153894436) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 878301993096364056))) (node (node (node (lf 13356032135) (lf 102265521045562) (lf 13356032135) (lf 13356032135)) (node (lf 1089973376620322978) (lf 102261024309294) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1117012018962432152) (lf 12819251250) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3350935) (lf 127556503011396) (lf 3350935) (lf 3350935))) (node (node (lf 29139004497941) (lf 702645106632753168) (lf 29139004497941) (lf 29139004497941)) (node (lf 7010609527555859234970) (lf 138546787516468) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7047274567) (lf 882786895388639240) (lf 7047274567) (lf 7047274567)) (lf 3342661)) (node (node (lf 14698111123) (lf 138546787123216) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 1117004871196672076) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407344877774) (lf 765693303332306964) (lf 131407344877774) (lf 131407344877774)) (lf 3539325)) (node (node (lf 1335331) (lf 83570400428056) (lf 1335331) (lf 1335331)) (node (lf 7583948877) (lf 105012755988492) (lf 7583948877) (lf 7583948877)) (node (lf 16980598971) (lf 7231970444888118886438) (lf 16980598971) (lf 16980598971)) (lf 1134996726496591896))) (node (node (node (lf 13624254603) (lf 113263121031246) (lf 13624254603) (lf 13624254603)) (node (lf 1499191) (lf 119853210615854) (lf 1499191) (lf 1499191)) (node (lf 14698520733) (lf 1004411581708681284) (lf 14698520733) (lf 14698520733)) (lf 3391773)) (node (node (lf 5838675991) (lf 837755296490422288) (lf 5838675991) (lf 5838675991)) (node (lf 11658900734477227950108) (lf 7896134305132256542774) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 66528037642341) (lf 11945787400) (lf 66528037642341) (lf 66528037642341)) (lf 3424597)) (node (node (lf 10537361549) (lf 981897974504865808) (lf 10537361549) (lf 10537361549)) (node (lf 99739700883462732043010058) (lf 963882476886474828) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147495) (lf 127553281785876) (lf 8121147495) (lf 8121147495)) (lf 89620398407696)) (node (node (lf 10847144912192639614982) (lf 963853890657894424) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 133605361344659) (lf 105013292859412) (lf 133605361344659) (lf 133605361344659)) (node (lf 17249050861) (lf 103365502009386) (lf 17249050861) (lf 17249050861)) (lf 89620667564060))))))
set_option maxRecDepth 524288 in
private def p25367 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1096249842486ff0ca41bf438386520e0a1bec32906f91276247849c8e5b0cac3964f5183b23d427a2c3151e893ae61958eb89e1f12647874f2d83d63cb2790c3151e413c9e1988f269dc719247714f0b8a423c2a779c32f1de510262bb84089dcf0cbc7734ecb89a23b2a75bc1ed1d6d3b861878ee09dd30cbc7744edb864e3b6a75dc0471d753b7e1958ede8b730cac2dc434189ae0d0273ec32f1cf90cfe195833e86770cac19d4397865e0e5a1c8c32f07210e3e197838e93c307b44f043d789360f5a1eac49b07a90f6e24d83da853f0c5c14f42a3862e0a8a152c31705491006198840085cf0c5417342e1862a0b8216fc31505bd08160f4820495db07ac576425d83da0972130c1ed04c1100e198840286c70cb41b14439893210e221bc499086d10d624c8434853b0c5c14e42a1862e0a82132c1ed04c9097e0f6825e84c707b4131421f83d6087a1b2c32d06c90d86196836086bb0cb41ae435f865a0d7a1c9c32f07250e561978394880f0cc42034431893210c2219c499086511ee24b847a9d270cbc7494f53865a3d4a740c4991d013b760f68edc8dd70c5c3754f59831e03ca7abc1250e3619e63a586788d6f1d2c35b4f5582b2064a396c4d90e593d4e02f84f706c93d46247864909393bc61f48ef09ddb192422580e11e763bb47a64f4f85da3cc2202c33108093d360e582ed029605c27a5c64109263d1c1fc87090e161d8c3ac87170e0a3c140cb84229e9319042248f3b039a1c840b886838daa1a0a798c1d91e613d1e0a985d707f211aa7a2c5df05c13d0e2268449087e27f27a0c31702160a7279fc48f0c823c142d48f3d8e361d263a587489e77123c0e6849c9e7335d472d840d1cb110162bb84049e6f055c04d81929bdb35ac6f6840f1bcd3cd66098cbd081e3242799cd731c96103c721440581ae1012798c48f0c921274772831e9e5f05341fc84689e5b0cbc29984c49d73011c75c42e3862a0b8a795c1a9036604e21a1c3af06853ca60d881bf02713c9e066840689eb126422e44f189ea13c43194f2583b604e2791c331019a1012790c5df05c53c7e19884049e3b01b478dc7310ccf1c543334e559caa0f1c72b465f815608f22b4c4e30ad20a2425481ff0cbe1ca2172c31505c93c6618a85df05c93c5e31b85f29e2b132c2814ab383ca01cc10b4a99888e11145b849c1939626ce4d989c1151e0aec54c49c1855e0acc55949b3939627044d982b1136d3c4e31086170b8d3c4631c85f29e1f043421a46a1865214843508f0a9e1b06a40d9813a9e17079403c82168dbb1c5436e4f09835206cc0a046758e2a19d233bc6c90ced17ae25a84b70bd53c1e07381709e0b112424e4f038aae0c4c055823a9e0318f418e4179814a026c0bc805700593bfe19283a7099e0cd277ec0731d9d3bee2ec864b0c651ab63a886ac828736fc2688e60827f04fc0d581428813035c204429186220a4277cc037066a01a477bc6630db13b8e1868ee29deb00dc19a4259805a043c12c82a09de701fc1c84ef187de0f8c4b74eef8d961a8e3b186a29ddb1c6433fc7590cfd3bae08681408bb3176c2ec84c49dd301fc1c94ee780fe0e52772c6d10e3b1c7c38e4ee383b20c82770c5d702a60b4276fc049067d3b762bb80d704c13b362548ecd0a8907ce26681f29db7139402a834c9db307c476bc06b1dab1a34331c7530cc5172608d806c8b8b172430c85c49da71ce43474ed1867a14fa32cc68f0cb219b4767c031075602ec0494ecd8e6a1d443914ecb83c200ec0fa4ec98a361502763c51d0a813b1619a85450db71b6c39cc7450e713b0e2b185008cbb1b7432e8ec18d2607c2375c59f022e0a82328c6eb0ca21a2c0f84ebf8dd61d4436b4ebd8ac6150275dc4c1095e3ae61de83429d6f15d42f482629d03167c08b84348de31bac3a8866a8b73011c19f40f98cf61c7c3a640f381f200540794005873a00122dac5b50b7218ca2a3c32f0de1150e2a384a10a851bc6299808707250d06195836d06810cf62528500818f032406381c283070cac19e417982f2060c04d81c3018e07a4053802d02f2060c740469d80ba00b2002c00500061bc21ecc49b07b1197e32f869c8dcf1a6c38a86e69d6b1d443754eb386560d0a370c6510dc13ac628e851b1b2d1a7e3a8869e9d5f008c07b4ead8dc61bb2755c10d03853aa600280011d4f137c1a5472d87760d0a32ac6550e591b8e32a86e28de3146c1c046af86560d0234cc6990ea61aba350c3810de21a82752c5450dd61d4439a4ea38ea61a62750c0cb01ed1bc632e86f08d2f1d4434b4e9f819a03da74ec111022a00b2087c113021e00b274dc109020e00b274cc497070a0f6218fc30d063d2bb6040821e93c3032c13049cb9396278415c82ad138527864e58aed055627824e5c2b705520ad44e54a018896112421e8a009d2f27cc5c3844517053a560ed810b02813a4e0ab815b07293a4630f861d02fa06140e141f183c207c2747c1e9096e095c1024e899d0e3a246db82691c293a1e743826704e6368a746c3f9111d3a2e30f861702b20b8a744ce291d0f36c41368e0c92c32d6c1f789609d0b2dbc1f589689d07015c740c05b038539fe15e810b027d39f60238e7c99ab011407b40398072335401880351a31335601c8cdd0076335201cc033007200fc66b4e7d87660d0a73dc1d90639) (q (ReplayFast.packedGroup 6 0x2fbc5d88bdf17c20c9c0f382710182014403c81f320b7003c3495059862e415e27b805f040941562938ee6a0a7006c05350518d161a4c3478eb50cde1ce41c0809307ce15027d3cfa702e1413e090806ca09b135c7ad434789be0d1a825c46f1dcd412605d806aa08f0db419d504586da410e26b833aa0830c5418b80d70aee099281fc5270aa540f626b903b808e3aca1a0c049068140e61df833e8d571aac3b24aa585da2a9281bc073012d2ace28e8ab2a06b063466a4a1f87d20fb44974a13942a284c1778a1ea06702ec49250318b460b12817c4d9205b0eec19d502b89be01441a65021837a06bc810836d0281408626b81bd035e4082814c4eb06c5409e0de81af0281409606680f4a0472a444dc82af154d408635780490271403e223900ea03f0be438f4fd9861e17443924b65835a06d47ec4b0996122a9c1778a9c96130bcc17c8b0896c71ad4365496396ca258c5b183e712cd258e1f783e312c52d964b48b6507ca2dba80ec3fd08713e662ba8f98851f160c12182ad051d17d62e885f4a03700fc0f75019821a04ea80bc06d1daa07d234ec1c301a21a7280ac4fb06e53dfe31d8f7ea0270c0c78c50118b1a0414149500f81fe160421146bd8d7a1d82806c2b301fa160c149500b9cf2169c71d4a9993ce2a645b35009889227aa803c117087140168028b6b089e2792802c443088a27aa801c5810b5940060aa81929fff113c74b40d181aa03440e14ffd8b9e3c427fdc1d105f218f415a831c97330c540ac81c2972b0564172499b88963cc24c2c985174e266c1f28b98930b26141f783e7172926164cb83e313093fe60ab8f6981663da27e6c1051f993fde1f78b709feb3f4c7444ff3809203d27d1c3051f453d7e0ec8f5e9fe30f741f589629fdb3fb44cb899b07d225e27f7c1591e413fa67f484831fdb3fb41f583ef17153fb65d383ed170d3fa67f489969fd70aa44a04fe993360fa424189789fcf04d41074fe583aa3c0c32386a30d960c827f1c14d1e0d3f8602781fe9fbf037c0e381709fbb188475b82a09fb70a742cc82629fb302940c94fd784863b827eac24305a11ae608286b89fa7032c12e4fd1822e10da7e7c10d086d3dfe7bf849c8d73124c187858d04860a4435c87649f9b16341484fcb8d0605ca7e4c13501e53f1e02784e11d893f16086876c9f8705342354fc1812619c436f4fbf8caa1b627dec44b1ea13eee023872c9f73179c10d82e49f370c547cd4fb79e0a12727dac6790d9e0c827d9c35307ad3ec62e582e49f5f1c1c38d4fad84220b927d5c70b0e313ea618f81731f4f1a04368446d8d4211b27d2c15502ae00b27d1c1591e313e86338873c9f3f087c1194f9d8b2e18ca7cdc5e305c63e662b886329f2f140c7cac6550d1914c6298821e9f27179c1724f7385f63dca755c4991d553e4631e8f8f863e3e362fa8f8b8e7e1b3256ec0ed01d600b256cc6710d1124ce56e893315b11cde32a873692670fbc4994f89808e060a7c3c6950dbd3e160dd81389f07043c1514f818bd211ea7bfc7190e7e17ca7bec10b05413dee02280a68d071a0c3af4f79835a06ec09d4f7782160a8a7bac4d906753dce31e831e9ee313dc1b14f6f829a173c2364f6d8d921d727b5c4d11d963b4c2a24f69871202227b3c34f07ad3d961a783db0c5210da7b1c1cb1ec3191c18f4f5f8c920c7a3a1c6d30e8519ee33d86d09ebb05342e78f4b87f211aa7a3c5cf08d53cfe39f87609e5f06ec0a04f058e7e1c62343c3350dba1a1a780c3c3070a122277cc0ff02493bd639287169d8b003c3434ea7834e1ca273dc369086d1db61a784368ed718ec24e476981ae15dc13147678022007407b4179808a05e212cc31704b11d8e1928ec48eb316047a5475788923cfa2b4c1e30ad11d4e1928ef88ea300d476c474b89223cba3a2c6411e091d062488f468d4301e43504343865e0d0a32fc3130cbd1c7e1868f008e2b0c9477a4711864e3a9a0f9c1e103e507be0f081ee86430c34190423b862608ea10bc1e5042d0d1e1938346869b0c9c1a6429386220a4a0ffc1e303fd07f60f181fc847b0c4c11e4239862608e21c0c32907010a3e188828e847f0c4c11f41f583c207d2129c1e704a509460f382508dab0c3473d431d861a0c7218dc30d06350c661868318866b0c9419a4349864e0d221a5c327069511a6248846888db124423644678922119a342c6d50d091b4e36a86d28d8b1b5436246b98daa1ae2355c6d50d55069e38f81a68e031c7c38046818e3e1a02364c71f0e2119ce38f86728cf71c7c33d46958d921a52338c6c90ce119a63648668801f1c5400746f78e2a1bda337c7150cdd1a9e3a086a68dff1d2c37f46b38e961aca383c74b0e0d1cfe3ac87568e171d6438546fd8eb21bf235ec7590d791c963b187248cb71d8c32d47098ec61c22381c7630e051aee3b186ba8d6b1d8c35a46c78e7e1b1a377c7450ddd19b63a2866c8deb1d4c37a47238ea21c8a327c7510c9d18563b486148ecb1db430a47618eca1852394c76b0c291c9e3b386148e4b1d8430a44a98e4a12a2391c72309511a2639484a88d0f1c9c25441a78d0e069a342c689034d196e34281a6801f196c00746578cae003a329c653001d193e327800e9eb7012475942d1861e0b42169c30f05a511ae248846a883f124c20f44238926108a210c4930841) (ReplayFast.packedGroup 6 0x196464283b119520f1c03a83808cb31c4401a804d07320cd21a6cac317e62f441a68ca900ea196438884d1182b00d40f8434d95861c445f984d117a200d41a68c4d03e201cc32c4bd78cde3b3a594c51d0a3631341a68ca88e231c446164005878e00147568ea88e23328c3888001158601346209059062a18c40e08c2f184e2f5c6118c97076630541ed8c29044e158c1e380a5183a2ca45a282ed148d328e388804d185a2f5c6644c2d8e222f7c0188bb497cf30b401b803117cd30b65e0803d17611c460268c2d0e22328c664cc23077e30c2651c711185a2b0c0268399188241646178c2718460ecc6514cbf89be1402388c711186201341cc8ac3185e310482c8c27197e305464cc51d193132fe5618c2f18824164613804d07320d34651cc290a36326626484df0ac6140439b85408e231c441128c148e2330b4561804d0732310482c8c2f184e308c5ef83b100e630a41e3852107021bb4371871100a22ed264bc39907660efc6148c310a360f1c03c871118b73ab41c04c4b80221aba616cac3185e132c02683991882416419a86d90caa1b7c33486d70dc2309c5da8bff80a2137c5ff4bdd9daa406a5d9c03f17ba2eca026cc41041201325ebc04317ad079e25d821e809b01340f38c19983213342658c22983332142698c2e83cf01340f38c40980f12d42a940f981f204925ebc0371769079e61a81e70cba41646518c0717ae3064616804303ea1a4c333811b18122f42616c31713820b146364c198c3e18b410385c0981301440364bd789be010c5eb805103ea1a2c349868d0dc21b7432a834b066a0f7c2804c07990a2f0426f8317006a01440fa86930d1a199c32a806d0a06046c2d189c1058a319a32ec65d18691a2608d90308cbb197413682710d112eee008801d01e91a2618a8c77181e063c30183088cbb197462f41e783ce323432e8c1918b6010c0f88c2d1775197618a831709bb097c12e84b7003a08120f3c1e7190a30bc663804317a213745f983ad0cba1c5226ec04309ba32a41d087150dbe1a5410381f504d231b226ed0591936014402183170d1207c4008868b040a1b8426e468980fe416464d80510086081c0f88c6d0d26199c036811d014e063460544dd896a137477483c506950926039809283cf301c6048bc117a609245e3834d03ce14745dc41e784922f1c0f385670ada1a225e5c6550a011a260218317179607c434986dd066a0eb46258bb083cf010c1928c9903ce1a22124c043064a32640f383a10a36325c1248689979e1a2264cd05909be2f1264bc3a1008607d4570c6930dba0cd2124c315062e09241238ae098132ed4603d059180e31f46138c09193931a632e83349813010c60481f0980f41646038c2318620dcc2b183a716b9312e237807f080e0e5400e84b5040930b601b8c098d261b7477f4c0789be014401a8c0183e21a2c349868d0dc2199c32a8bff8e2201ac5f0c3e70a012f3e34a81f0964300d426f8051062e1984345872b00da07cc281811b0572168c1628c6e869b0c540dbc533010e087a026cc4120b20c5418b81b70956131c25684af09ae1364102804d0036007410f826517ae328c6648c5f186a333c627832709be079c01a851d03e21a2c3708723069a15b420d8f1f19710cfe1ce8540836f31040db833f0c5a41640de843b086e0c5c7598011002a01241028bb3096e3c7c2068bca93db2f845bf8fff13d92b0e1048c40867f06dc6208317179e2b0c276836d040a004419f4ac3988206f40d78b21036e310462582070c3e18b45e88bbd0b8241645e281c10c620f6c18a831713963acc5da8011002600bc023820503e62ec425a868b0726087c75a8bc717720f1c03a85b98a420e020dbcc4b18822b0c0db85b897bb00d40198bfe92df005475945b9a0b206f418a86310382187c0d783170c5a0f6c6008edf0b720cfc09d8011002600540178205096a12dc276821f072609945ee8c07040e171c5f0896f1931300682c905e97c3106c74b8443088e27ba0dbcc4120b218c40e0831707b606dc7598011002608144b9c4b5072506de6209059038218c419d83db06da2b0c20d8c4b0c4e0c540db83171d6600440098015005e01240238205096a12dc10f82651e3e2f8423d8c0712de325c05d83f912e52b0e6208ac3037a06bc590ceb300922be6103813895872b0c6258c4120b20c5431881c1062e3acc19d8011002600540178049008e0db410283db096a12dc1c9821f04ca2f846038af908a2081c4e081c10c620f6c634896f81760f1c4b74af9817625c2561cc41062e2b0c276820500223aca561cc4b0c5a310482c81bd086e2be44f68ac3197e326426f8051069a1ba434a8eb3185a00bc02481f301c63022561cc4115f20c5418b8ac31d66004400a8205096e099257cc1bd035e3d6c09d4ac3862e312c3168c4120b206f421b8af9062a2c844f6811f1d66012460082431585312e6258c40a0c313347cb81f2a0bf08241bb505d888e113c4c44c59931a23dc222899697c73b540f84bdd862a087c5f98bdd17d62f8c5d88bdf17c209c4028839303e60f1434586e10e21312e82c83150c62070418b83db1d660cec0088013002a00bc0248047040a12d425b850d043e0e4c1328be1073e301e6038c9318962f1c6148c59064e0794039805104e2030482d901a97c32fcc5ee8beb17c6))) (q (q (ReplayFast.packedGroup 6 0x405a594c4d9008e40e2590c0470d5d1cee092867b06390e0e1c18ebd0e75241e484890707c6242a39dcb2916420e0c6669007182e14742648c670e7619bc77e8bb697ab3efc78a4b2998662c866668c3d164200ec5ea8c3f16523212656c02301dd314e02787509643314c28e803b199a13345904c538706401c6294c3d9d7a0e0a2e4c0cb01dd0e961e3904a8707304c83385c9187a0e9428d8cad199a13247698ec30bda151439d866f18be02ec1c14ec39826419c2e48ccd099232b461e8075074a125c2448167012e19c439e833e987b32b466685c9099230ac0f88ccd0d1a195461e8bcd89923b0a1c1c4c909322f245e680750a36158c19f87350e763ad43378c030706317c1f283f9173932b601d8031176d17262e4803117a9172666685c90dbe1a5483445c997aa32b4666906b186630fc03a832903c2133432781f1017e1a4c33385c900924194644506b8d1641a22e4cc3f0b9203d2834cc85186530fe24c849b00a2013c64f8f53187d3b0624b8ec0a0cf419c6094bcf899a2f3a833d041199a30e4266803b20ce1a4c36e8c9120ca32ca833c03b190941961d18334a0c7076432483211dca3d42754c1b10372125c7545049809e00c419a86df0cd2412264ac13509e930f624c849b09c2137c61e8f531929417e24c849b188a3d4c653505d807607c282cc0cb04c541562d487490e4d25f605d83c712f9412e02a84e5069525fe023872d20951bbe3778c0292fb126424b849b12fa0fe44bf505181fe074c222863b1eae1272825c6250c3a125c1de8485090e06443025041877640c626c8f5a9d53121c75481929de70edc779501b85ce0c22803c49709363ffe0438533072d3af61da8ebc87230ebc1c84fa98bda12221c8c49709360e441c78013095a3aca7c7c0cb01e93e2e312861d1eb6063c26c8604812301a40488f718cda199278dc0930cda195a35ec5d70d7a3f5a774c64706353b7e7c585f29db32f8c0384ed38932125c767c0cd0805102619884089d83180c0c784889d7b125c24d8ead8a4e0e3a754c4970c061212752c63b0bf13a5e2f4816305c9336617d82f5139d333e31e85cf1f1d332602f8f709973123c3a28f3d0b5932a615e82a299473efc2804c9d9d1e098262cd05d18b1326e03a851b20a1325e2758360992719bc7604b219642319a643c671206d321626681f098fb149c1c94c6f8a660e52635c4c917823e540f84c6787563af262fc075074a024a62bc137025e070a627c48502b61232626c485188f1234620c15b08f530b60038ece867f146c2b1833e980701d428d8c029853137c028834a984f13847f04c0d89be140a601c3a507012ebe1d68334953b167c80343a180ea146c1d28ea50701094601d803519b10316062826d04a20e840fa49b59d461a32363c4d3008607d2356c643063a1a463a785ac87431ab4345416982d208ac5fc432587422fd2185c1cb1f51078e269804303e105a663b8bf9186a0ee40b483b918ae09b40028315062e088c62382c9151a0a04633822f041a321c0f18c8485ff047c036416998be05a41118c4e82d309b42698043000a0c5418b82c903ea2a3434586930d221a3414086750d8e19540b48c03041a08bc6058c0d03c7158c551416985921a7c7858315062e2a340028a5105120a1c140823503f20c940f180c10c9e01dc0b48c6b045e0edc63783a7153d05a62088315062e2a340028a5103f62a6c1858169058a26d42d181d101c20bfc31e83210da22a7428181a70a2a2eba0b4c11b058603a4499816918291d3e369874e98470edc8254c158c8616b4607c74f0da60c82600c0cd206907f634b81fc95c312dc25785168e23013c08e80668cb31964002465d809e01b21dcc315062e3f4c1dc8c0e8cb307dc10743bf802a008c05343b9991a41042078cb8869b0ee482a404d9da61502002c711069a13340028c0103e21a3432a8bc10cb2013457083b3077e19745e94c018cb2013457083b3077e0014388834d099a0e646209059193a324c2b1851b17d71504590cbcf0e792b8657080050e220d3426681f10d1a19545908bc189be3b0a590c711000a0d342668c4103e21a4c337866715c241645e28beb1d9e02ec003806a95c32c840028711069a1334620905917ea32745708bd296531a4c3339048964319641dd804c95c3014405d8ed8958701ac78d85008cbb0d3438884cd1882416464e8b211956137c02883c70dc20d2a32cc0050cb22f041a68c4120b231f426f8711099a01446004659800a1c441a684cd03e21c441a684cd009a19461cc8ae0800b1c44021803b006a2ec45e0804d077e1c4401a803b00860d340268c4120b22f045d88bc517a60ecc0028bc6869b2b0c6208711009a2f4401a834d1846194466383bf0cb919465618bd1069a308c3288c850cb21b7c34a8c150e2119465618b29069a308c620905919362f443888035009a0e641d98ca9078e309c62680790ca20e02613c22306991946328871098471c44561804d183213441df8cc6869b2b0c5e88bf3069a331c61184a1184d308e561834d198e1c445e88035009a31046118225189a148465483b10cbb197464281f51f0e1962613cac31882416464d8051009a0e6424f8c19076232a41e3807518b60d2a611cac3069a331c5f9871117a200d40f88ac31882416464d804d07321a2c3498eb50dba) (ReplayFast.packedGroup 6 0x18c4317852d043e44b404081c2a10342040cd82d0a2c711247bf4ffb85e62c2a3a7cffb0b5f1d3c2d7516192be0bf449141ff8ed22a7202ac05503fd2c4617c8b1095b315f42bf8ad88e77111c39d515da2ba240417a8942a2bf0d3c21c4a3585e20bcc51a48ff85ee0bac47f513f8c8644fa8aec2ef05f623fa5c9c3e11725456e31b81d5056e407c3a79002a2b3148c2a94aef956a0ab45774b0d8b9e2c328abc15906020b8a858d0b10d352c461798b10a2ab153426251538e7e17ba8a7d14f12b5454607184149f8b114c7e2514f87d22542878c55b069e43c28a0d14113a5453606b8406a15f42bc8a5d14b12ba0ae4473514b856a0adc47b50af9266248c15d88e29fd73fac857895c9fd73fac15b82b1123d3fae7f58932a2930fbc1f58b3c921b243417c82fb11f9243648682f712690d6e1ad8060a22f113488b4a7d888a29f28a3c44f088e29e262cc11b18b1451600b8025014d450e1a98060a0a70044829514185722a9a3b1c51d0ec544fe31b8b52a18318c431780cf218144b6042912ca27b190c18e513b945e2c3c17a8b52a27303340784ba3974644ec89c8a04a277113c2238b9ca273110c4ff5137884e0dca89ac4ef06c928965128ab116220bc451851338c82190c5a75131806a3b5c0f7512f966a2dd415d89e8a20b124c882512d8a5a087a856d0ad156140161378e0c9533401454c4259822609622d9d0ed0b6528a617582f705f228a239dc0ff0e7544ae15d82b713712bde15b8af6a253160c580509385f2424a893c2f705d6289a512ca25143a0bb45514a2585ee0bac51244f18c62188c317861b09e1449603e807b0385448e0088013016d448606982d704b9447e1218fcca23b0dcc1bc845306c9446e2298fce89e313c410251198986101a4d2c9a501ce26f288bc44b16e144560f581ed10e242a442650b78576113485b4b2b8b9e2caa87ac44d21e93cfe2e78f3e9e9303847a4509f8b06427a889c2f71fc5444674b8486a17f0adc85f510f8e9e4262886c4b70976157a885c6cd0c161cfc78b50b781c2074417d871f0d9e1b4433c8681216d03e607e858301f1442615a89328d230aec3488ffaa20f03f47ab51058b023f62881c1d3210544060f481ed053d43fe79e85ae838f071c24e871b0e3219e433f90b7a16e049287ec4150dfa1c1287dc7550be543e62738516a1ef00d476b9016a0d7157483550f3822e43cc54e473b83a21cea87ac0e301f143ce2bb82a4a1e343ac54e473b81be0bdc39d5011a0221d1a877c04501e143b6198832d086143ae0f683310aee13127abc44b03a603847ab8f3aa1d3175c0a9846a8b673a7421b45af8b6618242d750e785de17442f950e5816e070a871c1cd1201438678f847a8d0717cc34181709f6f3edc2fa50d58e921cfc86a50df8d6e0a4286ec2f9012903e607c85ac8623124418850db8046007405b50d9822e0a92752cfb71d49435e08284228d7b03840718a1c86230c4435e4be397c6374a0bac17519e943562f8860b0b59434e1fc8422a1a311345ba50cf83660a92866c06b0ca7198c32950cb8cf641c2864cf5306e5431e0638118a18b0b740e14ed9806a3b62861c34f0abd430606981c2a17f0bdc04a50bd82c6057420350bb806a405c0288ed69927045c15141fd83fa1a2a2b5c56b0e4531a60218c6884931c2c36641978076324c12441778076324c001417599c209c467f412982ea06540bb41278252065c09350b982963d2285bc19b02e142d61fb8414a167038c6b750b18292003a5d1cba7141611145d14acd959a24c41f28ad6a15f24e41568922a0231ad480850ad93be0ae45aa50ab877a060a848d0911b7a0ea46964b8b9716110c5c050a982c60b9a77bcef700e1429e027909696c7190c0e88b629307260c4ca83dd12ed42965a283e5169d428e2c19082a14301742168362a013112c804509f8e9216b284ec66100d5426e071827ca13318dc2d6500d8b9e1c925b1d00d16c60c72772c03319d502660718124812b3d4477286d4800702640018094a12f00dc03590959dee1c52849c2b71c5142461d383ab1a45423e7308e6d0746356a846cca3066915b63a385ac82f307a40bc4067806a019a062c56d0189326e1ce8c9a84b3130412c4763899e1d8a83ac1d520e9420e31b90828eb3110c3ac4a019e86280281cc03f20713e2e2418f8a978313245e0433f89920cfa3a2c48f0e8941ee269908c8227044c83d4ca9821632a2128c04304a140762cb901c9ee7072c7b946d58c921b52846c0430669422e2658714a11311bc1ca5087818e03da842c38901660f5a7e8c59f1fa1420e2248cb8a103160c148507f84ee33d283ec059038541ee10082a2a0f30fac1f78b5ca0ef112c474507586323bbc32f4be39c4609c46bf406797c6019a839cf9904c541c60e881248f9b1f2c3e684c4a0cb110c832506f916a11144664a15942a039c07089b6942b26840718a14973f0bac1768a1a940328045038a0108822e7a836c533010e120c2408394a0d7156c26250698c9616fa833c1cd02e54196320900292df12bc4b7503984ee07d2794c3bb1d513af630e84990c563ca475e435f98960d7a80bc03519093efe01a8bcf979e1cca78ac49909360d9c1ae453f8e7214fa761c4df09c2417a75ec5c108b9319e01a804f187f2f8c0364c3d8cd21ba2619c035009e)) (q (ReplayFast.packedGroup 6 0x304419d8c8f07520e9c1cd8bfb19a232c42938c23081e32ea19dc23107320314608833b09ae40f45fd83ab06fa334465d9047081a330a19dc39d04620e6419d84d919a20eac7c48bfa867708c41cc833a873b2f6466580c518220e7465d840d19860fc48e544958176471a1f8d1c5186d0e7611883f1095a136466883ab073a2fec6118cb087e308c41cc837d20762fea1bec23107320eac1cf8cd11962149c844834780263aca118cbd9068e31c40628c110462332c61b827717ba0474019806d009e08246214231868e31c40628c11023a08c4647837d0df219a434a800101762fec7dd8cd1186e132481c437f80f601fc1ec4347868e08346658bd906fb08c46478495091e0fc41f98563017647321a3c347040e310a1a3c20d19961bcc3708347194a1bdc39886f90cd203146088bd9006608c4647804f09c201ac0368bcd0176047c6688bfb19860d9c59443498cd21be21a3c49509260d1a118c0c5182208c42088cc284630df41a48c7104620314608840f1976125424986d70dbe1b8434b869506fe332c1b58c5086ff30dc5ec80c5182207cc1388c611dba081c13f8c2718850d260628c110082104466183491996132c19a86df0d2a40e461b434984621254249836b194a2f6402883490dc21b5c1bed07b186d08c61be823119850df60628411182108c60628c11081e32ec249848f04621b5c370837d194a109c5b3437d892a124c1a4805117b108c60628c1100821254248848f1dfe0cd466884a104620ed41e08cb117f60df437686f5239d08c62478b5a818b0314647823118d232c41bf86f3092a123c1f986e319a203146478fbb17b202ec5fd46e3818a323c8e88ccb09ae31a465882310092125424884930a360df437686e318a61aba8e8c0c5191e08c46348cb106fe1bcc24a848f23a233442b183f0a3a30314647823118d232c41bf86f3092a123c7dd8bfb239f0fcc05d8bd886ff12542488eb506fa0dfc28d8075239b33447dd8bfa98d30314647804920820ebc668913b18d230dc346901d239a2fea8e5c49306ce2f648158ca498d308c40628c8f092a124c24786e30dea0fc42b18ccb18a70da4628cbd9194a01441a4434d809213641d88eb284630d341188cb0869b0314647839d069908c6628823117f531460628c8f07560d368208cd0846301fc0c68399018a323c02480a6818b12542498c3709a62f640628ca500a20d2437086d723961c52062cc3709a631a461b8bd918a6310c02f832d03d2010c26983a9074e0e6c5fd8cd11962011403f834d005a11bc1188229019632ec63c8c51018a31828e5c3a9074e472c5fd51cd831a01fc0534c5389a6314c05d8bfb18d20e9c8e5c22f19a1314e2698c52842f1a7c03b8217029e193a8e4c5a70a0d471e018806aa38b1ba434a9016a3870fbc1f38aca98df021c63751c180be4702741ce830409470627b8360a37f3e6412f50478776411a2b7c5730ade18ca8dec1d50cf514ce77385e70a660b928ddc5cf0bdd46e626a85168b1f16442c784c4a2ab181462fc54922a9303e1608f769807164c1a7876d03760f6a378cc5f0de2300a33dc5811829142633d916a80e31424038450f8c42114483443ff8c820adc607906480e3143c2ec406f87fe11ea000c071000201ba8dbc047236b135c35751b389e618ca58fcb09163d46c626c86aea35f0af474a51ad83aa0c7a58fcb3905d62c7a355c49506261564355823ca357042c09c45af83aa16ba8d4c20d0271469e8c683d4a34b13ac28b51a39ce2397a8c6c36300b20f628c3c5610bdd44ee0248182871f14bc1c7505b83c2013c82d81ee9a9b0cb46a64a4f949e44ea8bdc6450c762d5a388c0330e2144fe269918ca26714dc8bd50f38c8244fa847c63f226541be2cf90f283e700d40f9501d89a24172649c59f19253fbe088901c9c5f0c147f7469d865a1a725b5d18716e210f45b54d4d89de13126a0d08f074e0eac1ce8d4c915b22b41d383ab1a7922b671783a91a811f4e320849c8f9b1f3483787da8f9b1f343e9844711591f3622784430f99461e2249186a34311cc0b2519f91660fe44604e3f9c7e3e1c6d944e789ce157a8cec34f1fa1466e79c8411081635ea8ccc39b1a4d39c6738840f1afd46268c48d68a32f10f44ff5195953a11728c9c4cd00a23b5a2dcc0ff08410b2603c85b8818b0b240624ed59daa07ba8c8c40b1b91463e02780511b113e1e3638f8720f539e62668e78a31b133c2658dd09cbb133426884d31cb938d6718840f1c69462e6708d0d081e34428c4c40f1b91461e21f8b66a30b118422c810d0871460e5b3844113cd45d617691749daf00d476b81f4a3033a6c0a0517f8816344277bc715006e3bda8bece611cee102c7394de980a2013c6f4514d8aee453266fc03f19bd45ee2678142a2f32cd459883e9166545de2298eeaa2eb052c1855173827204fc086845881f30acc07c516fa2de2e1a8b8c1d1057645aa8b7c44d13dd16be32185af064145b60688402a22f07640e889e6a14f134c8535009a012445c4f3516b8c8e0c82894c581225145a62698c688247074409147438e0e10822b2c6470aca1d0c7b051678b02107a8b2c32d06560dd2597c32d06560dc2527ca4f05de0bec5114a4f965a0bb45264a27949e0bbc17d8a26949f293c1768b2ea18713bc861512d836606ec0448e9a8c5f) (ReplayFast.packedGroup 6 0x481c44647f3865e0cc42e585d71882231a36ac7990f721bb43f988d3039a1f44320849d0e2e1c8436988130b960cbc19885d7118e11ec38c867f05da3bb436a8f4d0fc20a9c06d8f2a902719042478875061e204639288130aae236a3f9c6ed05ea059c163832b06621fcc1848f328fe717443dc863705ea17cc3ae868101b63d343cc46ed8e52120423e86ed0ffa1fcc1f58784901b194c03646ed8e5211f43e886ed11ae2252376c7290dda06d4196832f07ae482c3d883dd0f491ed60e8916a8e531ee4196832f0662483439488cb11821d6445987b51022156437988a68f6b0cb4198875911662a7442285830bae123c18787250e2e1d140eb87b48e531ca445e83ef0f591ca6906830f0f7212442eb8c4721be203439486c9239a228c1f387b0a1af0fe486b51cd865a0cbc19886f30e8222ba623c3ef0f720cb419783310eb21ea41f186f30f49235e7a78798919f0cbc1988c468f73233c46b83ef0f71454e178920290eb0cb4198858110e943b617c82b70da9437e19683310b02160c90747c1865e0cc43e04839865a0cc441c8a9d11391e4619683310f2121d62c188748fcf0cb419885810b061f9a440d1530e311f7686f86be8fa31f74440843d0fa10c2e17d830aa10306cc09e47d188761f4445790ed23d2488c4674e49858647323e8c43f119e1f44443480d8aae2032597c32f21011f4621d87d0910310ec597888087470e8c72452258f520fbc4594fa79f4e46b23eed225087643b48f487dd0896233a912c449087647a4911c44d0fa922ae42b86af115548862e7863d0be547a619683312411353e8f48d4ea43f165414f521d82b20b7a90dc2730d8d484e195832f2426396a552c2791af928a65528a2897d700d42688beaa42f0e6c7c35215a42a485a90cc2b72379485e1958e5aa42b373c597916911120fb43ce52139aae0e8c7345095a12a01b202ac4e500a9466e19583311cb645966be840f1cdd3eae2e088798c42181243ac84b153a22e23ccc8790f320fbc43a46ed865e0cc43764f5d8876466a441c1cd0c7610f47ae8fab09391f4628a91648f831f4435787c0909f0cbc198884f0d5e220a908c32d066203f407f920f90822a7445747918f222a743d4520da41a233c32288d6a41b18fc32088ca8fcf1f9c54e87f6a4170fac1f088a2a413043421950ed8b2643b2341c0e70d05481e1968331240b04342298432a407052c0e6864108863cec38d87170e321d2435d867f1dc205c41359002a403076c5cc4aa585f6284a514ca1314522a928ffc2ef22c506066df8e3104ee35d20b2c015002606040b251fda39e35a41378da2a3f717fc2fd8632a3f30ed41ec51f786023d522fac2ef0be932ae1d683a31955148e29185250c65439689290e4a3eb09cc72650c58a9e152c26242998532431235ec6bd134e039c4df51ef8b2a171e32585c6a3d747ac8f782af05562ac289fc44b1739437621e90dc9cbb397489f8dbd099236ea8f9cad707d624c28f8c9e305e6273a8f7c9bf0552277a8f6ce4d1ae610447214b1585fa2c528f5ca9713920ad457551e98dc6355a8f3c3a9007a0cd28f2c0750125478e01e91e18996138484651df876a40fa4fcc3e513f147763b486eaa1b304342c984550869422e2cf90d897ab2f548454fcb9f9636fa8edc46f229947660908c08a09f013c82751d789ee081c375820488eb14bc23a8394a3ab06dc11082e2a3a711dc0be8486a3a311bc20351cfa39e09c413c8e14a39f35cc1368d6ea39b115c09f4c0f8b2a303a8e5c2ed1ec507fe0ff86ea94430eac04b4a13942628a451a8a20a38b12ec20351198486382a7cec4991f3943ee2578552885f10bc1b250f9835e06f409d50d5893a106437ec6fd0e310c2e31e814d0615431e30582d0995b0bcc65645d588d611a42ea838088e311c420044bd89a212f271ace351ae141ee83d8d5b074e3542436d14d15391f1e436886b00591f163e387c5005926ee4dd910913e526ee15b82bb13753ed60e88fb4a1030e6419584b11a8136e61cf83a91b7141ee1d483ab1cc1411e2938394a07b275457382ab155140ee2858511098938ae86381c29a7f38ac69e839b1a7d38ae1d4839f1c5540e60f5823281ab035488c8fa49f9738641388d749f83132c6e946e38816355225ec03b0dc512c625e84b10aa53e3631182e295672acc34f868b20390136268804d20393e060e881d511e53dfe28e85449d4b3e8481b4e1f8932126c1b4835c832f02ec0cb4cd19f821c52665c41d20551c7e31e82b70e3e1b3c86a86cc998718ec7524cbb9ade103c70f4cb189b240fa118c3b30461303626690171f2a30320fec1fd03e132b62e8863704860ab487d86b50d764202652c1cd1efd326e385870486bb13ac1ae4b6782c22d9a647c20906e531c60868c6983b604ea630cfcb0be5314e375914d1d0131461118e968def0d3c37b4c378e924262608c1630d5e10146084c2382c630462f482e297f71d7c369831e8edb164c228876c97bb259c1f68b6e97b30d3c7e2862907a92d9e0af802c8e6306d41e7847a8def10cc21881bb0c520f6a37acf8d06391bce1ea83d70c5206ec21c46ed8bba11ea371cc9b1d951abe0b18f808bcb17842f284c48943012435743f1a1f2145c27583da873b005c01480f086fb004c656433b89d2165c2624231808e029a062c231018a)))) (q (q (ReplayFast.packedGroup 6 0x7b40f481eb05c20b7c31090ce8f2b03ec14e44bf83da07a484584c3096612fc25c8f41243e1f323c8c57b1fb116c60f485b08f0f0b3414382891d4d1e16224876a8eaf1d5c3d7478187de0f9c45047798ff60bb442d47598f2e1e4c17687828eaf0f8c3d1475383aa45aa394c81b105a0bbc40b46ed85de46b236ac58d0eb11a1e2e88f908bf307b40f583031e8917de17d92208ba707b40f58301243916c6161853d8a2a083a28fc80f0f0e0fbc40445098aa2029481c44c1a18e0a42232d1cf1b6d0c3e0b1830e88c717e430385f684ab0954173441b831a01fc7bd43dd89c2133428143c99e723d748b243318c7a3b7c18d432f85f2290a196c22105cd0cae17a8ab4864707340e581c912b10c3e0f681eb0bd20b9a078c47b0bba123200cc01901e10c160e8850920e104962c690d680330cb419580190a2a0dca078c79d11120fbc443402b81b61052010c595054500663dc802107920c8c010830503a61ee432087d100321f9c65c4019824a03c4717802102361f44260802b00320cb419880f504c246548cd412580420c140e987b9061e1f4419787450e3619e41ee812501c620621eec0210f720f2615d8798865f008418780fd01fe1b52191c7b900421e6415d87b9060a1904010811b0fa20cac19683311e761c6c3a48f5701f64854230845d087215ec80a85b0860b1e643d88021039e48443dc90df0c860aec87a8828804303c4010848308c61ee4182832307921ec43dc87d10f320cbc15391bc865f1e643dc802b0656006419880f710520adc71a43238fa219043a28f3b03ae1e12182c32f06460fe43dc80f1004211f418288bc865f118c18783dd240e0cbc20d43dd88c611941e4432f88c6481c3d487f7029a0cbc0738820865f118c1e481d70e3219fc01080f106560cbc0b7808b0aa20f0a191c46306460f241ee84658f020fbc3ec43dd88c60c8c1e4920724490f263ea9207115d0c8e38b87090e361d2437f870701e2008423e83dd0f721f441918581083e0f243bc87fd117a1d2c7e1851f0c0e174c2d484150826137c26580410d0d0f263dc83058b021ee4320871b0e92118c3e8832b065a40542d44027806e4252010c46307ba0c3c3dc802b0042009c00c832f0662214c44a87c50d5e481c44783c90f42075c3a2871b090e0f74187885301e20c143dc8581112a19043e883310dfe1d2440e8e4b0b5a09d420a44638fa2118c22c921488c70cb419783310de6258a1e4c3dd1d1a0f2220dc32f066222aa1e5c583055a42621e4c3dd061e0cbc19888530d5e224207cc3f90846066c7a340f18796118c24286ed01e20f743dc87d1065a0cbc19883c91cde39941e380f908ca117420d86f3107222a445182b30f91119602080db0662059c08d8d11065a0cc473283c7065601442328d55078239cc77f86d70dc230a48258e71041237b2232c075012302ec04840f98dda0cb419883c91cca32dc3e88e6f02ce118c24280f107ba0cac1978d7b031a35541e18075007a14dc07c811b1a2202ec02880908793118c24286ed01e21ee4207853d06560cb419783c7194235dc0c683c30a6e0f2445e83e50f590f261e480c508ca0fe4394887511a622e43208ef510251ca6062863723761d54392858321be0f943c8446387ba0c3c197833108c51bb61ee830f065e0cc41e5846306560cc472c832f065a395429ec6ed07f21ee429e88a91072227445182b310fe481c3e4453d865a0cbc19886f30f5214f445746ed865a0cbc198889f0de622f43d6853d87de467a1e5c30f065e0cc424486af10ba1e541f7886081e30cac1978e5707ba0c3c197833101e20f2c231c47f0d5e214a1e5c32f01e20cc4733840f1af206346a9832d1cc632bc3e88e6907ba0cac24283c30a6e03e408d8d0f017601443a984d31b8d03e606287b9065a0cbc198845d153a1bcc07c863708c6437c45e83cb1145118e3dc863708c61efc41e81d323763c143a244638f7218dc062830f0b060acc3e487c107970f2c79f91ba8567160c15940f98fa2234c3f0884b0c82074c07c40f189120c3c3dc802b06560064196832f0662118c35787eb1cce103c42e8d79109e0734078920706e6215c27d85810ead12c61d48d528917160c15885ac87bb0c3c19783310916218435788cb0962467c196832f06621bcc1ee88a689630cc41958e59065e0cc41cd8e66891712c4245830f06560cbc6a08225045a0f7c1f6832d065e14f478c81b507ae1e9229ec3ed0f2912c6187848b0732009c00c80a704463e8c42e83ef0f29122e1cc832b065e12c4245853d1cda0e6c730448b87320c3c196832f0662219c357848b165e06441ef88a907aa188c1118b948dab0cb41988857153a20c22fac5f51e0a3d42187c7b9061e1b543cc87f321be18dc3e887f321ce21043ad82b1186d1b56394832d06622a7436a830f0f720e6431b86ed0fa200ac24688cf100a117408587990fe6439c457875b0e92400c1538fdc900b1f44909818d23351b5640886d50f720c3c40287fc902320443dc830f100a2252159c2b32205204623f8728900b1e643f9c5d103b247fa3acd0d719361d02187c6ed0daa201418788d308fe226c3ac83dd11511d6637686d5100a0cbc1988c410c460cb41ea430f8dda234c37688c709221b5440287f30f7221d418786410eb222e440988110e2d204e3a281d30fc2) (q (ReplayFast.packedGroup 6 0x1b440f68d9f0a3e07e40b6848f00ee0c4c0ef81a701fa04041418e0b05a615441178d37041a00ec7088cfd099a405c033868b07d61ddc32742d383da367c70984d103d608cc8a28cfd0732019c1f78bea8527147c11a8237091e0c4c16581030f0d05b60ec81cd0fd9040e324864510ed02f6056883f029e147c0f681eb00ee3d1442d82130ff60a4c0a5877b0a3e0c4c0ef88730f5e0c8c46491cb01561b4406286810ce6069c0b680bd01fa040c080803310190a4e03b81eb011608cc2a88893011e1eba056c0ad0f5e02b443987fb0526224c1f688c8852707b40f481cb03d601dc7a2885b02961544119808b0f5e0a4c36891ad0632190c153921f11990a4e3408172815b07b40f580771e8a02b40cc82930fd2054c23e87f8852707b40f580771e8a052c0a6828988fa21620ccc1ed03d601dc7a2819910a2052c3f8419987d606620f7c84d02961fb20ccc19902961e0a0ccc1ed03d601dc7a28792815b147c0f780ab0f2e147c0f780ab0f06147c0a781ef1ebe1b4434081e9046a36140f68dd9015a02bc0558199042e0a241f4817104e220aa144c51f01561e7a10bc1e91b0a07b46ec80770bda077c0f583990aa208cc6f1808b0a3a13440b6876f0a8a030401f87390cad07be03b81ef0aa2085c43583eb0f2d085e3ce81ed03d2422c7988217097e0af44f642178f3a07b40f4908b1e620fa425f82bd174507be0f58233011607bc10b848f03da07a4845851f062607340b9865b0cfe03ec366829d1ebe0af443780ff0f8507be33e86cb20ce3d7c3f6414f829e07bc43987fb0a3e1ebc4648f031dde472a0f7c14f03de0a063cb83ef10ed07be0f782178f060fbc3ff41ef80ee147c176814b1ebe1b2c35186bb05a618342eb823b01561ecc3d583e908fa1e7a0a7c1ed03d601dc7a2814e80ef01dc46c87bb07de234203bc2810f2201dc0e581d503a21e0c3bf85d3057a0b0c3c9878f0f1632b43db407783da07ac03b85cb0ba20b840a7c85f0f26030e1f7885a80ef1e4431e8281054e0c84365820d0a3e0c4c03b82bd05861ca40618217029e07bc3db42178a3e07a40f58dff046e37920a7c6cb0c7a147c189814f11aa07be2c18c790e49053e365863d0a3e0c4c06287250f5a160c2c687951169030e366873f0c7a210c2f885631ca101de3c8863d05020a9c19086cb0a3e01dc0a781ef0186155c15382170641030e3eb80c31085085e28f80ab0d961b4418981ed03d203141f78725034e15ec07d82a5107d07be28f81ed03d21ecc3c7855721161e643ce87a70f2644143db414f8f2218f414082a7064201dc368814f03de1dfc3b786cb0d761b44340879105020834394878b042e1e4c2e98fdf0f0507be19086cb0a3e0c4c06287ad0e49054606281a6829f147c18986130aae1ecc3eb80ab01fa069a03bc6cb0d761b3c35b879105020834153851f03da07ac0cd814505be01dc307855710be1ecc3be87d705de053c0a880c310860a4c10b82371b2a1e8c67c40c383da07a4845879d11622354415844722b501de0f681eb028a0b7c0d0819d0d9a1cfc36586a30f2218f4140820d0a3e0c4c11e823b0e4a138c03b82890b1a16042c287290186094c1658cfd1fc226d40f74253905e1e7443140c383da33a46cf8fe10d320b2c061825283df18f401a81ef03e20be426885f085131b2c351819d0a3e08ec0f681eb028a0b7c3d388550f4222c203bc6cb0d46067428f823b00ee08f40f681eb028a0b7c35d81e921160a243b787930f1e0bbc0a782cb042e367c3d18cfc851307b40f4908b0d961a8c0ce851f047a0c4c31e81a10e4a138c0f5814505be1aec3ca884310be1df42c1828905de367c67e8e11042e00d483047958d961a8c0ce851f04760f9c1f787948f430bbc1658cfd1c2202ec2b18d37045e384a3cac1ed03d2422c0f5814505be2214450885b107e0d3c17782cb0b06383c6cf8cfd181a38423c8c7970f4a21da140c1ed05021ec2142c5cb0b9e174488a42818f7e0a0428f81ed03d207ac31e87290f421e2c40f882b03aa46b424985570da21b2c3518795028a0a1416f829f0f22205a3cac51f0f1602ac18981ed03d21f043ca81a68f4307b474442878d76155c2e882d11fb208542f8853b0ad10a060f681e903d6422c3dc8281050e051416f87c9105a212443282eb0f411f260f681e921161ee41408287032a18f4394831f0d963a24142c6a303da07ac0a282df0a3e0c4c3c588151056205c78185570ba20b2c392865f050a382a140c1ed03d21efc3948c551876319460f828104d220523dfc1ed1d1220b2143c7b903da07a4845851f062607ac3df882d11b21eec42485570c8e0754154916b0da21b2c3d682870e4a0bac2e582e110c91efe3dc81ed03d2422c39487bf03963dcc36886cb0d463a243e042878a3e0c4c0f681e903d60aa47058ddd1bf20a1c11a81a68f83147c18981ed0f16205441580ab0aae069c11e82870506382a3dfc7b90e5218f40f681e92116147c744878b102a20ac3f191ad0aae174c36587ad1fb2205a394c2f90e511ee60f687b19d12206a3d6c6cb0d461b4418980ab03aa197c3d4c28d034d1e961f78872842f147c0f681df03d207ac1218df51b3e376470882d119fa08540fc9017006a085c34547a3806a416a3d0c2a922311ca639485d305f20bec3f1479d83da07a415f921e8f33) (ReplayFast.packedGroup 6 0x69c16787250af632a428387da848b07a40f6908b0f3a22d407d80ff053a0af43ed41df84fe019c174851f0f3a094c46a887b061e174c2fc8ee91fca230c40088dd017b1b440a683ed0b9e1b242364099801607b40f482a70132487c7a087db056a21ea04cc09905560ad44194099801602640ef85b1017a21a20efc7c305521ef205ec2a91069026642382a910f5003e2c985c28017002c15382b7055a0ae405e400b8a3e07e4055806706220834116822b0132111c0058247049618fc28f855703da077c0f481eb09fe13f412285a51c0e355c73b8e211bde013c007400b8a3e155c03382e90eea41d4123800b049702ec6ac400b894e128c005853d017634ba123cd170ac63452122c247009e0912123c51f062607b40ef81e903d6375c6ed8d911be608f4621851d202e1a9c345856b0c2909160f681df03d614f46d18d2f1baa3674007c03100e614740078c27048a091c762400f8d363a8c007824b095114f680b80350d161a4c34686970cce140e32a8c2704fe140a223c06705d21df443b8643235a1b3c3a4844708922322223c1ed03d207ac7038d131cee38846f78dcf0b5a134428e804f0ad1026603382e903da07a421d809910ee190c8d691bd0d9e22c43a4908b0916210a04cc7a50c7e10ec2d1806705d207b40f481d51dd20fbc8de86cf0cf21d242d6848b0af6111c162908b054a1f2c07d8098888f0af441f431183f2019c115829f9a860a3e05d8d00842707ac6fd41f983da07a40fc853d0f6e0c443c7908b053e3d043d3857b0efe111c15c8213051d0c463ab87ab0f6614f43db863f0a3e155c03382e9055a160c188879300ce0ba42fc87970f76173c19847578a7a1edc0fc81ed03d20c3c3c9877103f214f43db830f0f261ddc21d81ed03d21dfc3ab82b90f1e0a3c14f857b0427019c183879704261eea3bbc1ed03d21ddc3bf875705721e3c84587a7088e38da3bbc1ed03d21dc67a0878f055a1dbe1218e0c8eaf090c0f6877f0556383229ec1f903d214f43cd428f8f0600a400b877f01de037c6b841f98f66019c17482a70f2e3ba436786d10d9a1adc3a486810e7e07e43db879d05861e3c3bf828f0f260c3c18087ab0f0605347ef428f8efe07b40148017048608d607a90b283f31e5c32382a70a3e019c11a82bd0f1e160c3ab87bb06061e4c121828f03f207b42d58da321ee33fa3abc067195a1e4c18783010f5617dc3c142358b461e5c03381ed03d21dfc162908b0f4e1604223823504261d5c3c14759a1160b1239dc7590e7622941f288c88eb31cec3d94757860e1eea281c5030d1201b239ec30f0bf2231239dc7810ead1cd6262813a8e532aec21e8abc8ddb017483e46a983b63cac0c94699816a00b2348c1d722c519f6050809b098510c62188fd10b2e09822eec5dd0c0919ce0ff91c11925196e314861b0b81141e07182b5088203fc86583188a0b0124812449f8a0e127c28242ff80660bfa277c4ef2365195e15b910f203d006600c90c48c9f006462f40d580320352309c019207517d600c91548bcb00642f2433b80320cea2f8c01916cd176600c8fa480e30064038458f8032163a2c5c0191f05161e00c91808b0b00648964545803241aa284c01915b905e600c817889e7006477d44e380321762087c019021d131600c8e9a8987006474e402d803200b2260c019098912fe36786cb0d6e1aec260448f876a3ab2238c0670bf20c1c3f440bd83da07a405e883280ef01dc1e1442f8c7a17d2126c1cd04990e5e0ea832085a718f437642cd85d247f2165c05f23ad0a4e2288c02846b190c11a42178986085a12ac15d04a90a2e279842e850715cc238428189a63f0212cc1d91f0108c603f823082bf0ec4658406f82be01ba127c64922f5093631d8fb6846f0ab484f423585761cea10bc59904b108562ae90f0842718f434841fb8572426a0ccc2eb146905b605a9142829f072c88940af855e2d8a03bc47f072d019e03380770f661e7c1f487ae80ef02bc033889707d62322033c0670a1201da081ce17075634e2057c06703d601dc1f783ed112602942a88232815b00a400b80f680cf019c057887280cf02bc43b806703da07ac03b8f45015902f67a087c2815f019c0f681eb00ee3d143bc80af015a1ffa057c1ed03d601dc7a2806705da1de442f80ad87de1d62033c0ad017a019c42183ef0f1d019e05e806703da07ac03b8f4510be07b40f580771e8a0fbc3c940678a3e07b40f480671bb2090c0578557105502be0f681e900ce3764121814f059a0b2c28f8215017a05b42478313015e066411e81030d521a9c0d3828b0c29066605e80770a3e02ac0fd8551033221aa0fdc1e90a3e053c0588d8500ee17b401281eb0466378c26881fb0a8a1cd439e8eb50d2a0b243638de10462377a0fdc1eb046a08ca057c1ed03d2019c6ec824d049e053c16682cb0a3e084c10a80bd091e0c4c0f586491ebe040436886cb015602bc34087250b1607ec1198de3042e08d61cc9144842f07a46c284d1017a05b40a780770bda077c7668771042e1dda0fdc1e91b0a01dc0ef8551045e34c401d81990eee3c6a0ccc3e90f6504067af8eef0479019e0a7851f0426085405e816d091e01dc2f6831303da077c11b823503f60a4c6cf82810c923d7c36580670332052c16783990aa21dc43928e130b0e134476640679ebe))) (q (q (ReplayFast.packedGroup 6 0x12f466942898a2a0a22146c03320be32442698c328513187431585be849700cc24c8728848f460c21e844b13c9084e05d919283df3334761906082ef187424c862b02ee170a0d2c50d098105de28a845a8123126c24b848f190201d41cc809081df0294242403382ee084c01980ef031e3f22077c1ef072232cc4bf8bfd034a03bc4be8bda83f312642de836d08b107be1258f34834b00cc1258ca71e6a037e24c849b1e2a0d9c255835e806700cc06f8cc50932069465381f9037f145450041a581be0694662403381be05dc0198f5901dd069630e84990c5616fc5004033806633140f7821317b6311466581a48067037c0bb8f590dd219a4662841d01be126424d8c1317b6047c019805113fa27d41f28068834b082c66640df82ee06fc0d8813b031e036c06f8289019640d407b8011194e2ff4123838281bf05dc0df81b10276063c662824b01be30e40d2804901ee032c63141a5868a0a340d28288851b187424c862b0b7e0dd45b5428981be318a0d2c177037e06c409d8ec10236084c06590350416037c14481a508163222144cc4505122fc42058be885130a145e18c83050e30f40f74285875a45a20bbc0df050a30e46318c7b04f2304c065828d198a0a4481a8bfd17b60a2407b816708163244820904d19a60e6426880bb02ed0a260248288852309e406f8c631826032c1c1903517f90a3606f8c631826032c1098135206a13d45fe85bd07050a1e01a865c850b32f4125c3f71da603ba109c24b18e5037e06f826d1871037e06f8212846b23cc477844311ed084e120823518260a1c61c818f049631cc7e48cc504823b4c65e822b17fa084c2f6860319a60a14826828988163242142c4d1081632441d78e1f19660a146534287870608ac5fe4235846a3082142c3c70741094e47282a911cd092e61c82530496032c1398c7b031e125c24380f7073201248b48c908497092c6314253987209dc60942478932126c123424b84d230e2123c4eb06c909161558ae8846b31ec1368c62842718940dc832d061107e624c849b06b907be20e8eda83bf02ec66840ef892e126407784091979069e24c849b06d60d720d2c499092e31742048cb48343013c17f411183b2110c2c08656820b2dec1f38b8481f326ec59f89d505722aa2077cc1318c6037e1388c388187013c028905e817b112479d40ad85721d3a04cccd9133e0bbc4d040958eba1b243ad870701f1014e1778094805310c40888432804b3b74357401f8aae1592005c00b0f16002c41583ef1049002e0fc801f004a1ffc0e481df1086091c04c800b0e760f1403382e903da21dc18c86cf0da21acc364802904261dbc42f830f0bf222fc46c830b1ede023c35040298ffe019c17481ed0052005c10682c30fae03bc06f817517c6127c3998695202e09f2012c1df003e210c123809900ce07b401480170602217c1218245058608d43eb401f83be019c0f680bd003e191c31c883310fa090c18387ed015a039c6b7401f817a147c2ab81df013207e4014801f004a005c029883301860fb43e340c384860b1c03380c3060e07bc3f6847d039221c42eb81048187090c1638067061221f42e880c3020a054c23f8870820b147c055806705d20c4c16886bf0d861b0436286b70d4e197c08281a50c220a42082c7a90ec9030e0eb887280a702f416380670a3e155c0ef809903f202ac174831303aa3ba47f290750da21b2c36686bb0e7e030c082830903421dcc42483ed106e11fc41d849102a6069c02982868343019c05e82c703f202640ef824705d23ba436586bb0186041418486cf0d6607b4014801704863f5c1f681a108fe091416182350f9d068603382e9048600a400f8025002e091416187c501c609ea082c06705d20c1c3f28fd70ff211f43f883eb0ff5030e04c806705d23ba4368868103f207540a5806705d23c1a05ec067013207e417480bd060611c442683ed1dd2214414486d10d02072403382e91fc502f628f8557048e077c04c81f90156019c174831303da07ac05e887d109221940ea86471dd2174c39e86d10d96200c248814d0f5a069c39280fd020a172c3ef88b705ce0b0c22a8f08817b07e4061824703be02640fc873b078a07b40f5830f0ba602f4129814505ce172c31181a110e205343f641a1834218e428f855700ce0ba41898ee90d961c942c6824b029a1fd414987ee817b019c174851f106620ec3f28ee9017a3f92129c5d3061e18e404c81f900ce0ba412982850fda072434142538a3e155c03382e91dd2094c30887ac84a7019c1748ee90d96031431c851f0aae0c4c39285cf04970fbc45d424783be026400581f900ce0ba428f831311aa211c2ab82470496218c18788c3092221ec2fc86471dd2237436587ad2019092e12381df0016211c46a809903f2090c28f855700ce0ba443d86471dd241d436584bf0d7606941468fd71fb2230c46e83ed08fa2262123c51f001623542ab81df108e026439d806705d2066c0d08145049621ec3238ee90d9e1b2c35b8253116a091c4318243052215ec7e2888a84a7147c18981ed03d61634392911f0b960b9c431424b908e0b141228863048f0c3c2e988c3029a2002122c1ed0edd077e04c800b0a3e07e4055873b078a019c174831303da07a4845879d03be235445a887b0aae124c0ea86471dd23f9436886cb048a) (ReplayFast.packedGroup 6 0x1c4287446f8aea1e4220dc1cd0ed502f632080bc876f0edc20d428b80ba0a2a037c5e100dd0e5623783af095a0e5401184af080d1ebe005802c8f5b07247d344b1873612c233dc43f0cf50a6618b829887ff07641ff45b184f235c2294c3990b6105760ae85288eaf1eb43d782f905f6286a14ec75703d20a723d7caaf05fa28ba3d6ca4d16a60bdc56d45778aee42f43b4458ba202162a3d5c2b513d5184630882a915ed1ea615b82ad15cd1e9e5c38ac5056e2cea122c2450f4e26f415489c68f4f0abc15a8a948f4b408c15482b5138914a6033852905c91e8e06981b88f431e843d18aaf05e22c3a3d1cb9f05ee2a823d0ca2f173e288a3cfcab716be2c5c5b08cad15e11bd655789bd15b62a840e882ef0de91e765b98b331632445c2e886f58c7a1bd22d5c6370b55197632e8b728a53086c29482e286570cac54d419983322c523cdd12716951e6626184348f2f021410f4795942e2a9c17d8ac08d371a6c0e1424d85ea093238fc2f90e3d1e4e860825c8f230b6412f431b8c860c6a3c7c3a7075635123c5c33706e51e1e1c886e48eeb0ddc3ba813a8f0706cc044810e8d570b940ae849b05c117a62f490e0816302c4355477b9b721dec69147818c8645d23bfc373072244723bec59b09f11dee6dc91988ef30c540dc4777808a0a323bac05d021a0d923b9c52100f20f1c62d83a48ee3312c64b476f958a418c5544765890e1774246475b813226a23abc59d05411d3e2ce8f7c8e7b3b74376473b935a451c54245e789a644cc6ea45c38c52186c2e145e38bc6179c30945358c4214d2394ce09059239aa377c58f0b7d14d629a859c8ddb17a4854465d96322bcc32e8abc8dd3477474046e5801a0d8a362c023016d1b0e31082d905411b062298c708d7f3b74014468388961a0a122caaf048a277234ec5250bc6130234dcf9d0b361302279c4f316a11a4649188e3055e247a341c441131119d60eb86910c16420a32eccad16e1194e0e988e68c67402c73b462b881e3552068c0d11e3d06260c481dc8c4b0e441b0459d8b3a1664260423598b208d230ecef10c3914be29781c28c3b0fac4c14127889a038c09346158b6e16ec0e1461195ca0ab459b45f9810202da2e9ce291ca2169c72645c783b6064a29fc53f0e5d16f62c785c08b6b04b409981b88b63151c6a045a581e2121a2c9c1f7000a06e408782908adf192c302456b8c42185c2e04569830e05fc0dc456583b63aaa294c25b098107be2c781ee8a47132c846451f8996328c8f3451b87b2258a28bc04f09c22b0a283c5d90371107e065802c83371c6c38b87070e12107c210860b033611aa27ec43d0e8a3ebc8b344f589ea238c07388de89eb038407188fc89e70ab457444ef856224ca274c089005912f613b8dce8953008415184e90a2d129e2688d80807700ec8f244a38c5a187c2e142d785ae0b74119449b8496098224cc4d523bd03560ad80d4892f06b47c24493862e042c0dc41618046058475b847a85830b042ca84570a2a171a248c0bb1a0d071e22580e3056a192417b81c6891f3cb429483c288e3016c02b81b888db0f8c47941df806e0ea40ef444780023dc40494431804603d220ec59308aa170a205c085037110262e882f519490f06161813e801b00343764391801a13ba1c1c00d237d0e0600690e486bf0034291432d801a480218cc00d23f50a66006829886230034715430f801a16d2185c00d18ad0bfe006916c85cf003483942d1801a4492167c00d0add0a460068e82851b0034843424b801a3e62109c00d0d3907e60068b9881a3003406841f3801a3e6a0bcc00d02f107be00684f2818f003406341c3801a18ca0dcc00d038506c60a585d118c1069e224906282ef0034376836081bf12941c040dd88962b3a061cabd15720f8c55f4091831a03ca019c3a5078e1bbc372400d97b6092c00682a7092e02442428487006641147c58ebc8067092c0068c39006a0a9c0198c910d8e1a4c33380c30236302414640c38c3a18ac27a81770b81024661c803307323e1c6488c39006625fc1dd83af0521003661c8033001a02441d48f868123030c5fe400d97b600d41258c73006600340488ccd18263b0c09a82cf09e902462de81f9192a3012006c0c30496036c6398bdb001a3ca45f4849b092e123c6408075065200d40f08ea90176037c66681a70b7a31fc27a80510236024403480dd0ca5037e26682e6801b00cc0d8800d17d22fdc0fc80df199a2fb40f98f9517810036019800d191207e406f8ccd0426327a006c399006a00cc24c8ecb0d2619d433781b902ce025c00680e9023611742d185bd03dd06e60198ecb0d1a19540dc81f9199a3b0c5e641b98732125c7d480331d961a3c39c84d11efe3dac624851b200e32020d8c0db036206e424b8485090e0c1c0c942cf8b464182061c2ff12fe00cc1678bc9190230ac26982d1199a3b0c06181f31f0e3b5c34683ed17950bfe24b849b1de50b3e4bf82d1199a3b0c17f8bb7184a00dc167839b09960cd436b86d91d6a19545f082c90446305a17fc033242e1334761803309362f0c17381f30d1a19545e6850119120fbc1f383ed07822dea173c033178630940618ed685a3083463942cf89960e6c06190968497092c66242898d1a195465f424b84960a24019893300661264149c449087e2b3a148ccb317fa)) (q (ReplayFast.packedGroup 6 0x18541b28f6907a6084a1d1c48906f23f2403382c50c9a22741bc8453026e0dcc141801b08e60e443bf830b09820f4c1674353845e08341bc8fc900960dcc103889b045a019c2a685490bf617fc1a9869b0b1e0e4431485a1059e22721afc3a31a950c661af822d00ce08942a685fb09020c644518fa31a9a0f4c3c982ff0af10d4e1af822d00ce0894117854d0aa20c64451848707a60f342a2835300de17c4274489b841a229444d8225045a081c15f82bd11422a64454ce751bde344c72d8dcf09c2013c140853c914f06140be81b8914b226c15f82bd08c1228e2fd83190722157a44dc89b11252286845889f90f63a0244dc2bf040e083415e889a892312446a5487784da12c470c42c9910e21dc6ce82c91b7d10c6009843091370dcc18b845d2116045c213834f113622766f691a323161fdc270804f111614f244dcfc9030a032c0be80f5224606e244cc87b1539225e3e4903f08f520067b4802c8e2b20048bc906317b90b261408dc705923ad436b91e70e2907f627081fc912b25b45b983ef16ed224e106837891233f4c4f0888f8aea2e52152c10f054910062138400911b1f443b7488b8502133472f488992da0fb45bb48879b6e45a47214885859e3c8a407c80f05e70bcc17c82eb1659220608684350c321a6a407c80f155d15ce74b914d05c20b7c2b990bc90ff270c4e789db0daa276243ec5df07051a6e31086290d3521ee8a68e970ed10d562a583552186092c00c487784da45a470c46e784be44341c140558dce015204bd037012e01d46fe4875a06e025c03a8d9690e73934710826d1b9d21c63dd890907ce2912437c6210c5218b434d47798ef20982435c46510d33b741e448678fa21f2a222c3ef087a112c47740dd8f86111406e83ef13791f4650f91f285fb1e8c3ec87d105fa1eea432cfdd18811b6e2848f248703061c0bf83808a831b6c2a0481b895612d425b90590e9d179640d86a888f7179423d462b9a3618ac6a84863836a07043c3486196622d7c15b8ab690bf2dc415b8b329077013c270883a90bb341467b91e31a0513ce2798933155e0ac454a485b92b20adc4cb48598c8216a20f9cd7304d63852051c1f31062028a42bc0810b69138e271860490ab2c0c1548b4a82ef00340dc8177016600b2429c00d0372020401644f389e60aa415b8b0490a31314030484f8b3a3dda426c1d50e3d212e1588a929037028404d84c51e491846308881a8f532cfc3d48aa888170204205481b92662a441588aa6814707cc40d409d81460274262484981960b9a129c2530d21211e6a183a91c611c56691871519ad007600e80b7019d1e9681187a513a60aac57248458c7622043b5435b9846121208ac11506b521060eb876a8f57210489587ab12650d6e05a835a908724348b089008f2b1ffc3ca4841a2822cda36dc6db06691e0e0dd87828573210c15c884113b90ae615c82b516a10e3e5ca8e97071d210e4998aaf057626f2420c2b7140d20fe6d28f871c4d20f68b7844b089227ca41dcf1d0a0120e61df90ee8b17028404d858a906f0b4405348358176350a200c2cf080120ae4158989087e265a419ccff04d233d2418c21b098120be05d907712cd0d768c6835c905b0f94224843d172120ae224843d13190a4e1498932905324cc224844d13791fc671691691b551d6e71391691b49077e26781de8133293c04c844f0fe1026604c875b13c60bb44e847f1944e1fc2412c0490519205e40b8e368dcb13ac37248219d7e0b2240fc563093d20762ce82a290373e4c260401b803600748d0800c84cb033c1324819809246d240bd1f51b9d20562a283d49027423c5d348119ff62d02407caa105de2b6a406c2eb05f22c92404c3a91c811fc63f88b1305ea2d623ffc7ff16720bf451548059ada36741388df690070c243fe848890032d6c8318b308fff0be417b8a3c8ffb1bb41108c2285e72c3c1798b528ff72c2458f8ac08ff30fb45c947f7a31236fa3d1c7a30fee26641f38b968fef0f8c1f78986865f0cbc5548a1905f62b22377c5490ddd11961668464865f0cbc5a082fd14590cbe17b832e8feb38f41cf8d448fe3289c51947ef829a11a23f6c351070e13023d9c1b30f651fae2f8847a873b11b41f789f88317019c0c5839c8a6b18a429a47e990da11723f3c263221a0b9a3d1c99d17520f945cd40cf819e1e8a3f2c0c701e91f8e316861f0b81111649788e3088a24aa3f0c4cd1f2e07c23efc57715391f6e84484bb23a11de606980cf0ef2097a297c64b0b8114ae295852e820b0414778897707ca2df23eccacd238624a41f1892e87bb2f3c1ee47d785764422236c8f508da23b206ec44101b91f561eb83d5035a06ec31747d18eae0fbc1f1890d12a51f3e1f38a748f9b23ac4f883ef13dd1f2e563892707de2b123e4c4ab180d08d611a83ed17451f1e2a685bc8f8b192c2de46ef8a9a1bba0f3c2dd03ce0992247c4b5095a12ec2474053966a2ddc5b7805316351f0e3e1919714091f0e220913e820b04144ba479782b21e5a2dfc6210c2e16fa3e0cc6f184606da3dfc6290c4615e42a246ef8c961bba3dec3ef07ce2c9a3ddca4712160f9452447b98a8a0f6a3dbc4bb21f51ece0d581928f6310fc90c45f385fa17ca3c8c63b0be519ee0d68f2e8bc3074433d41278572049a287c4d11efd122e321848a80e3) (ReplayFast.packedGroup 6 0x15e62bc8e289143075c871489f87221e9a423c20906f1137634e82e480531244423802910ce119444f84d906da3acc1078011002a327426e489f88ca3b7471a84651dba1fdc44ec27704e635ca423c491044a219c8888ff4805322740798491045e211c26c8eb300220054433846510fe3b74130825d140200a47478369041d211e07989c110ce21fc423883c913b1234248813f1e1208948098ff510cd226e1a781048ae706642b98e3483e707cc7144899913e1baa448cd79073e346a446c50d0406083a431cab1057626fa417c37320ae083a396c0cf04b917ee500887e8aa73dd400d43e187da0f845cd8a4705f62d12206cdc9081a35a2292c1ad10c5124600d84d9205a006c1dd801b09b23acc00a84910aa614947ad87b722b2057c112822d045e157c2fd826307b211943ec46ef86a215741ea45fb8a3e12322cdc449087e2dfa248c551044a08b400d90410bf6124415f872d0abe005437744918bf6006c82082070aa20894116849106ce1cb400a859b057a157c377c25d0d731194433455f972a4442248c5ff0036410410685490aa20894116822f00161364153837710ce0414232834f06a243ac260888d21f20af4786824b1e32171c2af857908f6393437784910d711bbe7f684430dde20bc1f789708ddf0fa41f586ee911b2804445c86710ff39345528dce90ef0f641eb855d06c521ae2068e4a90bb0e7c3b9485195362ab454786d515550a0644582811b7d0d661ac83e907d6267239dc31504b90fce2f8847a86fb0df489c879887c70f8c4ad4235846a27b21a4c00106920fca19dc33b1f9d0936497893511fa093449046c58e76214436289b090a31cec8a38a7c804b009412f47d588921134236473d836e1f521f1c3e312b1126626a84990912058c39e847a80b3016405b455f879a157a2c2c7e90b0920be5c58b848c3b1874262816c90030f6408247f990a200b23facb6523f11f2e56f90a3152d1d664cb8759125d1e7e1f789a68f3b0fbc5064793943623f41f78a1c8efb05dc742876f87da0fa44b34759933224fc65689488e2b24cc49a891f11c60acc49746f5964632b45c446ef9216264c4c5915312951b16221844f13551ae648b8991127e26244ca8949132e175c31f85570d711aae32085ac8d3702ec77b46998ece0a3436280f686bf0d7c721465d81e647b2327c0370082337231dc09b014218760ed85090e6916866648e8120ad166e22e858511320b12213c42708090f7e09a8f8e820b041430e83de8b0b1d6422e45798f4228941f482c88a3f06d40d6819289d30c540cc42eba3e20bac17c89d0865705b440041998656284c514819887c70f8c1f78952865728a41958a1289630f9c5a1446d88da27dc1f38a0487bf1fe44c083df130511ce1e6837287470fbc8318ab087232d3c1f6895886b326641f68ba886a743cc31d864517590c66059869885931f2c3d08a2507de23fc4a841a78b0a04ea0bbc96116b9014e1ac877c8037083444d801b00a608b4164817705860a9c43581a682ef0b24161812b0262014c00d889b045a019c11282a7040e069c0bb83190c9a22a45b59209086a1884314862d0b36165c35580190cba1234242879f1fe21cc44534319845a019c112854d0aa215242ff831916d621cc44891111fa50c66437843482ef0894116822f0ae621ec4398b6b02ee19743fd8e51110e352c7218de509c20fa428f417792c6033411682250ae6019c2a685510a9217fc8bc886f1f9e0d6432783fb090e05f4076817706320bac63b4319928a41e458c41a792662af40d38aa68593226c00d8053045a019c112822f0a6e0a9c16285bf040e1bbc188886b01e622445ca88730ff61e746a58e4320ee20bc1d483ef10b9014e029813500360834112822d045e081c164889d0ae621ec3fd84651a9640cc6834283891a313c18c405391360b2400d820d044a08b41038052838b224490e4053887614dc15381c507320bf4029921d0ae60a0a029c7fb00a61e741f79063129d0c4655f892507de2af217ec795110d0b2600d855103890a0e448889c838b10ec153871480370894117820d0036059c0e28be7183232345fc83a923ce45a436f8c871b39071600d889b041a0de41b983450876081c112822d045e14dc17e8353076a11fc1418135026e114c5b2900123ee071412e8464850711fc1bc8373068a10ec16285bb0b6e11441648b6505060716153889d07ee15cc17f81c50622203c56d8ad3199e2aba188c24f20c61274555819b15590b2615380db08620614448817d001a487418880b707a60f140e185cb05921bd4831887f156a4144555435386f210ec1b982a7090a1f243db8c4f1d2e097c18c82c508a20d4c232888c86a7121474b825f189e10ec0c2800d06ca0c441e283cf111a0b26164877b096221dc3fa4319826a171a17ec01b113608341bc843b06e6081c112822d054e15442ff82fd058a16dc2288319030a0a0c44642fd803612041068379040e08b41178135026e114c80084031139006e10683790876081c112822d1f92006c0e08631191a0d4c1cc8551076a45a41ec82fd18390d4e0b48c8d054e0a0c1d4876e8507119443d889c803708bc10683791f92012c1b98207113608b4033822506a61234244854f0a963a5c1d1845708a2077400d889c842701bc12e401b8b760a0c00d84730722))))) (q (q (q (ReplayFast.packedGroup 6 0x1e1a393c92301c6239a068c0d1037105ce18c85b48173067405c81728dc71b8c6a7470b9b62169c6e94705829a3d2a11cc21103ee08e20cfc5810b9e0fe480787050e0e1c2c393819f1e8d21565b790631669211e59d89ef056a2b12192ccab064a2fba41fc2af056a2a4a410d0ff0ed5207601a8c3e902303b407581eb005a176442b405d885a0172371c6e31aa12036325880910fa15ba08cccf1023e359202ec05d0231145e2b185168853117489b846081a310a40684327864e0144866415789e60a4c224815686b738bc1ad48098c36188c30242d585aa1cb23efc7df1b9d1fd6106813e8fbf46446df47d589a218d23e5c6010c991f1e25584a08f7b177c2b747bb90da1baa29fc4c90ac614fc5e045e79c4a37541388d808287179c0a144dd80ce1372329c65304c11ede6498c0f08b11e3e3ef86ea8ee32ac47988ad68eaf08d421c473b99ea09b467f471585520adc58346bf956213be2778a968d5333ec7858d088ca7443423d46359ba617fe26684c91ba917d63138604819f06e406780848933096424c458f84b2163c0e7895881b306ec06c83188b7b2034408458f84b212644ee455f92a2418c4ba45498f1e20246a444f19fa21afa1a4c0bb0691135643989e110fd12c61a7881487c70f8c85283ef0961126e3d88ba08933075c329447b8e76126a1dac92320c624ba1aac22d00510d464ba844312e10cd61b383d6865718dc2f742eb8ba22caa126c351155d022607580b2805f43e41624029892202241dd8029005e0a0204cc80f08960baa044c02f050200a42a8822f005e0a0404c80290a9e152c112800b049a083c427850d09aa002c01483711e120e6433d9027027e0ed4044832b0a120174453432b8912126423d838f03320fec1498e3e850314542e2424d805e211a04bc0f30ece3df4278402f8656115c28a82250a6e002c2a4802f09123a5c21d819901e6124c2fa824d1e620d52017c55f0656145432d802f09261fd43ec402f865614542b58225172a157c0b3800b0a96153c2de863507760a042c783b50732152432d845708a208bc06d84310bfe0e3c744811303da00bc10783731ea60f1404b8dbf066a1b7c33888750d52347a04bd16903e21a4c3378687012e3512343c2731c6117fe1408399087608bc112853700161f641e283d903761c5401785f50d0e36742ff86a9866a20846e346879f0e17fe86a81d304b226da2afc32b0a2a15ac112855f001614542a487b710ce124c82c8e888a9315242ff87c68beb24bc4de81cf15b62abc550880f0d0d0cae117832a8a8f0d9c3b8438f9fea124a0f3c547071d021604281e68bc30aec2f0441f816a3eca029c55d00a507b60f6841e8b2707a42c945e980ce17d22b9c1630bd10cae01483bb044a00a42a883990656122474b8199110d0cae0148099003608942a7854b08a6002c35480ed01d605f409687150a1a08242b9884f06563fd43ec4715844a153c417820f0e2a3fe40bc47158a96207410b820300311a763ea89848cbb083c82b837689ab13540d245c98926172474440d589262784744409980520e6406a83bb09221c54112854f0aa2002c1bc850d0eae1a7404c865c8d3b002c014854f09220e641dd80190d3a0b8412b89c10b391d5e2b988291402124c44c8ff48e2b205c3ab87f08ae71a745ca43a395c61ef449b42158f7621c41f7890681ab00a41dd80d5003600a42a8843b073215cc3ab883f0746006c2a882250016085490e885507321d5c41f880f12661c540eb83ef0f952156375845c8eaf24cc15c90af07de218a2b9c02901aa006c0058e8901e608560658225042a2784447825c842b153c00d85510c9a08544468018842b0c5c065825704961f9c10a845c8747210c1d1875686ab0fbc55840d580521544326822f044a006c24983990016012c22e83550a1a0dac104801919263fbc4e0883f0ae61f6471a87b3022a03541954355803620bc1b9831706aa1baa3bfc78305411dee18c83d88dab098412f80d31e3115365508ad3159e1b5454a4471857a46aa0bcc209219100a62488028816707dc0028178805300a42a680b30ef6193407580ed03b605f424290310f6e1f2400591771e3e225c26a8379041e04b40fb800503720a4423883191fba1dfa3bdc00b0bc916c618c81048a9b219c05987b709f23a2482c87c9001600a41128b950d3a136474b822f0a9a10c48238d3f0b3b36c48b48e308a9b153401480b30f6e13e474490590f92002c112822f172a1a7426c80f9086211d41af82730ef515e65648aa905de2a7a2a6c933215e218c1f680f889f3219c249c493113a36dc13a8d68892738a42d88db08167124405942358c3221ba059c02910ce002c74482350bca08947d180b2846b00a44338e89092613e440b82251f461da47fa8e81046913e6249802910ce3a2408282251f463fd4240845d069e1fa2249c02910ce04147f68493102e08bc28f87b31eca3d0a249c02910ce3a24082800b045e15342a484810f6617fc22e914d10de457a0abc43d10a902ce07580ed03b641647e98217062e055c24985ff01661f9a1a8c1d7124500a62488029113e38a4421875707d60cba014c49110ce0414744800b005215242a6835104ae15e21a8c59d09821514286820306a213e2452c0f905720fac85745798af2227e4338fed056e227c451d149229d) (q (ReplayFast.packedGroup 6 0x169c6be90170d1a195434986670d161b84266803101762ffc76c8d7702360d9c3d5403b9afe35a480b86930cde060c68d837b0075037e03a80310176037c84e4289851235c2198cd7f0306346c6b48269a02e013634686550099060e0c182691afd0a2610382131ad1060e0238289165236041118d6d1ad214745f5839903050a266bf82891aee0d9c6be822f1ad217fc80b82130d1a19548e482071ae10a266bf82891ad10c9e7d08ec68077022c6bc8891007602ec670404d899a158c1d5833d009909a62b18fbb1b01084e6b5804f04260e9468d42139ad613841098d811f7e2f32109cd6b04263eec6ba4213a2d20b8468d83a7045e36020fac269000100962468489075e3b7401286af0425062e039832681bf3ad43708051078e037c1a540cd89861d5a048c6d70dbe1b6434b86690a0500b6115818d005a323461a83b90c3e000463b826d09a6010c11781f50ca21d92016c331005a04d40c683bd107100b60168cd5077a0efa016c02d0016131400281f7008a029404d861d020900b62628cc1012206f431680450316280421a837d086e03341ab809b0059131602290aa81230cc416180908947029408243318662128c1a087e2866300140fb820f037a06bc31683411982050440c8e7b14010bae101884e83cf0bac198415d860205720e2c1db038a079c161813d06b7076c005830123ee3cdc05084c4865b31a408481db001618ec8fb41c585860cb40f38e9506020712196c1db03ce03b410c82298016161a0f3c159062a002c22a8783045203ac07685b50632063c1ad81e7080a1abc242864b1f46204402b8c0f0ca508a63c1845503b60c048fb835b080a0cb40f386af090a177c7d182290add0cb600581db06023cdc8fb80a1098a0cb422a878306b6101422b831904b615742928c51090914960ac864b0902177c29985248abb186c311855d07a217a4626478383b6002c3c1879903f202748fb47998f060c045b2478388ae056418a81db001604b409a80eb01da16d418c818d0f06204420580570436089403b8819041d1e0e0058301026a2e542f1856a8a4b14941ea46db8ac636b22dbcd931b5e32646d4445f8b6e117a29ec619052e11ea0cdc43d07f2066c7a843b7826604b441b439b8f0614d415142cb8596332208ec4e1099a013c29e40019b4600046ed811d1c4633fc027839b1a760e9605d90f68737368c08e8e230002376c2708cff045e405c712868d0caa2f321a6c22d1d11047608e839b1c350b861d480bb214d04760008ddb19fe013c6d18035023a0b8470c84d7076e01ac33086630dc21a341d28e1d069a39f4712901d1a750ede08e82e11c320d0471084d719fe368c01a80011bb602ec69d820d1c1a413c33086e1074a39f470e42e19b460b8408e439b9b4604741cd8e1905c30b848b4439b823a135c1b484a085c30e6c1d48e1d076e34ea08ecda31ade00fc0008ddb041a383467f811d04ee3b54143400199fe0b8410380011c190b8617082091c4634ec11785631c490b8617082091c46368c1038e0d19fe405c349868d0dba19544008d3b093e08ac744886285131334144901685c3046c1048e2303d2368c1038e0d19fe00d480b86930cce302470d805f20ae0b2c664810b1efa0d5431080011a7608ac1118e1510da0b840cc809b0db5000605d8da30412388c80b86930dba199c85d8e1b0f3238840908000900308247118da3099a47247108799197e386a3cccda30412388c26682cb19920d9c3cc47f181763bf47b891c68a2f00c426480bb0a2d1fa626783a70a811e668f38e188a3f132428087371d8d0f7e020803d1a3500a61c08029010202d41838483090221b429783df08762804414883d0a3e22b403380a1013606343cc8edd0fd10f7e1c08e37060e00a405a886d0a5e1174230848301020f7a3f4c1f30cfb40146b8451f8876314c5004381870247ac12284830a3e40f441f83ef11d5147e1c091eb07d209121c0c31700520204183851f0cfa118422e86eb022e167c0898483090203e43f4834f070214a4119467d816a17ee32585950b81147e05a91ef010202d41bc87aa87bf226c1b9435d86aa1df2040c08106aa21ba040c3070906147c7ad84ad009244ec0be818506ba08cc05a80670bf606ec0e0808115da38bc06581ed10a6015c1bb83df041d17ee183880909060d742fd82328beb229c74885f48a3f0c1c404835d0a3d17ee836880086bb0c1c24184811012215c7c484ad1dce0d741b383d502090d761ae8307031a21b424080b500ce41a42fd8a010cfa10d48a68465105117ee1838483031a222a1aec3070906120442b84ad1dce3e240c6880906ba142e1ea83d906ce3de205ac307016a061c0c6809b0142019c43a8307005202d40c684e310da1204241886700ce1194249914d0efa0b1443e8e810bf502d61838029016a138e033864b0a16144427140b580520c1c40480b50a3f147c119906d07b20d762418104816b0c1c014823320da21b424088090906019c82688970376020408280b50a1235041ea80f9107a13ac3f88ae108c20d7479384348fe30dac10687f0912f0c1c0148483046641b44048800910f1c54563487d86d6117433e843890f3228c59d4875898a46a2190c259064121c6241877c8053154418380290ef921be2a88f7490db186443c4857814a028475947878856) (ReplayFast.packedGroup 6 0x38407389b88daf03840718a168dab0d5411942d1808a0b4441c46ab806a337a13bc27700751a6602b805a833f1f644c282b707c50316062819e8d13031482a4685818a3f62338c0c50d0919be06287608cc703143924091809e1384048465981da06fa329c10b037d194618c89628c771fec90e8794899f1044076831885a3029c095813105a100f601e84cf175d18e62e88b0c819f0d5410d823280b7016c10080ce8c6334841d58dae8c5b00ec4358e4c8c4f09744b7825e8c4b115c14041938442088c3cb81928c3f08341bb461d83b6002c79b87348c3737a4036455386aa15442a946158da646b2302c1db1dd517fe6d88271807609c4000452789a236c2002c0050a4d099600282648b7b00143f243b7800a0eda205c005081516d600287868b4f0014406458f800a20422c3c00510490b5600282d48af300143bb4569800a1cb22b2c0050dcd033e00280ce8abb00144424401800a1002295c005114d148600288808a37001434c4507800a2122280c0050ad1028e00280a289d3001437244d9800a14aa266c0050b69132e0028624886f001430a4411800a15920f7c00503dd0036002800c870700141c1430f800a0c3a185c00506150bfe00282fe85cf001417342d1800a0b42148c00505210a36002828c859f0014755424b800a092a063c005018d070e00281c2837300140dc40d1800a0342011c005221a0b3a00ec0050fce008c00e43b18daa3d121bfc0131d5d0d1e1048c0e864b00145dd80b70fc909be137803a82e7001407580ed02fa05ca18bcb87062e2bea0fec4cd03f90c5e37a8ac4838307240e58950837f00140ed8506837b0d148b341af8c460dfa0b4c411007501e682b8e811ea501ae1aa902e80671c2c6e7402f9f6a41c2016c52100f100160b480050c62070401683af0a3500b63be8005986a06bc0b48005006600b40de836d027633043168369086e06fa002c06b006608ac00286270c3e1812002c00503ee083c019802d176601ac0b48005062e0c9426683dd0b460b14017811b06ce319c2654325806608ac0168c0b18ea09e42748315814a219a035c0331f7605a2019c35500d600cc0028bf5062a2fcc2708bcd0e661a5480b8bde862b01ac0b4836d041a2f9481385a680d700cc002804f00620d5418a820d017601ac33486630e661a341928cc7203a30ba192c005009e138487b8bcd18610c560b481bd0c5a19641b4836d0a2a10dc6609027140100ce0b48005062a00cc1b48bd1176213841aa8bd3075613242b185010a3e1cbc5dc8739036e0cfc5e3403397620c5419281b7044a00145e28bc700662f4a192cbc51772070431883db02d2001442e8bc7064a0db45e8834717a60eac64c434782d213641d8834718f90c960de862d198210dc1bb820d0a2a0c9450044cb976a2f445e98bc5176631aa1cac04f0fe10c96810816885c30ebc1ca422f8b061aaa0b4c2e1045e05a41168bd282d30b845da8169050a3232170c169191a157460c822f05c215e400284e1009e0c5c116858718620eb45ea8689004d0b861708004845f32342ae83250b1e006c1178c1b18da2f940218c850d261b74265458f854e15e62ae86588997132c8f342e185c230ba192c32502d305a40168bf8864b0c542bc81b7191a022c1929169186915e604582328abb30d42ae8bf9041a163c64684d30af22efc5de921b0d261b748f38c8c8b4f0c5c4e085150f4915e66468c350af215741428bf88b1f32342c3c2e1000915e6646855d186a08b40028bf505c22f4a2aec08b005a05a22a3c3db042915060a1836d0c690ca618c83d680f30ca403c8fc68a7b110c3e944798e721954768415582aa11e48e28e9280d302ec01886690ce230b40344533875e1f02296c5570479149e15f846f0c29037e02880de83bf01cc0ef4525875635621cac3951d66004c00a87da8a3b14b427345038aa20d72262c6290a790e06153838081a712642c7408581a60212261c1d9114112e6880877e83d7133c2a040a383d6214a033c0670145129e8bf8d12878f12e440d43bb8b9e119a1dcc5bd0af1015602a904a876734848b48d3c874b0aa449d41d383a6112c3b5437d858617121abc0491d3d069628981a486973a3c260820304c1007e0ea801e867b279c47483ef13d10cc659983ef16690a261c783108427084c323863d1719084e59e86391681060e1e1877c82bf221c59e403b82be360401d8d75074e35a401d91691ae9057e6b4803b1aea08bc8b483a91a3500ee144803b19c2057c1b48d7700a20db46be8d71024235a40c184a71039060e0c1822f1a35060e01d815f06d235dc6b8836d1afa33846b4803523b2198c3468051017640746c0822d092644c20afcd69007633840af8d7d0306129c1448d71024208246338d6a83070eec0c1415f83060ebc01d84d7066235dc2a383c509d642841448d71042633846bc833d09520d2c68d80310176057c11684930d210d2e8db803a867b082401d433183060e6401d8ce109ae01441988d7901be2c8468d433199c2060c1d98d1b01760ec46c08051238e198c346901d1ad10a26106803a842700ec10684970076084c8da81830022135c4b183f108aa0ebc43b42138fea00ea0c1d0430075057e3788d80807733846bf8d69042607a40c18d1b0662360414482a709b200ec6bc852702be08b43e284931266))) (q (q (ReplayFast.packedGroup 6 0x1b54326851d0816163c2ae8061036a019c10f8531036e123c626414181d603b40058651016a050407681db099a1734167822909d2258c84283d7071a12120a0c1b302b205ec0ed820d041205043db828888f70e9c8f0446d85860a02178c2f10a691086276859087730afc23643b788821bd21d8c4d11d8d0d863108360874b09d433e434b80861aaa16fcb9502b215d416f41e983d20d2a04bc629012d0e460fa8e3086c318642da4351806e1fa205cc1c901710cfe02283b682270344173811280ff11ec14d807e84d700ec000826b0bfd0c866a181f51a5d0a663248f3b0e421b4c1904259823e00ea11cc35112f1086e1d2894e81f313cc1f7815e819f005c1538049008a036c07680f9019e08e412c80ab07de0d8414c8311137a1454361833f06e610ec567847f1eb20d1407f8ad304360fe43a186a48533034c1c082b5053228247b086cd08fe1cfc9108a0286c32ccc4ee85150d860cfc1b9843b169211fc1a285b7169909661c082a706c209644ac895f11ce112c0e9894f0e36145419f86ff12aa11fc8a883f912ad0d8649a88e3062224bc22581d30a2a0cfc1b9871b125611fc1a2870701fe10841fc892c84b30ad447c88f305f23cc4474843b0d8508e61b082590472244a12cc3ef04b2299a1b0c90f07de2962175c3e713f50a6650482f9137909664d682b514b108e615a88e0819f0e0415380cf16ae29a44ad80ab13be2d3c0e98717166a1a8c7ac821a819f0e0415380cf056a2b7c52d893101562b5c4cd81d305d21c5c35183110437145436a8239041d033e47a8a0d137e033c31e82f9235a1b4438e8a050ed610ec361833c81f303b407c81cfa15a1f5c4df82b7141503e6076808fa15e0fbc15c4017854e0d840478209002e03b485789c101f2324c1f690ad0fae26fc50587b113fd033e0ea81cf13bd005e00b808f04120a9c07980cf1eee07067a0859920b1033e1b08feb019e07040afc15f04b107060e082b705520fb457e40cf9fd624cc35f80cf03830fb43d440cf85620fb45494017802e0c0c2464017811e0d841538049008a033c0798017038208942a441c184661b5414c87c915c20bac1d84017819e023c1048361054e011400b81c11eee0bac30c86210b3217a414c821b034a1e5214cc2330daa46e20e0cfeb03820fb412ccaeb15620ab45aa41c187da057e38a84ee819f023c1048361054e011400b86f101e60e440e088610daa033c2898211109e1ea40af8feb0c8e3c0c35186cb063e0bdc4258932811f0a641b080f905320964153820f06c201240228017002a004407683b9091a140c119808f04361ff426d834a811f03b4164808e877303b4243439194e6299415b8a5685330a9c1dc82590722083c02480450efa0d5436a852906f20dcc6a08133079e1f0414c81b687230d84452417f863e3d840bf425984b23d64076848c84b30ba41b08303060e023e06d85070b82036c1c882590e461b44340873702523d3404789488e6f292c15b8a1a8e470c7c7b088128d730fb45a745c191461ae443345078de21e9c2e085070d730adc7f645c1967e42e458543b9854e01242e0436180920a9c1b083b90b8320bc3be45918b2214ba1dcc5150ef90d8635c82a706c2082428a8c93181e116a1b0c2a70b2a1704153820f04061ae421d8049008a004430b864b0e6e1d44079877d06aa0dcc26d8361077235047ac8c4f030a0f3c39186d4877303cc4238f31008a005c00a801105d20ee474580cf06951d4622b877c84b3072c0ec81d504b203b448447378d721df4451845712b22d3c1f688468e4706dc14c91d48d8714541bc46b9854e0a043be4507958a2aa44938a9f0c92052c3d642a18c421b0c28382a08c9f448c28d45f1866e0dba2e6c12b026206e2194c00b06510d861b0845106c916de07f83f921fa1082203c0ff0609008e011840685b30b64391457d88c238da2b6c63d17f6488229ac14b1fa912e629a84b88a030f9c5ce44f9870e2052259c8fd126a102449044758f7e1dea078c13501e111b628a85fa877f3fdc5ba439d88c2402471b439389860c8c517433f88a21712173c6190c4218a45ca82e684eb09d401d42e189c22f3439b833e85b315f42e686370cc615b2132c39d08d908c640e85271c7506461c28bd8830f010c327403f808200fc772417f8c8618f45d640f181963fca06cc5b71b59035e2dd864c81a30974447826080ff070c16c82e680f701ec243807b0102121203dc0d10322063475c84b3008e1cd403d810507aa0ca43118c4101ae1ae203dc04700fe01ec068819104463a5c0bf8187031a3ae425984ad1d761cd423a839305c20f4406c80f104be2a7422e843709f1043e5c683ef171103c6238825e80ff01fc7c48335020901fe75d80d10a02064402382231d2e061c0c68eb9096601fc08782650d71034675c84b31d76011c7c49053014e08c41df85f100f61d4406880f08ea303c478f845303b900b60f2802c8e6b0d9c3be45e384f200ea026c04d20390c3e2f1830e8e5f0f0c6a086f08e5b3a9476342eb801612ac25a82ea853b43ac14e47259f921192385c44910411b6636c82771a011b66673907f19b91b5e36b86d91345001e05d84d120ba1d44349800717ad1bd607f90d28de328fc48283ef14811b9e2f18f12835306a4840459b8b362e0c21e8b868dcb10146498edc8db3) (ReplayFast.packedGroup 6 0xfe01f8d60859f2dc459b8b1d1e9e28ea151c0f30266031a14fc45123390a4622b846c851f116c71b42898da246b213ac10d0ed9072e215845e8297052c15a81cb05ee03f412184bf063a181c30487dd05e109be0118f2484cf008c750415b887e056a126c50500460d5a124c4d706d24692118c64b09c63eaa114c64b0586107210fc58909ca1092074c0230d8101061df896a80131a5436380410cee03a4004866900da33d20fcc02307810776011813e83832e044b883ef16fd06fe15b86ac836f0bec2b6417d9d42008c7c7417b8976095c10f4173826207720b6c02318d1037e1cf80de82c30ea4824415b905620b42808b8e82af355c1d68e5a82ab138426f8dea8283134473c413b88a61012095c0cb1fe6008c07b41138b8a24ca081c4e10a3d03e67b982491edd03b6382860b076d03ae01185e48037006c4ac80a50d722cea061c0231c91006e00d80c316a6120c3018b3b010241ea061c0c30046392459940c3955e030c00d802303b62d441808b0f195a46ac57440c380362abc0618b53057a2ba41618b51195a0c0458740c3860e006e55780230b8e076c7aa80c309062cec04080eb200209d4137801b1c6a154c07682bd04b903b665d8102803705542bb8d4100360e92075c48306be055479940c38046171c0ad81db20023d5478682f3169a2c3c01180c308aa2d2420183f91c95030e5a985d716a23c5c3aa86bb1dc20904232408996220222058c4a71a19028e22190031e7a14f2050c1db20322daa030c02303b604ec30e80a10f65016e7ed8f768047002c07580ed00b604ac295831902fa40d40c782bd026a0b0c03081db092208cc05180b1090611fc81a82331ffe1934011843307860ddc2508b6b095e135406140b181da03ac02d812b0a56002c2d8409b83820a8a02dc06100b60df402d8457001605cc4b1408995620bbc551405f8c2a1d7a02dc0eb01da076c005809b01f207dc0ab81410876016c879805f02f6022455e892f155e29648bb8acf0b0246f427982010ca61764284858f0632020c56580b10b96173c2e88ad315421bb412b90e0811310ec0fb808912460934529876b0156330c422871705d2172c30685cf0ba21a8c5568a9b047e056c7d640898876076404490830c162112044c1d9087607dc07580ed00160ac404481b50632015c2fc81130fe6330c422892105d23ec2089c1d90fe61dac66188450e2e0ba42e5860d0d462e5432f8a50811304b421d80ed03b6002c0df81f9040210bc546405f8136016c0a080f9011210ec0ab81f701d603b40ed800b045245dc089816100be257c14f8aef0402194c18c83e5168d017e04d8141087603e4044805b03b607dc0ab805f045245dc089816100c20adc08d8e331a0238e46a18051006201b433086e107fe40aa0b0cb53133205b48de8ba08227076c04d80f903ee055c0a0843b0112016c11491770226058415b83551c7505860a0843b0136016c879812d02ae03e40fb80eb01da002c5338b490b02058410086530bb214242c7831901062d0c2ac81b70eaa46ec5a688651fba438420284bb095e1d3a0dbca670626198c34285cf161e2d343768e8f0ae505862c084f315d2404484c411380b6076c04d80f903ee055c0a0843b011208a48bb90f30462044c4aa858102c224e47f5901107950586489831301d603b400582010ca61764284858f0632020c4a9855902c217bc39f866e82c3172c2e785d112ae0a244a14113813603e40ab81410876016c11890f301d603b406d800b03ae210466188450e360ba430585cb0dfe1d242d6841504ce0fdc00081b701a2044c5ca86530a1218e404181608513438474786ec845308a459c896d056e0a7a114c2290462253c531884103ae1c5c42286a30c1a197a118c1d90e3d08a6599884d12cd016e0a0843b013624cc02d8b3716e22de417c8f3080b7063c4998141025a03e4044805b1d1106de0ed86990b1d016e07580ed03b6002c4c283190daa016c0df414180be01840ed8eeb06ee05020abc15700be14dc08d8e331a0201441188db082f7055c07c809b02f6257c6808089106905ee0bd809b03b606dc56d8b73133245dc24d41b782f611240ab906282f7055c04d81db16f22d645d59177174a10f4831416d95b62d4c15b8baa82af03e40ab800b01d603b410086530632067a0abc05f0136018406d81db0c223fac279917703ae0d4c0ab90d506660dca0acc66d1441017e03081db00be45dc0b6820e80bf03e40ac80ed03b6042c27b800b00be1764148415981d603b4005805f02b23d4a0a0c45916d646bc0a0416d9992043407580ed0016017c8e081598632196204dc09b01f30184107409b81363a5407c80eb01da002c3db8459040217642c784cf1f4619ca04dc0eb01da002c04d815908b205b40bd84cf12c505ee22c800b0bb204544b1416d88b205f482b812d03b6002c14884ab096a12dc3ab84811e4d056604d81db1dd62dac0a0c6111c6d026e030809b041e03e6044812d06aa0c1c36a858f00ae17d204dc06101020de2030c14103b608348bb80610cf603b411491af0a2a026c0ac80f91fa61de4180821905bd05660338e3681f30a4c41580f9051e0c8205ac3890785019e07c8fea80c304b40a0820900c203ac076800b063205b40df4061831e050428a812d0682114c251820906d6144c28681db016a)) (q (ReplayFast.packedGroup 6 0x8d418f42d582fa0422062c6370b020312168c30118450a86558892307de2aba062c5cf018a02548c34299920228bc1f78a30847b155411e423186220ee422b8451087601c4174823110ce11f414c83d910a108c604e835e81730c1c038c64b04620a9c24882bf0bba15bc43684e30bbe41a421d80b900e20a6411882bf0922169c23282a1031a08c424882c3086215bc2ef85db1f3d0a8611884910ade02e403882bf10da138c834843b0bbe169c32585dd054e061c14cc85120c6153205cc23110e20b0c05c4231813a08c200fc01f12ad042e0ed917280b7042c02d40a38c82028a0d3c11b034d0a2e0d6864e8273185c09c410f86b2043a130c0230659002e183800a84af14dc3ea4107895a041a129c18d05a10896011835a8407008c19f41b3879636820d8c09d1e01069e2258298830f1c94744416d85ea06c209cc6230541043e087897a821320cc68040c58c6e0312083c4bb090902860ed80231ef231c423f82ff01420efc1e440a1820e083405082071a26373c73a811d1bdd041e10682c3090619340ed847f00463de463882ff090605b43d981090216041c1bb8379066e0ebc19c81a705aa11d41458775226a070c16d85ea822724bc17c8998813b0d742a8801880d70c8c2618187072500661aa801880bf10143fb401f87f2255200cc311002a10ec00c87ff004214dc19888951e62191c231805f12cd00661ae801f00320cc200fc4910046076c09c809d045a1eca00cc01906ba0cf415a822d092238a43fd854b044a2e5416f84110ad5006624883310806007c5bc82f90031007e0358491080608b484988890b3900661168e28802b00641aa8015092208b4744822509f614dc0108aa714aa24940d9801e80330d541168019044a005424881130367140c31d401989220d3400ac01904060d543d284910032005413084b7095e089412e822d04060d5476e857109ba06cc21a82468407006400a826104ba12bc25b84911e12089411684dc802b0d5400a91b10196006443441ab897a09dc6b1401986aa0d74248854f003208242548c93036606ac0dd84e90406170c1a5420386ba153c129401986ba154411684910b8a0e94101801904ae1fec2e9804086970f6c4b143318662253a155cadf143a1024551425387e2258a114c69104a60ad41558938843708a410d41ed862602ac3384069817601a437c83f48353008c0f687af0192406a0c3c1d5121100fe0c3834b007d002e00581a882f7002c0bd42f180160bc224dc00b0ff1123e00584b8890b002c27c447b80161b9a187c00b061d11d6005847481d7002c07541a580160692066c00b01990a9600582a48737002c1cd447980161faa1f9c00b07e50c66005831888bf002c29041a78016069a11ac00b0469115600587ec813b002c04e444d8016213a21bc00b1029105e00587b883df002c0f7401980160062208c00b0c250e3600585d880e3002c038431f801616ca18dc00b0a890bde00584c0851f0dec1dd4247848e0a3a154c12b1d11099e1b6820e8453008419883ef05522bca0f5c5630d1e11e434641a981d600a209ec64306a60c6c367874920062c0449e83e515fd04061209156814310ec01180a0817303cc1c6408d88823be2010c13d16de008405c8b35011a2ddc831843d04522da2046c02116de2cd477186cd0e7e1b44340871d0d9e1bfc05c813d12d20fac3248437108210ec21e8b6921b20fdc3028a3905ee2afc07385f30252118c20b8519011a07aa05cc02104ce27a2010c02113d22cd415a8abe80432dbc09e843700420714011887116362ddc59a82ef1e6210ec21e867b035210445b4402196de28e44b481d7027a10dc59a86490efa258c17b8f31063e10ec21e86d116d21a0408680b90cf62afc1548fe315ea2db40108e9903ee29b42aa810085ef2cd451c82f7157d04f65ba813d14722cd45b78449217e2afa09ecb7516de112442a8611089a10dc0ed8023021604f457c87b6889b44bc5ba843713d243442268b77166a115417c8abe88ab27a418d81d122163052226c3810af910de55f82a716de2cd477186d10e3a10dc7de89e8886f113451c82a716de2cd477186cd0e7e1b4438e843710e22dda226c2a716de2cd477186d10e3a02f41338b75058627a221bc96916de075c17c87910f0a17445ba81c5163510ce1fb87ee8817102c298862f086d0b6629c82d8885f158c23d442b92060fbc51c407b877a01ea089c5d3022510966da8e4f1a8e001c68241e7a0c6079a20ec1eb081b1294291412b809204aa201c041056e0c421eccf3104890c962188324867712dc10189e082b72614005815b089a0cec13243a58922083a0f9c49120820e9411681f287970d542818225045a18ec6cf4077891e01da1e0c903129e25b407c8964877f0b0c1e08515077d0f061df84570b890efe1df85c5077e135c250813e877f11541df8341092e46d40089043075e21dc4b143bf88aa258c1e084970cb60efc1ed83af0e690f06250913b09560ebc32d91a6877f0f648d387c7092d0e7e2068dce82d305a46e7438d8dae00ea1afc3030f790d5e07980e10075099e5b7844b10a9098e024826682f705ec418826286a70c6c3678749091505a60b48dbe82af055c319427981c600ea05ac03b04f233d204fc09f01690bce2ad83d881c3269407080e314350bc625d83870961) (ReplayFast.packedGroup 6 0x1a8c384802b15a204941fc819b076e119c7a380550c1e1a840ce823f14b50226499807500e22b7c3ec831100123d7c368871d1262075c3b5899b087a26fc13a8ad080eb1f64188800905d20a84044830706062874551807512663bb44df82750ee210f4568407580120a8432482e912620a240448307143a01d4004408985d2002449881d715be0224499808d01271b4438e8784811b05fc150408995be0a8417487d90622002404482751ebe2b44368871d0186287421e841a811326fc00482a105d2266a03ac71d0179003e174807115be0bec04481c51439002656b800381261b4400186c90011000e188800312660a440464009801e1e4c001893300120fbc15087d90622219c1bd838515a603e456d87ef046201d2046c00907de000c499800f01c226f404986cb0d461b3c38386790da21e4c15081d5061a208c41387d9062229642ab80ab0cbe022c56780dd01fe023410f812302a20abc03280631fc2051c8584093801e1e4c00483ef0542000c4998f731ec62b6c1748070801f000c499800907de0a840ea87d90622219c04e83e707da003c52c80c3017202944de8adb078611fc19c833715a6173c0498075012a119c87486a11fca0a9c14040958aae027438787130d4e1b4c781865f0ea608440fb82a707360912049c867013a029423f8ad306220f0c19b83390fb229643778451066a0d9c567831907aa03fc311815d04da1d040a981ec801f000c499800907de1f64188886707ce0dec1c28ad301722b6c2e78a590aae030c049843b08a22b3c1fc84670e1a1c3c38386a7024a003c02a865e8127000c499831100120fbc52c87d910ce0e1456980b915b6173c1bd82a103aa01d4233870f0e261a9c3698f0305a61d4c7b0821115420a9c174847b172901d61fb83f90dee2b3a007cacf137a03742dc4009800624cc4928009126a192c11888670fb224bc23e84830c8a24b43c9807512561db413a800f01f60d741538f5680eb24bc21e8f3b0e361c5c3838709024a03b448f82c111c50026004892d124a000c49988670fb20e1403a808b8eda06ec7b3407590ce002449687d9125e0e14495843d05423cc417482ef18222482004c925000624cc3ec892f001209d4495888301861e4a015c4510eda1bdc1a781bb07ee0a3c1eb4009925e0d740e9871708961f641e285cf124a000c49982a1076a08a4157890f00120a7c49540098e121a8c1fc819b08d601540ce852c800700ac497831110ce18fc224810d125a000c1998339066e002449a85cf00ea24ac2c083f9012a104c19587010ac61d3442c40758fb20c44433834f05e2421411a80cd22360fdc1ae84130dfa074a004c311066624bc22487d10fb2168c0408793017a05340e6871b0e2e1c6437f87090cfe05b41bd800902de13d45ec892b07f2104a004c37b089201d400480bd0e3219fc38b8709039a05341e28f4902e2238c0728bd9012624ac33583f91d6a1752004c1cd02d64352001c8670056022c00184831269000e001808b005624bc086892d08921f64188803b00460d7406281d3056624ac38d891f069e1bfc85a8a9c800706f41bd808b02ce00ac086892d125e11243e88867013a1e343c4863f0392120c49a85cf044e158c2b0853b0a7200246458d510d122b64001400981b60f7c2078eff07761b7c38480090e2e074a113c5cf1cc20cac207875d0d920eea0e4c315011506f60458867013a02941e1408b805624bc086892d08921f443ec831110ce027431f85a30f2602f40a681cd0e361c5c38c87070d461c2433f816d06f60f0c487808b0aae05bc27a8bd9125616041fc84fd08460d140d183d5047a1dcc11d416d829a24bc3ec83110e9611a449583f7069e481454e835d1366441c48f410d805624bc22487d90622219c04e863f070a04341e1847f08fa1e4c49a84b3017a1abc38d871918021d2439f803b09ea2f644958c1105d20e4a086c3110fb2219c1c2841f0dde24bc224833306720cdc23f83f30f260fdc05e871b0dfe104a015c63f0b460fbc43383110fb200ac1c286ef083e04341998339066e11fc1f983f7049a00ec0708bd90a162b3c149831b082601bc37d83290e0606f2086c09d10ce0c443ec83850786022c23f847d0f262b6c0e4816d15421abc600803b01c22f646088405044e1bb2015c2a107de1f64188802b069e0ae41ab8453021a48147b2833f1ef10ae60ea83ef10ce0e9c24183ef137a45c4366873f0b460ae44148ad315b6173c19585630b5d00ae1f383ef10ce1f645698acf054207542d18293074a17841ae83f907da0e9c3c9874b0e820dec3508a591fca3c0c15386a50e0e1bfc8b3834507ae00ac24b43a795a6076c01180a5090647dc56d880f0ad90e961fc85810e1a1c3c38386a7084604948b381a300aa14b452c43938b02118c21f85630b5107b60f6871286eb1f6413282b507c507966c48d8f178236320f0c1e103ca366a09ec2a7057a04f21aec9bd11c60fbc4df435181c60ad42208406806f0e9c01b840d06a10d6e07084f507de1af21acc42b146d0d36678856319e509b6551892107de2a82000c26d00010d2e7b880028533039c14c433f9d9e3c9c2cb911a865b08846af432784ee3752191c1330092146a18fc73b1a0d0b866938d1d05c234b217fc3ab064e3bf217ac37500410b7e03581dd01a5020e041805885b7)))) (q (q (ReplayFast.packedGroup 6 0x57e6a1859d075a38ea068c23301a20b9c2c5415d82a6000c744820f067604ac06580570032136c0ae85c921de004c119415d82a6000c744812b0032136c107833b019602ce059823302fa004e008801302f608120a9c097040e015c0a980710902161416241538922025c0c6823302a6015c7f980c9025601240c28533064a1cf47c683d482a7081c106815102a60dcc01041538006054c17c83731129054e0a983ef06e6253a0a9c373166505466838e511b6e044e08e8de4816f044c4ac409780ae03ca03fc00b01e5015e0a88399012e01fc01180570ece0dfc22b8355025a04d408d8003041e144c022814701360b5c26680b7020e1134033859c82a3015c03f8105078a080c1aa81350236000c21d813902fa005c68088ad076621e48318348827303840a383a90641045e181847d02c904565338a850f6229e204bc057191e01fe011805700fe0c8c09a812b012e0f5403d804908ae0d5408d800308760b5419083af068602ec7f684c71db2045415b88a310b50456318855e81b3340471d8d43000e0eac06c407f826a099c02bc13500fe12841a0812b077e045c255820f026a015c375845880ff05441048151026a008c3b3807f013a136c09c8115084217ec102411582a6011611580450229054e04e837f00060c240a98233071e032c19d817a827304d403f809d00460d7c0a980cb02fa335409c41538006200c744413985ae133489181b10ef901fe09a8153045608b403f830308b207fc308812280ff05440a9822d09b6088411580230ece0dfc096813502460c24308813908b2193412a81a90dd61e3c03f8e8f099a0c6c8914153804604d406e80cb19aa0dfc0a8809d09b608cc0a9886d230a0cec0bd8edc82a7008c246839905f905460a88fe702a62b844f081350f6d054e7f38135025a026c0658023181e0c3c04e8cd513c20d7c16b910d099a0f440d88d4102ed026e04d8fd282a304d408d800302123a24070822d028600843b79169231e009a0a6c1f1103a1a3c02887391c02143c729414782860424190869b01c10496024824d075e11e2091cd431c7638c41428db0822f008c0998586822b05f406e410d8006039471c40d38bc6374a016c02d1b8900ae05d834c803f0e641e2824f12b6257c4ab85cf1226030c2ab80d3093a1c5c35187090056255400f874108ce3d1c350819d0475033613c826480a70d3c8428107022a014c1b9833706720bdc06683fd0f5d03e61f7831681db0a9c21d8453057a44a460a40e584ee374a070c3911b7d03767448002818b07d471d40bd812a125c2b440ab8efa06c44b140a3864e38ea04ac26b0005015e02b820481070f3c041408d8fee178c79940898926000a007c385069e041c37983d507f60c6c0d2878a8013002427a800e8013002405c80888013000c479800911ed022647c88f50112239c4798f5f07d23cc4132833d0da21f34224844508fe1b2447b802b11e10226473807585f2000a004c4490c8201d400481d70939002600488ef07fe239a03ac5a300121c6c3a4807507de23bc857906480eb168c00489ff039e4192004c00900ea0e040448449011a0fbc8318726811b0e04224906313bd01d603a808c8013022403a80ab017a1c843698009135243b450a400984ca02ac19e834f001211fc1f587cc8013112405580bd0e361d2400480a30e421b4c0eb80950112036c320914d0f760b341538675063a278a055c8f9018a1c8436980aa818b23e403a88df11ea02541fb808901b611243b5819507d21f3423f914d11e20b347a38f6d1ff902562d18449012a028c156822f0e9a1c7405e88f901a6428a05ec1d707de1e1450640a391ca0fbc4e44095953a3a04230834f04c90226224808909321d1438d87210dfe1d24369841500120fdc051809511f202ae87688e6812b168c04a90ed1386277c2cf81171d0211841f3915f13ad025650680951399028e04485a301461e742d18089014612643a287210da643b41f789de814723e447390af21ba23ba04ace810b3e045c230915f05d502363cf88de81130274224864109324354199803b01e60634241907b0f9901d60b380e7001f03cc01d4009855a08ba001c0030012219c18887d900ea003c0448a97012a028c50e80bd011a1c5c229819117b21bdc3848ad506f610ca051c089152e003c2d180091262075c055815f21462b7a046cad10892059c05e871b0e0e0494046409581122a5c4df80fd001e168c4d980090c820acc7ab8adf01562872044c00f0b461f641888867012a0314044834f233a045c2cf8107087210a428681a50a2641bc105829c8113003c00480a301122872062c09501461af4004800f0892287405e871b0dfe0ccc20c40a3812a002400784490b461f64188893103ae218c0558adf0f0a420c38580a30e3615ec27d8ad10dfe0d3c8ce811708720fdc2148333082502ae2418866812b003c3ec831110ce00240558095143a008c0ed80a50542120c8fb8adf0fe62a8a055c453233902560b38009001e022622480750fb2219c5688089011b2b541c28c1108fa0aaa044c00f0b02002405e87170e121a8c38d8707089224c41f287d10e0a1d043a583f90c1a1a8421181a30476296a007c2a100ea24cc0388adf126200241f287d10fb20c44433808905f60bbc0078a1d08fe26fc56a85cf1f7a112c38d87170e0e) (q (ReplayFast.packedGroup 6 0x3d60018093141e0adc04289170ea61b44340847d0173053c53f40938172019c04980c3060e076c011808108e201da061c111150d024e00180670126245c53580e9022902e603389ad00eb04a4088406780ce01d404283ef122901d65358067810a01d41f780b908da26b405c808500ea019c0388003056a038c1a887530d9e1b34359873f150e29e417c803b04f63ff4079824114fe0b4407d812d0486297205cc08500ea115c2288003017226b41a88a7881730fbc042407580ce01c448b891d0172030c03a8008817303d448b40678172019c48b40b980ce02e417480850c8e46b4366873f01fa04cc18080fb0ba23c42099c06705220d5a05cc35507720a4405c835f14ba26b45078003029603ea07eca8700cf02141f78067123a02e407ac291000623ec0e3800880cf17b4033830111f6000c0e38135001102160018a8301fa26bc0428a1101ea2a241618625004102160428a8b1506246424183eb14e103f60428a8b1506046c0e3812901722842042c085135e01d4541408580420a442f68111150501d603a899a80cf019c07e891c80cf04440998139123229a450883eb010a019c538413987de244c8ae81351336002209ac291122904ce07d81110266244c177899b0012030c48a4133822203ec1f78a6905de0084061899b135d04b615f86e881f7298448883ef14bd033e06780fa825303ec1f583ef151226bc5388a690576120c0d38a10822f0fbc07d411181f6024c07ec3ef151503ee48d80030892244c15b906281eb112485f40c78562418a049c0c71236000c48980f5012643b207ac1d91225031e06380cf87de2a22063c0c707de26bc53482bb089e418a063c0c707de033a06fc02303b646aa067ca690006008408880e914f5031e06383ef1421031e1f583ef14e229a4042806780ce0082042c3ef0109022e228808b071202ae1a7836f020e17c419c82da8137000c40b8087803e0222042c3e514ed020e31685e3073d01de00184651dba0232033cf730da21c7417d8f31123207540e981b7087a26bc540819114f501760c08277075a34ba022c031068e00c44b183c50efa0054001867b03ba046c003822b0b860f0c1ed8e9906f60e1c275851103de00841e0821b07de0112018c03115c20054001811b000e08ac09c81dd027e416418180aa8063144c01840459a0222b41a483b2806308ac02e800706e200c41a78045002a082422680671c6e340445683b3017608e202ec00706e200c402281a5002a000c0ee811b073208ac1e181b1079a18041258146806304fc06d81dd05d2046c0184045827e036c33d81dd05d2046c0228031833e0f8c4c28105042a0b7c680913d07321b4434081710252052405d8031088d0116179838b070e121a003c4d700ba0da41b6820d0a2a0824022867b027e000c003819f00ce105c25d844c808b017428a8209008a08ac106836d06d23d6403b400780ba0114106820904420d541b48d010106001c6c9918f0fe236ba003c0071c75020e0248045045608340be832080ef000c36c807704b2002405d8d4300d7000c0e789c104ee0f9c13f8d1d00aa3492022c05d0a2a083402e836d0112037406580450cf63fca022c4d700ba0da4022820906da0d54119820d011203740358087043a020c10c844d03ba1cf4273815b07c626142a38e3705620e8c17687811a0e391406f8e46810710c4044406b8196012424d80f4808b0834022808880bb083440c805d027e01ac04182590679020e40c86d9000501ae035805d1032083409f80571c6d01ae106881900ba000c0358077835638da035c819012a017412484f1027e2a6202ec20d10320224110809d0006028c36c807b0412410c02e827700d636446978d9d01763bf47b8871080d7357419683951a3101761cc807b1b62149c6fd81971a850166038864b06060e0a02bc5150006008419882b500120fbc4f34051929e0fbc599402f81621f7c40e8c6700a237aa00fc05700d603cc0c280590a56031c216805d08ba0afc03580f300ae0164295842d08ba06347ac81850b7a03ec041843101fa10ec06d80cf017202741198003115a34043ad80ff076611fc03b80bb001202dc00f824f005d0166041806b01e6063421880fd00ae036c02c809d000610ec1e7834f078635040ae408380d603cc02b845b085a14ac07e818d01060f3c4b14083813a060a035c06b010a027407e80570136020c1e1409b826a0112035c085036a008c3b3837f026a027407e8057000610ec101806b0efa114c22b809b0b4a3504213887903823fb47438581037d026e1e7897306c90216099802301fa000c2668579028a021424391d302c61df4035809d0876115c3978d4110f20b247838f310cfe1b3439140858266008c2bc84cd051a027407e83c308ee122408b8133004615e4266828d054604b409a80030466061c16e8085013641641e384af0025057622e80b901ff1f3443c8213056a00bc07f81c081fb015c095804906ce1cd421d80db05960574153813503963f2421882a5067a0cc48318af3090603f40b2415d80ae0d9c09582cb0682083a0a9d18f02a6356c6958d1f193234920a9c0bb0696125203fc72d19c9015e03f80571eb1025e0a081f080ff054c0018e890256032c02b807f00320574104809701a2088c0be80cf02450596198833d20c60c14017863d1751) (ReplayFast.packedGroup 6 0xf14008913b090e1cc41bb4011892205041cc83af0022345401a80970d163ad439440118922004468b804d19b500462489017023a3b6405d81eb1a65003e0018271000b003c0028047002e00440be80888023005c0078005008e001c103817d0021005e1158005800a003c0038017040e04ac008c0030bc60542006c1131ca10016007812b000a005c103800f000e124401c80970d161a4c34b8667001a09fc0088018801b005c248800f000e00e404b868d0caa1a4c333800d000a081c16285a300320f7424f85631be5006601d8e751a2a06846f8400d801e098c00b8491001e001c01c80970d1e1ce43498667000a3de415e811b0442081c00e800d0086006200ec01d001d006668b82871be5003618481db0ad1001600b8005025e0af4890813703720b0c08d8491001e001c0788039012e1a3c39c86930cce08841038141001a00a4017804301ae006408d800f0612189c2b2838300360e641e883b11d923812021c00f000e17b418186270732143c2a185631c1100be30d8d168053003c00b800d1dba461430c862907060076181801986020092006c12f224204dc0dc846f06ce0d8400687cb09960f4c0e140118022013466d8c271a69004668b8c271be5001600b800f000e08841038189000a0b14230845d052e0a541b384390ed20c0c1808011091900160078491000e03c401c80970d163ad42d18005057e16ec00e802523ee006200ec00f000e025c3458eb50606006600e85690c4e0f141e883d307321ca40aa87e0802f003c00b812b0111005e001800f045a04ac00386d9014609dc6a182691c71004622e805300cd003e0078011019640d41068013840e124400b907b22d1003e00780030026178c8f640179cbe343408e8de680270044007801f0922083472e82070006178c683803b1bca013c071881c8023003c04480cb002203ac01480190006026c009804303c61a4c017820901a2005c111827302bd00be00780cb002203ac0148019041e136c19d80b2802f199c6838de5209e38a2008c0110196003c04e8003002645a41cc817d19aa005c09140138d0e390a008c089001f01bc00989e1096e448476e8fd3003e000c00a8011041a397406584c5054e036c1748241001e0c0407987670236173478780a906f20d8c17a827b0d621a8c2968c670161004e00882bd1eb201ba008c06f044208ac00882090dca007c0178fd3058e0054009916922fa0eb4371402f8022082403786e5019608241158251003e00540a181f10d261b747ac805b058e004c8be803d0dc50046037801f06f20042009ce611aa22acc701401180de05f4008820f06760814107806f003e000c00a8e5d045609440f8868b0d3e05f4008802109b60cec01780cb0536004c03a82c703d20c0c18080f30246046c42f864d07d20fbc26c91691db21aa203ac06f041e0cec065817d003e005426d801304a239743b486e90b42063c03a916916d6055c1674075803e1ba400a80f30612046c3be85ed07322dac0a68d0a805f01bc00f801500ea082428a8511028601dc4f08fd31dba12ec0be8011060203cc08d845f205200ba03bc5150412324c6078057048d01d60378073803e1712037c22b00e6124403780731a1a083472f811d040e379a037c4d3007e07c48b486930dba35048ed806e80e7000c13b809d014638c41428d4280df479c3154067842a0f8c4c28265216e1e8a032c8a3169d01861bb8a01069e1a7200dc00f0aae0c4c01181db01d211c403280031fd6006c3238061132e26344a08ee30b1a1b3c36586b70cc6447c7e685cb02022532030c00303b6008c23880e900c224fc1ff893c80c3076c01184711fd603a4030806701020c1c03b40679fd602dc3ac826108760d4a030c0031dc61b3c3a483ff00c2263c2458cad087609844a34061860e018421d80c68037006c49c895512ba19142c1844300ce1d1c80140678d6a198c88f8fcd0b9604044a1406580ca0fbc00d406583aa018c032830700c23fa41f780ec80cb003c03182a71fca08440ed802300ca0c048fb8e9701dd019600785570c8e018c15383970d961a8c32f86d10e3a3f9410881d503b6008c23880650daa02941f680f880cb018c3268003041a0a9c0ed802308e2059c1aa82e90456019412f83830aca15a412e83d11ef201bc21d849d01da079c5d540658072179c0ba8257009e319c0368d2f0cca01cc0ac406383b6008c238826f092e08942b48094801f018c007891307de29a2031ca67001f003c03380930fae02143da86cf0cf2046c03a8003019e283c05c812700c60be4056406380ce024c08d807514d61b3c031806500ce01d448b808508761b148ce87ce80cb019c03280ad8906030a032c0670126046c03a8085019e201c40586b30fae0744001830d0cae02b438f860f0afe13fc16c868b202e07ea031c0670126046c03a8085019e245c3a486b30fae000c32382c514ba34040148583046e02bc0328063150e16ac08f81fd04f902e60338093023601d404280b9122d003e0338093010a046c03a8917001e02e61f68a6e801f019c049811b00ea000c3eb80850f6a1b4434080b900ce024c08d80750006003c535409380ce024c067c0cf1509024e0338085022e000c04982b7010a245c5358a0f0ea61b3439f83ed14de03d454385f714fe003e48b8067010a0f9c53a800f0229))) (q (q (ReplayFast.packedGroup 6 0xebc7f6803b056e0a62002c009044208ac2e280190012088411583790002083c09f85c50092093401983770cba01e47f6833702fa0014247400f8002000c004822b0442003c009843b003e115c228801b0096083c417909106e605e44468201002206c404f83c3071a06241e785928023004407f401b803e115c0048367002a00042d18375078a1b6405180e5103e1cac3708c291b85004e00485c5001f088411580030012004c007801f021a1b6405180370301003e00f8009002a067c072800f092e018c19a83af0919004e1bc8221045600240098019802a005e04781ce802b00046808dad1b5e364c69086db09920bfa009c009027e07741318802801f007c051836701b2158c0e74009801200040338dd4801b039c1ac40098002000c004800d001e01ec00f801308a2017c5f181750bce00dc7e54013800201ec00f84290fed003e0068009005e000a006c0010006002400f800d0026003c8488373040e009400884830786035c23f80cd08e610043fb400f8002004c0018009003e00e4006816706ce081c00b8399066e0ce42a0801b019a003c1d7843707ae0ca40d681bb04b6102c0278153002a006200dc01f08ba014c06640178002000c00680090102081c00b810f057e003c31383011b6e00a417c801500c9005e0008013058a09fc004820706ce04141e28d9100aa370a00ac0010ac63752007c01f001e1192009c009003e00e400680130906005400080090006007c01c811b06ce081c2a080130732115c00681db02ce005c083819302a6006c00ccd1700fe336a00bc45701d210ec3d1898507c60be409e40138012007c01c8013002b081c00a401380020024006811b0006007c01c8367040e02042a0801305060c0415e862680272f8c0ba85e70ac600b2004c00d0012063411580030446119443d8082801300241bc401181c61f32004c00d0006004c19c80a1040e00640048f8f00020ce45dd838d090616fc7ac802a8013004c00680030142081c00c801d002200243e1808b019900260008023069a005c004402b9b6e21cc17180988027004c1bb889b003a00443e180230d060022009c001001a03a410383bf002200ac2cd85251ba10036009800d040e00d4000801f00f600fc1ad8d5d1ace35942178d60806b000c0068013005f08ac00f807b08ca04ec0464013840e003400f80130072005672e8014804b000472e803919ba35746b38d651a323584048803c80270004001800d003e00e4009820706ce36dc2a080d3016a00942b1802d01c6357428b8d18805b00048c7806d107619a439981e4804b00046ea401380263974006801f0072081c00ac0430099004e0008221001a007c103836700260d6c66e8d671a3200d46af401380020034009854106ce0884103811b057a013c890830b004a00042f6801f00720c0c12f825d0c4e159c05f90db07320f141d7801519e6363c0168d9a802b000475880690a7e3492009c00d002a000c00f80390442200c2f68001002634ba00ac00d0006081c007c2210002007c2a08d2f0bce05d4402802f05fd0036007800d04a60ef4449400d9126000400a800f000601241268db701e605f407b8131077e03240238f210f42146c37b800d10e5011e024817d0332308c24440159126003c079800f009200540b9811b077e17f43b3828d0c3e011c24383af044200041cc8635001e0dfc00a820705160f14055804f05c200042f6806919e6373405d882a80d300042b183a100d233b2027c001009e3742023c24d024a1cc40824015801e200c0958378801f003c44940139f96179c40283ad0ec5003e0008003002a36dc43f806f001e088c02383bd014e004c0388060802701f44218199065e0b940d783e0801f000400180151b6e02d443f806f040e0074009800e802b01bc103822b0442005200ec0011a5d00560008d2f002a00040088d2f003a01d468b8ce3069a33941d58102802b00540044075800204646e5406f9cfe000c03784651dba020a037c0010456088403780010c6a2f8c2f381751a5e20142b182fe80df3b741cf404380023974848804280cf00842b18028809f00046958cf11b1a0e546cc40378ac600da021c043009e00046958cf102c23632026c0010099013e2b1841c809b34b46798d8f02c236f2021c00119d6361c6dd85171a4500be000803906ce0d340218d2d1ace07846cd81b31b82008c01740438002158c695800119e2366401ad18f0fe100be060818a805700046978cf51b22145c6ea40298002374a011c0010055005605d80148033000400c401d8002004c08f8d18803301846c58dcb1b9a33bc28b8d28802f00040098d8b1b96145c6e640138002046408f80131acd00560008cf48027145c6ae40118002373a007c0bb0011001622a8389042d00060008003001e0014744400f80060004008800f003e005411580050642031414280e08023000c0038001002200140fa8e3880230004008800501b900460008003000a04240008003045600140f9832104d20312006c43d08921e6a000c0030002081c1068005001a083400980030002081c106800500220036115800d063d0046001800109220834103800500221094089831e800300140004011801e3d64110820d040e003c002802300221ff418184888023003c01181310236093400f8049061217b42fe85870a36) (ReplayFast.packedGroup 4 0x2400f800d01aa205c6498b6a801b0024000800b003e0014022400b8012000400f8005005a0102004c001000a000c01d810b00190016248820d0011000600b8001001600141aa801901ba082406580130446034487740138006005c002800b0a2a0d5400080190026272c06e80cb0a261434119843102f50066000800b0111005e0058001000a021c784808901ba032c2898209002e016c7dc844c802f002c06e8005010e001c76e802a8003005c7ac8000802f0014000801f00161454018401582863404012802302c20052000c003000a002c28a800706aa050c05186d9044208ac104801700ba060400c914b00020dac05d806a8033046c09f802706d600a200bcd010036009400c81df0045002e106800580160d54004807306aa00240028088801700bc1aa800b002d00be1aa8009000a021c1aa80090016018471b4001800205a2016c001006500ae00087de805300048c740258002369a011c0011a4100760008da4803700046d740198002364a00ac0011b05004e0008db0802300046db400f8002341c0908db280170024002808706f20014004813f0552000a002c00f0012001400f800b0a5e18a42ca80590129002e004800f045608840028015002e007c001800b092e005400881810db2028c01b80e48023007c001819f066a)) (q (ReplayFast.packedGroup 2 0x274002800d000e082402b8014801b002c00285c48017000c0048001003e09e419e40098012000c0028001001603ac006400b800a000c005801f0002004418081db01be02f2008c35901ce00ea005c0010012000c0fc800b001b01c43ff8010801700240028001008a0df2004c00b0002082457080050006) (ReplayFast.packedGroup 1 0x9000a000400187ab0739000e00480050002002c003807100422254006800305f20142006c01d001e0cf2003c22b0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25367 : (runProg 6 (evenMask 217) (s25367,get4 s25367 0) p25367).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [26] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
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
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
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
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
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
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h42 h58 h68 h82 h84 h86 h88 h90 h104 h106 h110 h112 h122
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25367 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4182,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z951 84),Z5045,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z2130 u106 106),Z6118,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u110 Z3219 110),Z7444,(R u110 Z3219 110),(R u110 Z3219 110)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4568 u36 36),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1343,(R (R Z5500 u87 87) u120 120),Z1343,Z1343⟩,⟨(R u110 Z2384 110),Z6540,(R u110 Z2384 110),(R u110 Z2384 110)⟩,Z3456⟩,⟨⟨(R u15 Z524 15),(R (R Z4757 u72 72) u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u86 Z1534 86),(R Z5639 u112 112),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R (R Z6828 u58 58) u68 68) u122 122),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3713⟩,⟨⟨(R u110 Z707 110),(R (R Z4879 u72 72) u112 112),(R u110 Z707 110),(R u110 Z707 110)⟩,⟨Z1894,(R Z5804 u120 120),Z1894,Z1894⟩,⟨(R u63 Z3024 63),(R (R Z7172 u58 58) u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3976 u72 72)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4400 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z5127 u96 96),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨Z2211,(R Z6192 u82 82),Z2211,Z2211⟩,⟨(R u127 Z3253 127),(R (R Z7626 u58 58) u122 122),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4634 u112 112),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1390,(R (R Z5528 u90 90) u112 112),Z1390,Z1390⟩,⟨(R u49 Z2510 49),(R (R Z6597 u58 58) u122 122),(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3524⟩,⟨⟨Z585,(R (R Z4814 u72 72) u90 90),Z585,Z585⟩,⟨(R Z1631 u24 24),Z5674,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2719 49),(R Z6905 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3764⟩,⟨⟨(R u15 Z734 15),(R Z4910 u96 96),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1930,(R Z5859 u112 112),Z1930,Z1930⟩,⟨Z3068,(R Z7225 u82 82),Z3068,Z3068⟩,(R Z4016 u72 72)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4456 u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1235,(R Z5162 u120 120),Z1235,Z1235⟩,⟨(R u42 Z2246 42),(R (R Z6290 u58 58) u122 122),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3270 63),Z7695,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4700 u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1430,(R (R Z5550 u36 36) u90 90),Z1430,Z1430⟩,⟨(R u113 Z2537 113),(R (R Z6686 u58 58) u122 122),(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3594⟩,⟨⟨(R Z616 u68 68),(R Z4836 u72 72),(R Z616 u68 68),(R Z616 u68 68)⟩,⟨(R Z1762 u106 106),(R Z5724 u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2776 u22 22),Z6980,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3830⟩,⟨⟨(R u79 Z754 79),(R Z4977 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u110 Z1970 110),(R Z5990 u68 68),(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R Z3119 u122 122),(R Z7263 u82 82),(R Z3119 u122 122),(R Z3119 u122 122)⟩,Z4076⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4504 u120 120),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R Z1285 u90 90),(R (R Z5451 u87 87) u120 120),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z6447 u58 58) u122 122),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3351,(R (R Z7768 u58 58) u122 122),Z3351,Z3351⟩⟩,⟨⟨(R u42 Z472 42),(R (R Z4736 u72 72) u87 87),(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1495,Z5589,Z1495,Z1495⟩,⟨(R u49 Z2598 49),(R (R (R Z6747 u58 58) u68 68) u122 122),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3642⟩,⟨⟨(R u79 Z659 79),(R (R Z4859 u36 36) u72 72),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,(R Z5760 u36 36),Z1814,Z1814⟩,⟨(R u40 Z2862 40),(R Z7043 u82 82),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3880⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5010 u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u40 Z2034 40),Z6042,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u127 Z3162 127),Z7345,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4354 u87 87) u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R Z5053 u112 112),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2135,Z6150,Z2135,Z2135⟩,⟨(R u63 Z3233 63),(R (R Z7487 u58 58) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z244,(R (R Z4580 u36 36) u120 120),Z244,Z244⟩,⟨Z1356,(R (R Z5506 u87 87) u120 120),Z1356,Z1356⟩,⟨(R (R u110 (R Z2397 u106 106) 110) u112 112),Z6564,(R (R u110 (R Z2397 u106 106) 110) u112 112),(R (R u110 (R Z2397 u106 106) 110) u112 112)⟩,Z3467⟩,⟨⟨(R u79 Z543 79),(R (R Z4764 u72 72) u112 112),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5653 u36 36) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨Z2681,(R Z6840 u68 68),Z2681,Z2681⟩,Z3733⟩,⟨⟨(R u110 Z713 110),(R (R Z4890 u72 72) u112 112),(R u110 Z713 110),(R u110 Z713 110)⟩,⟨Z1901,(R Z5813 u112 112),Z1901,Z1901⟩,⟨(R u63 Z3035 63),(R Z7179 u82 82),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R (R Z3993 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4408 u90 90) u112 112),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u86 Z1112 86),Z5137,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2219,(R Z6202 u82 82),Z2219,Z2219⟩,⟨(R u127 Z3257 127),(R (R Z7642 u58 58) u122 122),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z300,Z4648,Z300,Z300⟩,⟨Z1395,(R (R Z5533 u90 90) u96 96),Z1395,Z1395⟩,⟨(R u49 Z2524 49),Z6618,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3542⟩,⟨⟨Z591,(R (R Z4818 u72 72) u90 90),Z591,Z591⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5684 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2733 113),(R Z6912 u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,Z3774⟩,⟨⟨(R u79 Z742 79),Z4920,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u40 Z1937 40),(R (R Z5870 u112 112) u120 120),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z3092 u58 58),(R Z7229 u82 82),(R Z3092 u58 58),(R Z3092 u58 58)⟩,(R Z4028 u72 72)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4466,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1242,(R (R Z5187 u112 112) u120 120),Z1242,Z1242⟩,⟨(R u42 Z2254 42),Z6312,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u63 Z3274 63),(R (R Z7711 u58 58) u122 122),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4710 u112 112) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1452,(R Z5558 u90 90),Z1452,Z1452⟩,⟨(R u49 Z2542 49),(R (R Z6706 u58 58) u122 122),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3613⟩,⟨⟨(R u15 Z620 15),(R (R Z4845 u72 72) u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R Z1787 u36 36),(R (R Z5739 u96 96) u112 112),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u86 Z2788 86),Z6990,(R u86 Z2788 86),(R u86 Z2788 86)⟩,Z3860⟩,⟨⟨(R u15 Z760 15),(R Z4988 u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u40 Z1980 40),(R Z6000 u68 68),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R Z3123 u122 122),(R (R (R Z7282 u58 58) u82 82) u122 122),(R Z3123 u122 122),(R Z3123 u122 122)⟩,Z4092⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4514 u36 36) u96 96),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1290,(R (R (R Z5461 u87 87) u96 96) u120 120),Z1290,Z1290⟩,⟨(R Z2317 u46 46),Z6458,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨Z3359,(R (R Z7811 u58 58) u122 122),Z3359,Z3359⟩⟩,⟨⟨Z480,(R (R Z4741 u36 36) u72 72),Z480,Z480⟩,⟨Z1500,(R (R Z5604 u96 96) u112 112),Z1500,Z1500⟩,⟨(R u113 Z2622 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3651⟩,⟨⟨Z683,(R (R (R Z4865 u36 36) u72 72) u120 120),Z683,Z683⟩,⟨Z1847,(R (R Z5776 u36 36) u120 120),Z1847,Z1847⟩,⟨(R u49 Z2927 49),(R (R (R Z7052 u58 58) u82 82) u122 122),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3884⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R (R Z5018 u36 36) u120 120),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2044 40),Z6064,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨(R u127 Z3166 127),Z7368,(R u127 Z3166 127),(R u127 Z3166 127)⟩,Z4142⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4360 u87 87) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1023,(R (R Z5099 u87 87) u120 120),Z1023,Z1023⟩,⟨(R u42 Z2151 42),(R (R Z6167 u58 58) u122 122),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3242 63),Z7585,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z269,Z4604,Z269,Z269⟩,⟨Z1364,(R (R Z5511 u36 36) u90 90),Z1364,Z1364⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6568 u58 58) u122 122),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3493⟩,⟨⟨(R u79 Z551 79),(R (R Z4801 u72 72) u87 87),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5660 u96 96) u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u84 Z2688 84),(R (R (R Z6873 u58 58) u68 68) u122 122),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3739⟩,⟨⟨(R u110 Z717 110),(R (R Z4894 u72 72) u112 112),(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1919,Z5826,Z1919,Z1919⟩,⟨(R u127 Z3049 127),(R (R (R Z7187 u58 58) u82 82) u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4000 u72 72)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4424,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u86 Z1122 86),(R (R Z5145 u96 96) u120 120),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2236,(R Z6226 u82 82),Z2236,Z2236⟩,⟨(R u127 Z3261 127),(R (R Z7651 u58 58) u122 122),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4682 u120 120),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1401,(R (R (R Z5539 u90 90) u96 96) u120 120),Z1401,Z1401⟩,⟨(R u113 Z2528 113),(R (R Z6627 u58 58) u122 122),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3563⟩,⟨⟨Z603,(R (R (R Z4823 u72 72) u90 90) u120 120),Z603,Z603⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5708 u36 36) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2744 113),Z6921,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3799⟩,⟨⟨(R u79 Z746 79),(R Z4964 u87 87),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1956,(R Z5954 u68 68),Z1956,Z1956⟩,⟨Z3096,(R (R (R Z7237 u58 58) u82 82) u122 122),Z3096,Z3096⟩,(R (R Z4036 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4478,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1260,(R (R Z5419 u87 87) u90 90),Z1260,Z1260⟩,⟨Z2276,(R (R Z6347 u58 58) u122 122),Z2276,Z2276⟩,⟨Z3318,(R (R Z7731 u58 58) u122 122),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z447 65),(R Z4718 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1470,(R (R Z5574 u90 90) u120 120),Z1470,Z1470⟩,⟨(R u49 Z2548 49),(R (R Z6711 u58 58) u122 122),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3618⟩,⟨⟨(R u15 Z632 15),(R (R Z4850 u72 72) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1797,(R (R Z5748 u96 96) u112 112),Z1797,Z1797⟩,⟨(R u86 Z2799 86),(R (R Z7000 u58 58) u122 122),(R u86 Z2799 86),(R u86 Z2799 86)⟩,Z3866⟩,⟨⟨(R u15 Z764 15),Z5001,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2019,(R Z6018 u68 68),Z2019,Z2019⟩,⟨(R u63 Z3128 63),(R Z7290 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4104⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R Z4534 u96 96),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1296,(R (R Z5478 u87 87) u120 120),Z1296,Z1296⟩,⟨(R u110 Z2327 110),(R (R Z6491 u58 58) u122 122),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨Z3380,(R (R Z7841 u58 58) u122 122),Z3380,Z3380⟩⟩,⟨⟨(R Z507 u106 106),(R Z4746 u72 72),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1506,(R Z5608 u36 36),Z1506,Z1506⟩,⟨(R u113 Z2633 113),(R (R Z6761 u68 68) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3668⟩,⟨⟨(R Z694 u46 46),(R Z4870 u72 72),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5784 u36 36) u112 112),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u113 Z2953 113),(R (R Z7117 u58 58) u122 122),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3903⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z5026 u120 120),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u40 (R Z2051 u36 36) 40),Z6080,(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨(R Z3199 u58 58),(R (R Z7396 u58 58) u122 122),(R Z3199 u58 58),(R Z3199 u58 58)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4376 u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1057 86),(R Z5106 u90 90),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R (R u42 Z2162 42) u46 46) u58 58),(R Z6182 u82 82),(R (R (R u42 Z2162 42) u46 46) u58 58),(R (R (R u42 Z2162 42) u46 46) u58 58)⟩,⟨(R u127 Z3249 127),(R (R Z7596 u58 58) u122 122),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R Z273 u22 22),Z4614,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1381,(R Z5519 u90 90),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6582,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3500⟩,⟨⟨Z562,(R (R (R Z4810 u72 72) u87 87) u120 120),Z562,Z562⟩,⟨(R Z1627 u24 24),(R (R Z5668 u36 36) u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2705 49),(R Z6884 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩,Z3759⟩,⟨⟨(R u15 Z728 15),(R (R Z4900 u72 72) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1924,(R Z5835 u120 120),Z1924,Z1924⟩,⟨(R u127 Z3057 127),(R Z7199 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R (R Z4008 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4440,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1150 u24 24),(R (R Z5154 u36 36) u120 120),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2241,(R (R (R Z6232 u58 58) u82 82) u122 122),Z2241,Z2241⟩,⟨(R u63 Z3266 63),(R (R Z7686 u58 58) u122 122),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u40 Z357 40),Z4692,(R u40 Z357 40),(R u40 Z357 40)⟩,⟨Z1410,(R (R Z5543 u36 36) u90 90),Z1410,Z1410⟩,⟨(R u113 Z2533 113),(R (R Z6670 u58 58) u122 122),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3579⟩,⟨⟨(R Z612 u68 68),(R (R Z4827 u72 72) u96 96),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1751,(R (R Z5716 u36 36) u96 96),Z1751,Z1751⟩,⟨Z2755,Z6961,Z2755,Z2755⟩,Z3813⟩,⟨⟨(R u79 Z750 79),(R (R Z4969 u36 36) u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1960,(R Z5970 u68 68),Z1960,Z1960⟩,⟨Z3114,(R Z7249 u82 82),Z3114,Z3114⟩,(R Z4044 u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4494,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1277,(R (R (R Z5427 u87 87) u90 90) u112 112),Z1277,Z1277⟩,⟨(R (R Z2289 u106 106) u112 112),Z6418,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3322,(R (R Z7758 u58 58) u122 122),Z3322,Z3322⟩⟩,⟨⟨Z455,(R Z4726 u120 120),Z455,Z455⟩,⟨Z1480,(R (R Z5582 u90 90) u112 112),Z1480,Z1480⟩,⟨(R u113 Z2573 113),(R Z6721 u68 68),(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3633⟩,⟨⟨(R u79 Z647 79),(R (R (R Z4855 u72 72) u96 96) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1808,(R Z5752 u96 96),Z1808,Z1808⟩,⟨(R u63 Z2826 63),(R (R Z7035 u58 58) u122 122),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3875⟩,⟨⟨(R u15 Z768 15),(R Z5006 u96 96),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2027 u104 104),(R (R (R Z6027 u58 58) u68 68) u122 122),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z3151 127),Z7321,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4112 u120 120)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z4544 u96 96) u120 120),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1305,(R (R Z5495 u87 87) u112 112),Z1305,Z1305⟩,⟨Z2339,(R (R Z6531 u58 58) u122 122),Z2339,Z2339⟩,⟨Z3434,(R (R Z7852 u58 58) u122 122),Z3434,Z3434⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4750 u72 72),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1513,Z5619,Z1513,Z1513⟩,⟨Z2645,(R Z6782 u68 68),Z2645,Z2645⟩,Z3696⟩,⟨⟨Z702,(R Z4874 u72 72),Z702,Z702⟩,⟨(R (R Z1870 u68 68) u104 104),(R Z5788 u36 36),(R (R Z1870 u68 68) u104 104),(R (R Z1870 u68 68) u104 104)⟩,⟨(R Z2961 u122 122),(R (R Z7151 u58 58) u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩,(R Z3958 u112 112)⟩,⟨⟨Z934,(R Z5033 u120 120),Z934,Z934⟩,⟨(R u42 Z2084 42),(R (R Z6098 u58 58) u122 122),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R (R Z3203 u46 46) u58 58),Z7423,(R (R Z3203 u46 46) u58 58),(R (R Z3203 u46 46) u58 58)⟩,Z4170⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4186,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z952 84),(R Z5047 u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z2131 u106 106),Z6122,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u110 Z3223 110),(R (R Z7452 u58 58) u122 122),(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4572 u36 36),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1349,(R (R (R Z5503 u87 87) u112 112) u120 120),Z1349,Z1349⟩,⟨(R u110 Z2394 110),Z6548,(R u110 Z2394 110),(R u110 Z2394 110)⟩,Z3458⟩,⟨⟨(R u15 Z529 15),(R (R Z4758 u36 36) u72 72),(R u15 Z529 15),(R u15 Z529 15)⟩,⟨(R u86 Z1535 86),Z5641,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6829 u68 68),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3716⟩,⟨⟨Z708,(R (R Z4880 u72 72) u120 120),Z708,Z708⟩,⟨Z1896,Z5805,Z1896,Z1896⟩,⟨(R u63 Z3025 63),(R Z7176 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3978 u72 72)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4405 u90 90) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z5134 u112 112),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2212,(R Z6194 u82 82),Z2212,Z2212⟩,⟨(R u127 Z3254 127),(R (R Z7631 u58 58) u122 122),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z291,(R Z4636 u112 112),Z291,Z291⟩,⟨Z1392,(R (R Z5529 u90 90) u120 120),Z1392,Z1392⟩,⟨(R u49 Z2512 49),(R (R Z6598 u58 58) u122 122),(R u49 Z2512 49),(R u49 Z2512 49)⟩,Z3536⟩,⟨⟨Z587,(R (R (R Z4815 u72 72) u90 90) u96 96),Z587,Z587⟩,⟨Z1659,(R Z5676 u112 112),Z1659,Z1659⟩,⟨(R u113 Z2727 113),(R Z6907 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,Z3765⟩,⟨⟨(R u15 Z735 15),(R Z4911 u36 36),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1931,(R Z5860 u120 120),Z1931,Z1931⟩,⟨Z3071,(R (R (R Z7226 u58 58) u82 82) u122 122),Z3071,Z3071⟩,(R Z4018 u72 72)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4458 u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1236,Z5164,Z1236,Z1236⟩,⟨Z2248,(R (R Z6291 u58 58) u122 122),Z2248,Z2248⟩,⟨(R u63 Z3271 63),(R (R Z7696 u58 58) u122 122),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u1 Z423 1),Z4702,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u84 Z1440 84),(R Z5553 u90 90),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u113 Z2538 113),(R (R Z6687 u58 58) u122 122),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3595⟩,⟨⟨(R Z617 u68 68),(R (R Z4838 u72 72) u96 96),(R Z617 u68 68),(R Z617 u68 68)⟩,⟨(R Z1763 u106 106),(R (R Z5728 u96 96) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2777 u22 22),(R (R Z6981 u58 58) u122 122),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3832⟩,⟨⟨(R u79 Z757 79),(R Z4980 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1973 u104 104),(R Z5992 u68 68),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R Z3120 u122 122),(R (R (R Z7264 u58 58) u82 82) u122 122),(R Z3120 u122 122),(R Z3120 u122 122)⟩,(R Z4078 u96 96)⟩⟩,⟨⟨⟨Z146,Z4506,Z146,Z146⟩,⟨(R Z1286 u90 90),(R (R (R Z5454 u36 36) u87 87) u96 96),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2295,(R (R Z6448 u58 58) u122 122),Z2295,Z2295⟩,⟨Z3352,(R (R Z7775 u58 58) u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z4737 u72 72) u90 90),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1496,(R Z5595 u120 120),Z1496,Z1496⟩,⟨(R u49 Z2609 49),(R (R Z6748 u68 68) u82 82),(R u49 Z2609 49),(R u49 Z2609 49)⟩,Z3644⟩,⟨⟨(R u79 Z660 79),(R (R Z4860 u36 36) u72 72),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,(R (R Z5764 u36 36) u112 112),Z1815,Z1815⟩,⟨(R u40 Z2871 40),(R Z7048 u82 82),(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3881⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5011 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z2038 40),Z6050,(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u127 Z3163 127),Z7351,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4134 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4355 u87 87) u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z1005 84),(R Z5054 u120 120),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u42 Z2138 42),Z6158,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u63 Z3237 63),Z7567,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z247,(R Z4582 u36 36),Z247,Z247⟩,⟨Z1357,(R (R Z5507 u87 87) u120 120),Z1357,Z1357⟩,⟨(R u110 (R Z2399 u106 106) 110),(R (R Z6565 u58 58) u122 122),(R u110 (R Z2399 u106 106) 110),(R u110 (R Z2399 u106 106) 110)⟩,Z3488⟩,⟨⟨(R u79 Z544 79),(R (R Z4765 u72 72) u120 120),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1553,(R Z5654 u96 96),Z1553,Z1553⟩,⟨(R u84 Z2682 84),(R Z6843 u68 68),(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3735⟩,⟨⟨Z714,(R (R Z4891 u72 72) u120 120),Z714,Z714⟩,⟨Z1911,(R Z5814 u120 120),Z1911,Z1911⟩,⟨(R u63 Z3036 63),(R Z7183 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R (R Z3994 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4410 u90 90) u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),(R (R Z5138 u36 36) u96 96),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z2223,(R Z6204 u82 82),Z2223,Z2223⟩,⟨(R u127 Z3258 127),Z7644,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z308 15),Z4676,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1397,(R (R Z5536 u90 90) u96 96),Z1397,Z1397⟩,⟨(R u113 Z2525 113),Z6622,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3543⟩,⟨⟨Z594,(R (R Z4820 u72 72) u90 90),Z594,Z594⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5698 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6914 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3793⟩,⟨⟨(R u79 Z743 79),(R Z4960 u87 87),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u40 Z1940 40),(R Z5871 u112 112),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R Z3093 u58 58),(R Z7233 u82 82),(R Z3093 u58 58),(R Z3093 u58 58)⟩,(R Z4030 u72 72)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z4468,(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1245,(R Z5188 u112 112),Z1245,Z1245⟩,⟨(R u42 Z2255 42),Z6318,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R u127 Z3291 127),(R (R Z7722 u58 58) u122 122),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4712 u112 112) u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1464,(R (R Z5562 u90 90) u112 112),Z1464,Z1464⟩,⟨(R u49 Z2544 49),(R (R Z6707 u58 58) u122 122),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3614⟩,⟨⟨(R u15 Z621 15),(R (R Z4846 u72 72) u120 120),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1788 u36 36),(R Z5741 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u86 Z2789 86),(R (R Z6991 u58 58) u122 122),(R u86 Z2789 86),(R u86 Z2789 86)⟩,Z3861⟩,⟨⟨(R u15 Z761 15),Z4989,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u40 Z1983 40),(R Z6006 u68 68),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z3124,(R Z7284 u82 82),Z3124,Z3124⟩,Z4098⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z4518 u96 96),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1291,(R (R (R Z5469 u36 36) u87 87) u112 112),Z1291,Z1291⟩,⟨(R Z2318 u46 46),Z6462,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3372,(R (R Z7816 u58 58) u122 122),Z3372,Z3372⟩⟩,⟨⟨Z486,(R Z4742 u72 72),Z486,Z486⟩,⟨Z1501,(R (R Z5605 u96 96) u120 120),Z1501,Z1501⟩,⟨(R u113 Z2623 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3661⟩,⟨⟨Z688,(R (R Z4866 u36 36) u72 72),Z688,Z688⟩,⟨Z1852,(R Z5777 u36 36),Z1852,Z1852⟩,⟨(R u49 Z2930 49),(R (R Z7067 u58 58) u122 122),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3885⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5019 u36 36),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2045 40),Z6066,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z3175,(R (R Z7369 u58 58) u122 122),Z3175,Z3175⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4368 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1037,(R Z5103 u90 90),Z1037,Z1037⟩,⟨(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R Z6168 u58 58) u122 122),(R (R (R u42 Z2157 42) u46 46) u58 58),(R (R (R u42 Z2157 42) u46 46) u58 58)⟩,⟨(R u63 Z3244 63),Z7586,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z270 u22 22),(R Z4606 u112 112),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1366,(R Z5512 u90 90),Z1366,Z1366⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6570,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3495⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5661 u96 96),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u84 Z2689 84),(R (R (R Z6877 u58 58) u68 68) u122 122),(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3741⟩,⟨⟨Z718,(R (R Z4895 u72 72) u120 120),Z718,Z718⟩,⟨Z1920,(R (R Z5832 u112 112) u120 120),Z1920,Z1920⟩,⟨(R u127 Z3050 127),(R Z7190 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4002 u72 72)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4426 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R Z5146 u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨Z2237,(R Z6228 u82 82),Z2237,Z2237⟩,⟨(R u127 Z3263 127),(R (R Z7659 u58 58) u122 122),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4684 u120 120),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1404,(R (R Z5540 u90 90) u96 96),Z1404,Z1404⟩,⟨(R u113 Z2529 113),(R (R Z6628 u58 58) u122 122),(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3566⟩,⟨⟨Z604,(R (R Z4824 u72 72) u90 90),Z604,Z604⟩,⟨Z1712,(R (R (R Z5713 u36 36) u96 96) u112 112),Z1712,Z1712⟩,⟨(R u113 Z2745 113),Z6930,(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3800⟩,⟨⟨(R u79 Z747 79),(R Z4966 u90 90),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1957,(R Z5958 u68 68),Z1957,Z1957⟩,⟨(R Z3097 u58 58),(R Z7243 u82 82),(R Z3097 u58 58),(R Z3097 u58 58)⟩,(R (R Z4038 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4480,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1261,(R (R (R Z5420 u87 87) u90 90) u96 96),Z1261,Z1261⟩,⟨Z2277,(R (R Z6348 u58 58) u122 122),Z2277,Z2277⟩,⟨Z3319,Z7739,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z449 65),(R Z4720 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1471,(R (R Z5577 u90 90) u112 112),Z1471,Z1471⟩,⟨(R u49 Z2551 49),(R (R Z6712 u58 58) u122 122),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3619⟩,⟨⟨(R u15 Z634 15),(R (R Z4851 u72 72) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1798,(R (R Z5749 u96 96) u112 112),Z1798,Z1798⟩,⟨(R Z2800 u120 120),(R (R Z7015 u58 58) u122 122),(R Z2800 u120 120),(R Z2800 u120 120)⟩,Z3868⟩,⟨⟨(R u15 Z765 15),(R (R Z5002 u36 36) u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2022,(R Z6022 u68 68),Z2022,Z2022⟩,⟨(R u63 Z3136 63),(R (R (R Z7291 u58 58) u82 82) u122 122),(R u63 Z3136 63),(R u63 Z3136 63)⟩,(R Z4106 u112 112)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4538 u96 96) u112 112),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1299,(R Z5479 u87 87),Z1299,Z1299⟩,⟨(R u110 Z2328 110),(R (R Z6492 u58 58) u122 122),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3397,(R (R Z7842 u58 58) u122 122),Z3397,Z3397⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4747 u72 72) u112 112),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1507,(R (R Z5613 u36 36) u112 112),Z1507,Z1507⟩,⟨(R u113 Z2634 113),(R (R Z6762 u68 68) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3689⟩,⟨⟨(R Z695 u46 46),(R Z4871 u72 72),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R (R Z1867 u68 68) u104 104),(R (R Z5785 u36 36) u112 112),(R (R Z1867 u68 68) u104 104),(R (R Z1867 u68 68) u104 104)⟩,⟨(R u113 Z2955 113),(R (R Z7127 u58 58) u122 122),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3923⟩,⟨⟨(R Z888 u20 20),Z5027,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u40 (R Z2052 u36 36) 40),Z6090,(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨(R (R Z3200 u46 46) u58 58),(R (R Z7397 u58 58) u122 122),(R (R Z3200 u46 46) u58 58),(R (R Z3200 u46 46) u58 58)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4378 u90 90) u96 96),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1058 86),(R (R Z5111 u90 90) u112 112),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2189,(R Z6186 u82 82),Z2189,Z2189⟩,⟨(R u127 Z3250 127),(R (R Z7604 u58 58) u122 122),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u86 Z281 86),Z4620,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1382,(R (R Z5521 u90 90) u96 96),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6590,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3505⟩,⟨⟨Z565,(R (R Z4811 u72 72) u87 87),Z565,Z565⟩,⟨(R Z1628 u24 24),(R (R Z5669 u36 36) u120 120),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2706 49),(R (R Z6900 u58 58) u122 122),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3760⟩,⟨⟨(R u15 Z731 15),(R (R Z4901 u72 72) u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u40 Z1925 40),(R Z5836 u120 120),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u127 Z3061 127),(R Z7200 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4010 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4450,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1153 u24 24),(R Z5155 u36 36),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2242,Z6251,Z2242,Z2242⟩,⟨(R u63 Z3267 63),(R (R Z7687 u58 58) u122 122),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u40 Z366 40),(R Z4694 u112 112),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1413,(R (R Z5545 u36 36) u90 90),Z1413,Z1413⟩,⟨(R u113 Z2534 113),(R (R Z6671 u58 58) u122 122),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3589⟩,⟨⟨(R Z613 u68 68),(R (R Z4828 u36 36) u72 72),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨(R Z1759 u106 106),(R (R Z5721 u96 96) u112 112),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨Z2764,(R (R Z6970 u58 58) u122 122),Z2764,Z2764⟩,Z3816⟩,⟨⟨(R u79 Z751 79),(R Z4970 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u110 Z1967 110),(R Z5978 u68 68),(R u110 Z1967 110),(R u110 Z1967 110)⟩,⟨Z3116,(R Z7254 u82 82),Z3116,Z3116⟩,(R Z4046 u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4498 u112 112),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1280,(R (R (R Z5428 u87 87) u90 90) u120 120),Z1280,Z1280⟩,⟨(R (R Z2290 u106 106) u112 112),Z6442,(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3325,(R (R Z7762 u58 58) u122 122),Z3325,Z3325⟩⟩,⟨⟨Z459,(R Z4728 u120 120),Z459,Z459⟩,⟨Z1482,(R (R Z5583 u90 90) u112 112),Z1482,Z1482⟩,⟨(R (R Z2593 u82 82) u122 122),(R (R (R Z6730 u58 58) u68 68) u122 122),(R (R Z2593 u82 82) u122 122),(R (R Z2593 u82 82) u122 122)⟩,Z3635⟩,⟨⟨(R u79 Z648 79),(R (R (R Z4856 u72 72) u96 96) u120 120),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1809,(R (R Z5757 u36 36) u112 112),Z1809,Z1809⟩,⟨(R u127 Z2846 127),(R (R Z7036 u58 58) u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3876⟩,⟨⟨(R u79 Z785 79),(R Z5007 u96 96),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R Z2028 u104 104),(R (R (R Z6028 u58 58) u68 68) u122 122),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z3152 127),(R (R Z7331 u58 58) u122 122),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4546 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1311 u58 58),(R (R Z5496 u87 87) u120 120),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2347,(R (R Z6532 u58 58) u122 122),Z2347,Z2347⟩,Z3437⟩,⟨⟨Z512,(R (R Z4753 u72 72) u87 87),Z512,Z512⟩,⟨Z1516,(R Z5621 u112 112),Z1516,Z1516⟩,⟨Z2647,(R Z6783 u68 68),Z2647,Z2647⟩,Z3707⟩,⟨⟨Z703,(R Z4875 u72 72),Z703,Z703⟩,⟨Z1871,(R Z5792 u112 112),Z1871,Z1871⟩,⟨Z3018,(R (R Z7162 u58 58) u122 122),Z3018,Z3018⟩,(R Z3959 u112 112)⟩,⟨⟨Z935,Z5035,Z935,Z935⟩,⟨Z2121,(R (R Z6099 u58 58) u122 122),Z2121,Z2121⟩,⟨(R u110 Z3211 110),(R (R Z7433 u58 58) u122 122),(R u110 Z3211 110),(R u110 Z3211 110)⟩,(R Z4174 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4188,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u87 87),(R (R Z5051 u112 112) u120 120),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z2133 u106 106),Z6132,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3225 u122 122),(R (R Z7467 u58 58) u122 122),(R Z3225 u122 122),(R Z3225 u122 122)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4574 u36 36) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1350,(R (R Z5504 u87 87) u112 112),Z1350,Z1350⟩,⟨(R (R u110 (R Z2395 u106 106) 110) u112 112),Z6558,(R (R u110 (R Z2395 u106 106) 110) u112 112),(R (R u110 (R Z2395 u106 106) 110) u112 112)⟩,Z3460⟩,⟨⟨(R u15 Z531 15),(R Z4759 u72 72),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1536,(R Z5648 u112 112),Z1536,Z1536⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6836 u68 68),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,Z3718⟩,⟨⟨(R u110 Z710 110),(R Z4881 u72 72),(R u110 Z710 110),(R u110 Z710 110)⟩,⟨Z1899,(R (R Z5811 u112 112) u120 120),Z1899,Z1899⟩,⟨(R u63 Z3030 63),(R Z7177 u82 82),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z3980 u72 72)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4406 u90 90) u112 112),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5135 u120 120),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2214,(R Z6196 u82 82),Z2214,Z2214⟩,⟨(R u127 Z3255 127),(R (R Z7632 u58 58) u122 122),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4638 u120 120),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨Z1393,(R Z5531 u90 90),Z1393,Z1393⟩,⟨(R u49 Z2514 49),(R (R Z6599 u58 58) u122 122),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3539⟩,⟨⟨Z588,(R (R (R Z4816 u36 36) u72 72) u90 90),Z588,Z588⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5679,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2731 113),(R Z6908 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,Z3767⟩,⟨⟨(R u15 Z737 15),(R Z4917 u112 112),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1934,Z5862,Z1934,Z1934⟩,⟨Z3079,(R Z7227 u82 82),Z3079,Z3079⟩,(R Z4020 u72 72)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4460 u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1238,(R Z5168 u112 112),Z1238,Z1238⟩,⟨Z2249,(R (R Z6292 u58 58) u122 122),Z2249,Z2249⟩,⟨(R u63 Z3272 63),Z7700,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4706,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1443 u90 90) u96 96),(R (R Z5555 u90 90) u112 112),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R u113 Z2540 113),(R (R Z6688 u58 58) u122 122),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3596⟩,⟨⟨Z618,(R (R Z4839 u36 36) u72 72),Z618,Z618⟩,⟨Z1765,(R (R Z5729 u96 96) u120 120),Z1765,Z1765⟩,⟨(R Z2778 u22 22),Z6982,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3854⟩,⟨⟨Z758,(R Z4981 u36 36),Z758,Z758⟩,⟨Z1977,(R Z5994 u68 68),Z1977,Z1977⟩,⟨(R Z3121 u122 122),(R Z7270 u82 82),(R Z3121 u122 122),(R Z3121 u122 122)⟩,Z4086⟩⟩,⟨⟨⟨Z152,Z4510,Z152,Z152⟩,⟨Z1287,(R (R Z5455 u87 87) u96 96),Z1287,Z1287⟩,⟨Z2312,Z6451,Z2312,Z2312⟩,⟨Z3353,(R (R Z7786 u58 58) u122 122),Z3353,Z3353⟩⟩,⟨⟨(R u42 Z477 42),(R Z4738 u72 72),(R u42 Z477 42),(R u42 Z477 42)⟩,⟨Z1497,(R (R Z5598 u36 36) u96 96),Z1497,Z1497⟩,⟨(R u49 Z2610 49),(R (R Z6749 u68 68) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3645⟩,⟨⟨Z669,(R (R Z4863 u36 36) u72 72),Z669,Z669⟩,⟨Z1817,(R (R Z5765 u36 36) u120 120),Z1817,Z1817⟩,⟨(R Z2881 u24 24),(R Z7050 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3882⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5015 u36 36),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z2039 40),Z6054,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u127 Z3164 127),(R (R Z7352 u58 58) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4356 u87 87) u112 112),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z5055 u120 120),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R u42 Z2140 42),Z6162,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u63 Z3238 63),(R (R Z7577 u58 58) u122 122),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z258,(R Z4588 u36 36),Z258,Z258⟩,⟨Z1361,(R Z5509 u90 90),Z1361,Z1361⟩,⟨(R (R u110 (R Z2400 u106 106) 110) u112 112),(R (R Z6566 u58 58) u122 122),(R (R u110 (R Z2400 u106 106) 110) u112 112),(R (R u110 (R Z2400 u106 106) 110) u112 112)⟩,Z3489⟩,⟨⟨(R u79 Z545 79),(R Z4767 u72 72),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5658 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u84 Z2683 84),(R (R (R Z6847 u58 58) u68 68) u122 122),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3737⟩,⟨⟨(R u110 Z715 110),(R Z4892 u72 72),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1912,(R Z5815 u120 120),Z1912,Z1912⟩,⟨(R u63 Z3037 63),(R Z7185 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R (R Z3995 u72 72) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4418 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R Z5139 u96 96),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨Z2224,(R Z6214 u82 82),Z2224,Z2224⟩,⟨(R u127 Z3259 127),Z7647,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4678 u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1398,(R (R Z5537 u90 90) u96 96),Z1398,Z1398⟩,⟨(R u113 Z2526 113),Z6624,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3553⟩,⟨⟨Z595,(R (R Z4821 u72 72) u90 90),Z595,Z595⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5704 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6915 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3794⟩,⟨⟨(R u79 Z744 79),(R (R Z4962 u87 87) u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1943,(R Z5872 u120 120),Z1943,Z1943⟩,⟨(R Z3094 u58 58),(R Z7235 u82 82),(R Z3094 u58 58),(R Z3094 u58 58)⟩,(R Z4032 u72 72)⟩⟩,⟨⟨⟨Z88,(R Z4470 u96 96),Z88,Z88⟩,⟨Z1247,(R Z5189 u112 112),Z1247,Z1247⟩,⟨(R u42 Z2258 42),Z6338,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R Z7726 u58 58) u122 122),(R (R (R Z3316 u96 96) u112 112) u120 120),(R (R (R Z3316 u96 96) u112 112) u120 120)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4714 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1465,(R (R Z5563 u90 90) u120 120),Z1465,Z1465⟩,⟨(R u49 Z2545 49),(R (R Z6708 u58 58) u122 122),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3615⟩,⟨⟨(R u15 Z622 15),(R Z4847 u72 72),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1789 u36 36),(R (R Z5743 u96 96) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u86 Z2797 86),Z6993,(R u86 Z2797 86),(R u86 Z2797 86)⟩,Z3863⟩,⟨⟨(R u15 Z762 15),Z4990,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2015,(R Z6008 u68 68),Z2015,Z2015⟩,⟨(R u63 Z3125 63),(R Z7285 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4100⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4520 u96 96),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1293,(R (R (R Z5470 u36 36) u87 87) u120 120),Z1293,Z1293⟩,⟨(R Z2319 u46 46),Z6482,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3375,(R (R Z7817 u58 58) u122 122),Z3375,Z3375⟩⟩,⟨⟨Z496,(R Z4743 u72 72),Z496,Z496⟩,⟨Z1503,(R Z5606 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2624 113),(R (R Z6756 u68 68) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3663⟩,⟨⟨Z692,(R (R Z4867 u36 36) u72 72),Z692,Z692⟩,⟨Z1858,(R (R Z5780 u36 36) u120 120),Z1858,Z1858⟩,⟨(R u49 Z2932 49),(R (R Z7081 u58 58) u122 122),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3886⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5023,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z2046 40),Z6068,(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z3177,(R (R Z7387 u58 58) u122 122),Z3177,Z3177⟩,(R Z4146 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4370 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1038,(R (R Z5104 u90 90) u96 96),Z1038,Z1038⟩,⟨(R (R (R u42 Z2159 42) u46 46) u58 58),(R Z6174 u82 82),(R (R (R u42 Z2159 42) u46 46) u58 58),(R (R (R u42 Z2159 42) u46 46) u58 58)⟩,⟨(R u63 Z3247 63),(R (R Z7587 u58 58) u122 122),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4608 u112 112),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1370,(R (R Z5517 u90 90) u112 112),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6572,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3496⟩,⟨⟨(R u79 Z556 79),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5662 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u84 Z2693 84),(R (R (R Z6882 u58 58) u68 68) u122 122),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3756⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4898 u72 72) u112 112) u120 120),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1922,(R Z5833 u112 112),Z1922,Z1922⟩,⟨(R u127 Z3051 127),(R Z7191 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4004 u72 72)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4430 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,(R Z5147 u96 96),Z1141,Z1141⟩,⟨Z2238,(R (R (R Z6230 u58 58) u82 82) u122 122),Z2238,Z2238⟩,⟨Z3264,(R (R Z7677 u58 58) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z344 79),Z4686,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1406,(R (R Z5541 u90 90) u96 96),Z1406,Z1406⟩,⟨(R u113 Z2530 113),Z6668,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3572⟩,⟨⟨Z607,(R (R Z4825 u72 72) u90 90),Z607,Z607⟩,⟨(R Z1735 u36 36),(R (R (R Z5714 u36 36) u96 96) u120 120),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2750,(R (R Z6931 u58 58) u122 122),Z2750,Z2750⟩,Z3810⟩,⟨⟨(R u79 Z748 79),(R Z4967 u90 90),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u110 Z1958 110),(R (R Z5962 u68 68) u82 82),(R u110 Z1958 110),(R u110 Z1958 110)⟩,⟨Z3105,(R Z7245 u82 82),Z3105,Z3105⟩,(R (R Z4040 u72 72) u120 120)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4490,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1273,(R (R (R Z5421 u36 36) u87 87) u90 90),Z1273,Z1273⟩,⟨Z2278,Z6407,Z2278,Z2278⟩,⟨Z3320,(R (R Z7740 u58 58) u122 122),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z450 65),(R Z4722 u120 120),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1478,(R (R Z5578 u90 90) u120 120),Z1478,Z1478⟩,⟨(R u113 Z2568 113),(R Z6713 u68 68),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3620⟩,⟨⟨(R u79 Z645 79),(R (R Z4853 u72 72) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1799,(R (R Z5750 u96 96) u120 120),Z1799,Z1799⟩,⟨Z2806,(R (R Z7026 u58 58) u122 122),Z2806,Z2806⟩,Z3873⟩,⟨⟨(R u15 Z766 15),(R Z5003 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z2024 u104 104),(R Z6024 u68 68),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u63 Z3138 63),(R (R (R Z7292 u58 58) u82 82) u122 122),(R u63 Z3138 63),(R u63 Z3138 63)⟩,(R Z4108 u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z4540 u96 96) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1300,(R (R Z5484 u87 87) u112 112),Z1300,Z1300⟩,⟨(R u110 Z2329 110),Z6522,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨Z3418,(R (R Z7847 u58 58) u122 122),Z3418,Z3418⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4748 u72 72) u120 120),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1510,(R (R Z5614 u36 36) u120 120),Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R (R (R (R Z6763 u58 58) u68 68) u82 82) u122 122),(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3690⟩,⟨⟨(R Z696 u46 46),(R (R Z4872 u72 72) u112 112),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R Z1868 u68 68),(R (R Z5786 u36 36) u120 120),(R Z1868 u68 68),(R Z1868 u68 68)⟩,⟨(R u113 Z2956 113),(R (R Z7136 u58 58) u122 122),(R u113 Z2956 113),(R u113 Z2956 113)⟩,(R Z3931 u96 96)⟩,⟨⟨(R Z889 u22 22),Z5030,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u40 (R Z2053 u36 36) 40),Z6094,(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R Z3201 u46 46),Z7412,(R Z3201 u46 46),(R Z3201 u46 46)⟩,Z4166⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4388 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1059 86),(R (R Z5112 u90 90) u120 120),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2191,(R Z6190 u82 82),Z2191,Z2191⟩,⟨(R u127 Z3251 127),(R (R Z7611 u58 58) u122 122),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z282,Z4628,Z282,Z282⟩,⟨Z1388,(R (R Z5522 u36 36) u90 90),Z1388,Z1388⟩,⟨(R Z2477 u46 46),Z6594,(R Z2477 u46 46),(R Z2477 u46 46)⟩,Z3506⟩,⟨⟨Z579,(R (R Z4812 u72 72) u87 87),Z579,Z579⟩,⟨Z1629,(R Z5670 u36 36),Z1629,Z1629⟩,⟨(R u49 Z2707 49),(R Z6901 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3762⟩,⟨⟨(R u15 Z732 15),(R (R Z4902 u72 72) u120 120),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u40 Z1927 40),(R (R Z5857 u112 112) u120 120),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u127 Z3062 127),(R (R (R Z7201 u58 58) u82 82) u122 122),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4012 u36 36) u72 72)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4452,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1154 u24 24),(R Z5156 u36 36),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u42 Z2243 42),Z6264,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u63 Z3268 63),Z7689,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4696 u112 112),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u84 Z1428 84),(R (R (R Z5547 u36 36) u90 90) u112 112),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u113 Z2535 113),(R (R Z6672 u58 58) u122 122),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3591⟩,⟨⟨Z614,(R Z4832 u72 72),Z614,Z614⟩,⟨(R Z1760 u106 106),(R (R Z5722 u96 96) u120 120),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2767,Z6972,Z2767,Z2767⟩,Z3817⟩,⟨⟨(R u79 Z752 79),(R (R Z4975 u90 90) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u110 Z1968 110),(R Z5982 u68 68),(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨Z3117,(R Z7255 u82 82),Z3117,Z3117⟩,Z4070⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4500 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R Z1282 u90 90),(R (R Z5439 u87 87) u112 112),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2291 u106 106) u112 112),Z6444,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3326,Z7766,Z3326,Z3326⟩⟩,⟨⟨(R u42 Z466 42),Z4730,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1490,(R (R Z5584 u90 90) u120 120),Z1490,Z1490⟩,⟨Z2594,(R (R Z6731 u68 68) u82 82),Z2594,Z2594⟩,Z3639⟩,⟨⟨(R u79 Z656 79),(R (R Z4857 u72 72) u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,(R (R Z5758 u36 36) u120 120),Z1812,Z1812⟩,⟨(R u127 Z2849 127),(R Z7037 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3878⟩,⟨⟨(R (R (R Z810 u72 72) u96 96) u112 112),(R (R Z5008 u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112),(R (R (R Z810 u72 72) u96 96) u112 112)⟩,⟨(R u40 Z2032 40),Z6030,(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u127 Z3153 127),Z7332,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4550 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1314 u58 58),(R Z5497 u87 87),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨(R u110 Z2382 110),Z6534,(R u110 Z2382 110),(R u110 Z2382 110)⟩,Z3451⟩,⟨⟨(R u15 Z518 15),(R (R Z4754 u72 72) u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1519,Z5623,Z1519,Z1519⟩,⟨Z2652,(R Z6807 u68 68),Z2652,Z2652⟩,Z3708⟩,⟨⟨(R u110 Z704 110),(R Z4877 u72 72),(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1892,(R Z5793 u120 120),Z1892,Z1892⟩,⟨(R u63 Z3019 63),(R (R Z7166 u58 58) u122 122),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3963 u120 120)⟩,⟨⟨(R Z940 u20 20),(R Z5043 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2125,(R (R Z6100 u58 58) u122 122),Z2125,Z2125⟩,⟨(R u110 Z3213 110),Z7436,(R u110 Z3213 110),(R u110 Z3213 110)⟩,(R Z4176 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4353 u87 87) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z5052 u112 112),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2134 u106 106),Z6138,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3232 63),(R (R Z7482 u58 58) u122 122),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4576 u36 36) u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1355,(R (R Z5505 u87 87) u112 112),Z1355,Z1355⟩,⟨(R (R u110 (R Z2396 u106 106) 110) u112 112),Z6562,(R (R u110 (R Z2396 u106 106) 110) u112 112),(R (R u110 (R Z2396 u106 106) 110) u112 112)⟩,Z3465⟩,⟨⟨(R u79 Z539 79),(R Z4760 u72 72),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u86 Z1546 86),(R Z5650 u120 120),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R (R Z6838 u58 58) u68 68) u122 122),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,Z3719⟩,⟨⟨(R u110 Z712 110),(R Z4882 u72 72),(R u110 Z712 110),(R u110 Z712 110)⟩,⟨Z1900,(R Z5812 u112 112),Z1900,Z1900⟩,⟨(R u63 Z3031 63),(R Z7178 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R (R Z3990 u72 72) u87 87)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4407 u90 90) u112 112),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 Z1110 86),Z5136,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2217,(R Z6198 u82 82),Z2217,Z2217⟩,⟨(R u127 Z3256 127),Z7633,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z295 u72 72),(R Z4640 u120 120),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1394,(R (R (R Z5532 u36 36) u90 90) u96 96),Z1394,Z1394⟩,⟨(R u49 Z2516 49),(R (R Z6600 u58 58) u122 122),(R u49 Z2516 49),(R u49 Z2516 49)⟩,Z3540⟩,⟨⟨Z589,(R (R Z4817 u72 72) u90 90),Z589,Z589⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5683 u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2732 113),(R Z6909 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,Z3773⟩,⟨⟨(R u15 Z741 15),(R Z4918 u120 120),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u40 Z1936 40),(R (R Z5869 u112 112) u120 120),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z3091,(R Z7228 u82 82),Z3091,Z3091⟩,(R Z4026 u72 72)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4462,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1239,(R Z5169 u120 120),Z1239,Z1239⟩,⟨Z2252,Z6310,Z2252,Z2252⟩,⟨(R u63 Z3273 63),Z7707,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4708,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1447,(R (R Z5556 u90 90) u120 120),Z1447,Z1447⟩,⟨Z2541,Z6702,Z2541,Z2541⟩,Z3602⟩,⟨⟨(R u15 Z619 15),(R Z4843 u72 72),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1786 u36 36),(R Z5731 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z2779 u22 22),Z6989,(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3858⟩,⟨⟨(R u15 Z759 15),(R Z4987 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u40 Z1978 40),(R Z5998 u68 68),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3122,(R (R (R Z7271 u58 58) u82 82) u122 122),Z3122,Z3122⟩,Z4088⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4512,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1289,(R (R (R Z5460 u87 87) u96 96) u112 112),Z1289,Z1289⟩,⟨(R Z2316 u46 46),Z6454,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3357,(R (R Z7807 u58 58) u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z4740 u72 72) u96 96),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1499,(R Z5599 u96 96),Z1499,Z1499⟩,⟨(R u113 Z2621 113),(R (R Z6752 u68 68) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3649⟩,⟨⟨Z671,(R (R (R Z4864 u36 36) u72 72) u112 112),Z671,Z671⟩,⟨Z1846,(R (R Z5775 u36 36) u112 112),Z1846,Z1846⟩,⟨Z2912,(R Z7051 u82 82),Z2912,Z2912⟩,Z3883⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z5017 u36 36) u112 112),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z2040 40),Z6062,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3165 127),(R (R Z7361 u58 58) u122 122),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4358 u87 87) u120 120),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 (R (R Z1020 u68 68) u82 82) 84),(R (R Z5098 u87 87) u112 112),(R u84 (R (R Z1020 u68 68) u82 82) 84),(R u84 (R (R Z1020 u68 68) u82 82) 84)⟩,⟨(R u42 Z2145 42),(R (R Z6166 u58 58) u122 122),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u63 Z3241 63),Z7579,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z262,Z4600,Z262,Z262⟩,⟨Z1363,(R (R Z5510 u90 90) u96 96),Z1363,Z1363⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6567 u58 58) u122 122),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3491⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4799 u72 72) u87 87) u90 90),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5659 u96 96) u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2687,(R (R (R Z6862 u58 58) u68 68) u122 122),Z2687,Z2687⟩,Z3738⟩,⟨⟨(R u110 Z716 110),(R Z4893 u72 72),(R u110 Z716 110),(R u110 Z716 110)⟩,⟨Z1918,(R Z5824 u112 112),Z1918,Z1918⟩,⟨(R u127 Z3045 127),(R Z7186 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z3998 u72 72)⟩⟩,⟨⟨⟨Z35,Z4422,Z35,Z35⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5144 u96 96) u112 112),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2235,(R Z6222 u82 82),Z2235,Z2235⟩,⟨(R u127 Z3260 127),Z7650,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4680 u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1400,(R (R (R Z5538 u90 90) u96 96) u112 112),Z1400,Z1400⟩,⟨(R u113 Z2527 113),(R (R Z6625 u58 58) u122 122),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3555⟩,⟨⟨Z601,(R (R (R Z4822 u72 72) u90 90) u112 112),Z601,Z601⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5707,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2743 113),(R (R (R Z6916 u58 58) u82 82) u122 122),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3795⟩,⟨⟨(R u79 Z745 79),(R (R Z4963 u87 87) u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u110 Z1955 110),Z5943,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R Z3095 u58 58),(R Z7236 u82 82),(R Z3095 u58 58),(R Z3095 u58 58)⟩,(R (R Z4034 u72 72) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4476 u36 36),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1248,Z5192,Z1248,Z1248⟩,⟨Z2261,(R (R Z6346 u58 58) u122 122),Z2261,Z2261⟩,⟨Z3317,Z7730,Z3317,Z3317⟩⟩,⟨⟨(R u65 Z446 65),(R Z4716 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1467,(R (R Z5573 u90 90) u112 112),Z1467,Z1467⟩,⟨(R u49 Z2547 49),(R (R Z6710 u58 58) u122 122),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3616⟩,⟨⟨(R u15 Z630 15),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1796,(R (R (R Z5747 u96 96) u112 112) u120 120),Z1796,Z1796⟩,⟨(R u86 Z2798 86),Z6996,(R u86 Z2798 86),(R u86 Z2798 86)⟩,Z3864⟩,⟨⟨(R u15 Z763 15),(R Z4991 u96 96),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2016,(R Z6010 u68 68),Z2016,Z2016⟩,⟨(R u63 Z3127 63),(R (R (R Z7286 u58 58) u82 82) u122 122),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4102⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4530 u96 96),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1294,(R (R Z5477 u87 87) u112 112),Z1294,Z1294⟩,⟨(R u110 Z2326 110),Z6486,(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨Z3378,(R (R Z7836 u58 58) u122 122),Z3378,Z3378⟩⟩,⟨⟨(R Z506 u90 90),(R Z4745 u72 72),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1504,(R Z5607 u96 96),Z1504,Z1504⟩,⟨(R u113 Z2632 113),(R (R Z6759 u68 68) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3665⟩,⟨⟨(R Z693 u46 46),(R Z4868 u72 72),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1865 u104 104),(R (R (R Z5783 u36 36) u112 112) u120 120),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z7106 u58 58) u122 122),(R u113 Z2952 113),(R u113 Z2952 113)⟩,(R Z3895 u72 72)⟩,⟨⟨(R (R Z885 u20 20) u22 22),(R Z5025 u112 112),(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨(R u40 Z2050 40),Z6070,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨(R (R Z3198 u46 46) u58 58),(R (R Z7391 u58 58) u122 122),(R (R Z3198 u46 46) u58 58),(R (R Z3198 u46 46) u58 58)⟩,(R Z4150 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4374 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1048 u22 22),(R (R Z5105 u36 36) u90 90),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R (R u42 Z2161 42) u46 46) u58 58),(R Z6176 u82 82),(R (R (R u42 Z2161 42) u46 46) u58 58),(R (R (R u42 Z2161 42) u46 46) u58 58)⟩,⟨(R u127 Z3248 127),Z7595,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z272 u22 22),(R Z4610 u120 120),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1371,(R (R Z5518 u90 90) u120 120),Z1371,Z1371⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6578,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3498⟩,⟨⟨(R u79 Z557 79),(R (R (R Z4809 u72 72) u87 87) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5663 u36 36),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2694 u120 120),(R (R (R Z6883 u58 58) u68 68) u122 122),(R Z2694 u120 120),(R Z2694 u120 120)⟩,Z3758⟩,⟨⟨(R u15 Z727 15),(R (R Z4899 u72 72) u112 112),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z5834 u112 112),Z1923,Z1923⟩,⟨(R u127 Z3056 127),(R Z7194 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4006 u72 72) u96 96)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4434,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1142,(R (R Z5153 u36 36) u112 112),Z1142,Z1142⟩,⟨Z2240,(R (R (R Z6231 u58 58) u82 82) u122 122),Z2240,Z2240⟩,⟨(R u63 Z3265 63),(R (R Z7681 u58 58) u122 122),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z4690,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1407,(R (R Z5542 u36 36) u90 90),Z1407,Z1407⟩,⟨(R u113 Z2531 113),(R (R Z6669 u58 58) u122 122),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3575⟩,⟨⟨Z610,(R Z4826 u72 72),Z610,Z610⟩,⟨Z1750,(R (R Z5715 u36 36) u96 96),Z1750,Z1750⟩,⟨Z2753,Z6960,Z2753,Z2753⟩,Z3811⟩,⟨⟨(R u79 Z749 79),(R (R Z4968 u90 90) u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u110 Z1959 110),(R (R Z5964 u68 68) u82 82),(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨Z3107,(R (R (R Z7247 u58 58) u82 82) u122 122),Z3107,Z3107⟩,(R Z4042 u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4492,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1274,(R (R Z5422 u87 87) u90 90),Z1274,Z1274⟩,⟨Z2288,Z6410,Z2288,Z2288⟩,⟨Z3321,(R (R Z7747 u58 58) u122 122),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z452 65),(R Z4724 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1479,(R (R (R Z5581 u90 90) u112 112) u120 120),Z1479,Z1479⟩,⟨(R u113 Z2570 113),(R (R Z6714 u68 68) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3632⟩,⟨⟨(R u79 Z646 79),(R (R Z4854 u72 72) u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1800,(R (R Z5751 u96 96) u120 120),Z1800,Z1800⟩,⟨(R u63 Z2815 63),(R (R Z7030 u58 58) u122 122),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3874⟩,⟨⟨(R u15 Z767 15),(R Z5004 u96 96),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2025 u104 104),(R (R (R Z6026 u58 58) u68 68) u122 122),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u63 Z3140 63),(R (R Z7306 u58 58) u122 122),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4110 u120 120)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4542 u96 96) u120 120),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1302,(R (R Z5485 u87 87) u120 120),Z1302,Z1302⟩,⟨(R u110 Z2330 110),(R (R Z6530 u58 58) u122 122),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3420,(R (R Z7848 u58 58) u122 122),Z3420,Z3420⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4749 u72 72),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1512,(R Z5615 u36 36),Z1512,Z1512⟩,⟨(R u113 Z2636 113),(R Z6768 u68 68),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3694⟩,⟨⟨(R Z697 u46 46),(R (R Z4873 u72 72) u120 120),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5787 u36 36) u120 120),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z7144 u58 58) u122 122),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3939⟩,⟨⟨Z917,(R Z5032 u112 112),Z917,Z917⟩,⟨Z2083,Z6096,Z2083,Z2083⟩,⟨(R (R Z3202 u46 46) u58 58),(R (R Z7422 u58 58) u122 122),(R (R Z3202 u46 46) u58 58),(R (R Z3202 u46 46) u58 58)⟩,Z4168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4398 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1075 u87 87),(R Z5114 u90 90),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨Z2210,(R Z6191 u82 82),Z2210,Z2210⟩,⟨(R u127 Z3252 127),(R (R Z7622 u58 58) u122 122),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u86 Z283 86),Z4632,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨Z1389,(R Z5523 u90 90),Z1389,Z1389⟩,⟨(R u49 Z2509 49),Z6596,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3517⟩,⟨⟨Z580,(R (R Z4813 u72 72) u90 90),Z580,Z580⟩,⟨(R Z1630 u24 24),(R Z5671 u36 36),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2717 49),(R Z6902 u82 82),(R u49 Z2717 49),(R u49 Z2717 49)⟩,Z3763⟩,⟨⟨(R u15 Z733 15),Z4909,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u40 Z1928 40),(R Z5858 u112 112),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u127 Z3063 127),(R Z7216 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z4014 u72 72)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4454 u112 112),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1155,(R Z5161 u112 112),Z1155,Z1155⟩,⟨(R u42 Z2245 42),Z6288,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3269 63),Z7692,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z406,(R Z4698 u120 120),Z406,Z406⟩,⟨(R u84 Z1429 84),(R (R (R Z5548 u36 36) u90 90) u120 120),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u113 Z2536 113),Z6678,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3593⟩,⟨⟨(R Z615 u68 68),(R (R Z4834 u72 72) u112 112),(R Z615 u68 68),(R Z615 u68 68)⟩,⟨Z1761,(R Z5723 u96 96),Z1761,Z1761⟩,⟨Z2774,Z6974,Z2774,Z2774⟩,Z3823⟩,⟨⟨(R u79 Z753 79),(R (R Z4976 u90 90) u120 120),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1969,(R Z5986 u68 68),Z1969,Z1969⟩,⟨(R Z3118 u122 122),(R (R (R Z7256 u58 58) u82 82) u122 122),(R Z3118 u122 122),(R Z3118 u122 122)⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4502 u120 120),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1283 u90 90),(R (R Z5450 u87 87) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2292 u106 106),(R (R Z6446 u58 58) u122 122),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3328,(R (R Z7767 u58 58) u122 122),Z3328,Z3328⟩⟩,⟨⟨Z471,(R Z4733 u72 72),Z471,Z471⟩,⟨Z1494,(R (R Z5585 u90 90) u120 120),Z1494,Z1494⟩,⟨(R u49 Z2597 49),(R Z6738 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3641⟩,⟨⟨(R u79 Z657 79),(R (R Z4858 u72 72) u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1813,(R Z5759 u36 36),Z1813,Z1813⟩,⟨(R (R Z2855 u87 87) u120 120),(R Z7038 u82 82),(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,Z3879⟩,⟨⟨Z811,(R (R Z5009 u96 96) u120 120),Z811,Z811⟩,⟨(R u40 Z2033 40),(R Z6034 u82 82),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u127 Z3154 127),Z7343,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4118⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4560 u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1341,(R (R Z5499 u87 87) u112 112),Z1341,Z1341⟩,⟨(R u110 Z2383 110),Z6536,(R u110 Z2383 110),(R u110 Z2383 110)⟩,Z3452⟩,⟨⟨(R u15 Z519 15),(R Z4756 u72 72),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1525 u22 22),Z5626,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2658,(R (R (R Z6817 u58 58) u68 68) u122 122),Z2658,Z2658⟩,Z3710⟩,⟨⟨(R u110 Z706 110),(R Z4878 u72 72),(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1893,(R Z5803 u112 112),Z1893,Z1893⟩,⟨(R u63 Z3023 63),(R (R Z7171 u58 58) u122 122),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z3974 u72 72)⟩,⟨⟨(R Z941 u20 20),(R Z5044 u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2128,(R Z6102 u82 82),Z2128,Z2128⟩,⟨(R u110 Z3217 110),(R (R Z7443 u58 58) u122 122),(R u110 Z3217 110),(R u110 Z3217 110)⟩,(R Z4178 u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25367 ok25367)
