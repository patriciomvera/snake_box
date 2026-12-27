import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28089 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424599) (lf 13288276038) (lf 57349)) (node (lf 11342766245) (lf 92363272028176) (lf 11342766245) (lf 11342766245)) (node (lf 131405666967755) (lf 1135039055815114796) (lf 131405666967755) (lf 131405666967755)) (node (lf 9224444023324234301610) (lf 747687700647411720) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217707533) (lf 113262784528400) (lf 42334217707533) (lf 42334217707533)) (node (lf 7583834157) (lf 123151745384464) (lf 7583834157) (lf 7583834157)) (node (lf 134705007206611) (lf 7600959378354602573878) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320661) (lf 108861046964236) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14429905047) (lf 123156241842220) (lf 14429905047) (lf 14429905047)) (node (lf 66524279136297) (lf 9298113862040845713436) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605901) (lf 9150539933640156676168) (lf 68725718605901) (lf 68725718605901)) (node (lf 139105067245789) (lf 6789203550022498926628) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1826977) (lf 109964249628744) (lf 1826977) (lf 1826977)) (node (lf 1597507) (lf 1080959575597105196) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1004396186398179364) (lf 1892515) (lf 1892515)) (node (lf 3359007) (lf 9002839868166017318962) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3162467) (lf 134154512400466) (lf 1335443)) (node (lf 1053944578863022218) (lf 117653515894800) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 44535523123217) (lf 1135002771931004974) (lf 44535523123217) (lf 44535523123217)) (node (lf 138554573168874) (lf 1098976173398310920) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 11745222791) (lf 878301993364799516) (lf 11745222791) (lf 11745222791)) (node (lf 1089971177395601554) (lf 1080987063388209168) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 65426915254295) (lf 7896107285733515526202) (lf 65426915254295) (lf 65426915254295)) (node (lf 8121147447) (lf 936825694213242892) (lf 8121147447) (lf 8121147447))) (node (node (lf 14698127515) (lf 1116999921649516590) (lf 14698127515) (lf 14698127515)) (node (lf 103916399648923) (lf 1080956277062205480) (lf 103916399648923) (lf 103916399648923)) (node (lf 139103053766869) (lf 1080980466318344268) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 7674692301558441803812) (lf 1007735) (lf 1007735))) (node (node (lf 6510092321) (lf 119859854393420) (lf 6510092321) (lf 6510092321)) (node (lf 113812943986823) (lf 1116992771199516716) (lf 113812943986823) (lf 113812943986823)) (node (lf 16443547813) (lf 1062972119015325738) (lf 16443547813) (lf 16443547813)) (node (lf 3195179) (lf 1062947375842787378) (lf 3195179) (lf 3195179)))) (node (node (node (lf 11208351879) (lf 3424633) (lf 1098992666073038928) (lf 11208351879)) (node (lf 7315365933) (lf 1116988373152940048) (lf 7315365933) (lf 7315365933)) (node (lf 132505178595529) (lf 5100798004) (lf 132505178595529) (lf 132505178595529)) (node (lf 8855513644349823500462) (lf 1062963868517138440) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10403094675) (lf 1135014318951071772) (lf 10403094675) (lf 10403094675)) (node (lf 31339638464533) (lf 927827290380140572) (lf 31339638464533) (lf 31339638464533)) (node (lf 53332287348809) (lf 123151745384512) (lf 53332287348809) (lf 53332287348809)) (node (lf 113643749955258445950812216) (lf 7674647256766074994708) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 85837127663781805736230924) (lf 954863187500105782) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064504365) (lf 900812289283194920) (lf 33539064504365) (lf 33539064504365)) (node (lf 778327) (lf 9150548947436481200212) (lf 778327) (lf 778327)) (node (lf 8658067521) (lf 936838888352776228) (lf 8658067521) (lf 8658067521))) (node (node (lf 88255274378863047984037892) (lf 1135020368882270286) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 927851479636181036) (lf 1663051) (lf 1663051)) (node (lf 16711999657) (lf 1062972120223285308) (lf 16711999657) (lf 16711999657)) (node (lf 3440955) (lf 134152767569976) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 1071961176664227982) (lf 116553870213136) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 133605361377491) (lf 963886874261880884) (lf 133605361377491) (lf 133605361377491)) (node (lf 16443662515) (lf 93467883945996) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 107214061027372) (lf 117108525670547) (lf 117108525670547)) (node (lf 135802102669491) (lf 900805692213428252) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 1080983764853276736) (lf 138003542139091) (lf 138003542139091)) (node (lf 16980598971) (lf 134150351650836) (lf 16980598971) (lf 16980598971))) (node (node (lf 6936696433977169445004) (lf 1008913531397734458) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 7896161319033439420456) (lf 139100906021021) (lf 139100906021021)) (node (lf 843877) (lf 891789696731439116) (lf 843877) (lf 843877)) (node (lf 3293449) (lf 8117513239619590307878) (lf 3293449) (lf 3293449))) (node (node (lf 127005875364007) (lf 1117012567442522202) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551710733) (lf 1008919572671741996) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117024664419893416) (lf 1062972121162809418) (lf 1117024664419893416) (lf 1117024664419893416)) (node (lf 3162443) (lf 115461338054716) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1106053) (lf 3391835) (lf 115462277578826) (lf 1106053)) (node (lf 1400875) (lf 1008898681950502928) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 1135002771930906670) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 936838887815544840) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 85771370446980) (lf 119859854393360) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583637521) (lf 1080977167783411728) (lf 7583637521) (lf 7583637521)) (node (lf 134155184283858) (lf 9150485880549023481910) (lf 134155184283858) (lf 134155184283858)) (node (lf 136905641205973) (lf 9395961868) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10738647188) (lf 136350381572140) (lf 10738647188) (lf 10738647188)) (node (lf 66524816023593) (lf 783718697226567720) (lf 66524816023593) (lf 66524816023593)) (node (lf 68725987057749) (lf 8855401035659521736776) (lf 68725987057749) (lf 68725987057749)) (node (lf 139105067049149) (lf 7674647265562168016932) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826971) (lf 981894683016511560) (lf 1826971) (lf 1826971)) (node (lf 1630403) (lf 102258474123308) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 12819136548) (lf 1990851) (lf 1990851)) (node (lf 3522847) (lf 9002857882564526833714) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2483101701) (lf 3244397) (lf 129757136912476) (lf 2483101701)) (node (lf 3020251149) (lf 136347495268368) (lf 3020251149) (lf 3020251149)) (node (lf 53331750395977) (lf 8855392014166615818286) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584211023) (lf 101160975794184) (lf 7584211023) (lf 7584211023))) (node (node (lf 1140973577) (lf 89620667269148) (lf 1140973577) (lf 1140973577)) (node (lf 31339638579237) (lf 1135039055815114768) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164807) (lf 109956263641152) (lf 135804116164807) (lf 135804116164807)) (node (lf 16712130775) (lf 6567779561946705330196) (lf 16712130775) (lf 16712130775))) (node (node (lf 14698373275) (lf 113262784528436) (lf 14698373275) (lf 14698373275)) (node (lf 138001260109995) (lf 7379481348182792060968) (lf 138001260109995) (lf 138001260109995)) (node (lf 123709890928797) (lf 1008923970718318668) (lf 123709890928797) (lf 123709890928797)) (node (lf 2056431) (lf 9002857874867945439268) (lf 2056431) (lf 2056431))) (node (node (lf 303139) (lf 136352529055820) (lf 303139) (lf 303139)) (node (lf 7896134315035445444742) (lf 1135009369000722476) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2023655) (lf 14966734898) (lf 2023655) (lf 2023655)) (node (lf 3408175) (lf 7453331383668640809016) (lf 3408175) (lf 3408175)))) (node (node (node (lf 13356032135) (lf 3187075) (lf 1099008059235991640) (lf 13356032135)) (node (lf 59926403915789) (lf 109955995041808) (lf 59926403915789) (lf 59926403915789)) (node (lf 123159329751240) (lf 131948912050228) (lf 123159329751240) (lf 123159329751240)) (node (lf 16175194349) (lf 7453151215494289850380) (lf 16175194349) (lf 16175194349))) (node (node (lf 14161207443) (lf 878301994170105896) (lf 14161207443) (lf 14161207443)) (node (lf 64325524299813) (lf 1008892084880769052) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769429) (lf 954876376337989696) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130805) (lf 6936804515414115024916) (lf 16712130805) (lf 16712130805))) (node (node (lf 103914386186381) (lf 1008913531129298998) (lf 103914386186381) (lf 103914386186381)) (node (lf 68723570860077) (lf 1080956277062369320) (lf 68723570860077) (lf 68723570860077)) (node (lf 1827031) (lf 9150593984532266614870) (lf 1827031) (lf 1827031)) (node (lf 8657969249) (lf 990882084149723172) (lf 8657969249) (lf 8657969249))) (node (node (lf 1026913085091496068) (lf 1080980471888609364) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 120410416439435) (lf 1008916274136809516) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175112361) (lf 14966931530) (lf 16175112361) (lf 16175112361)) (node (lf 3375425) (lf 909828285704781880) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11476770955) (lf 10939105296) (lf 11476770955) (lf 11476770955)) (node (lf 3154485265) (lf 131948912050192) (lf 3154485265) (lf 3154485265)) (node (lf 8929206032956583854226) (lf 1135023662652096564) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16846315699) (lf 6936804511016068513804) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108525670533) (lf 4295327779) (lf 117108525670533) (lf 117108525670533)) (node (lf 135801968320663) (lf 900805692481929244) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 927851479636213832) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846250171) (lf 1062930883168370708) (lf 16846250171) (lf 16846250171))) (node (node (lf 8117414155484147122316) (lf 109964249595968) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 138551150198940) (lf 9150548923247225389096) (lf 138551150198940) (lf 138551150198940)) (node (lf 942183) (lf 1062972117002059788) (lf 942183) (lf 942183)) (node (lf 3293453) (lf 9002857878166480322602) (lf 3293453) (lf 3293453))) (node (node (lf 8486322021408760414342) (lf 1117015865977405536) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 59929625468941) (lf 1080980466318344236) (lf 59929625468941) (lf 59929625468941)) (node (lf 7315742763) (lf 1099000918718709842) (lf 7315742763) (lf 7315742763)) (node (lf 3359055) (lf 134153036005436) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1597573) (lf 3318163) (lf 134153975529546) (lf 1597573)) (node (lf 90068884532266470469812234) (lf 3490021392) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092016033906830) (lf 900815587818078254) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 110016382146554406048989228) (lf 801731996492808200) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 85771370446980) (lf 131954482479120) (lf 85771370446980) (lf 85771370446980)) (node (lf 11216124835160998084624) (lf 1008922871206674448) (lf 11216124835160998084624) (lf 11216124835160998084624)) (node (lf 1098999269653364884) (lf 9150548930943806783542) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135043461982863572) (lf 7453376395475658784780) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 12349341844) (lf 107214061076526) (lf 12349341844) (lf 12349341844)) (node (lf 16711622825) (lf 92363272060968) (lf 16711622825) (lf 16711622825)) (node (lf 68725987057693) (lf 8855446071655795523656) (lf 68725987057693) (lf 68725987057693)) (node (lf 139104127525053) (lf 6936804524210208047140) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1826959) (lf 1135017070347386952) (lf 1826959) (lf 1826959)) (node (lf 47834058006599) (lf 116553870114860) (lf 47834058006599) (lf 47834058006599)) (node (lf 7852630117) (lf 1004418176631062564) (lf 7852630117) (lf 7852630117)) (node (lf 3260709) (lf 115460666966066) (lf 3260709) (lf 3260709)))) (node (node (node (lf 10000375941) (lf 3457393) (lf 8707773038774536716358) (lf 10000375941)) (node (lf 59926403964965) (lf 95661806960656) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395921) (lf 100059853537332) (lf 53331750395921) (lf 53331750395921)) (node (lf 16175194343) (lf 13288128520) (lf 16175194343) (lf 16175194343))) (node (node (lf 2214731785) (lf 954852741669879836) (lf 2214731785) (lf 2214731785)) (node (lf 33538661834773) (lf 756690504405811228) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951430) (lf 981894675969933376) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16577781975) (lf 7305649324896429572116) (lf 16577781975) (lf 16577781975))) (node (node (lf 33537050976269) (lf 123158389325876) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 837761893560385576) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1008927827197329564) (lf 1135026961187029068) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2023647) (lf 115459727441956) (lf 2023647) (lf 2023647))) (node (node (lf 1351843) (lf 963883580894396494) (lf 1351843) (lf 1351843)) (node (lf 1646665) (lf 116553870213164) (lf 1646665) (lf 1646665)) (node (lf 16040911015) (lf 1004406083345154104) (lf 16040911015) (lf 16040911015)) (node (lf 3227955) (lf 9002857885863061717048) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9740205138888510980100) (lf 3416479) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 91277957943849737030778894) (lf 100059853537296) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131956429430984) (lf 954873077803057204) (lf 131956429430984) (lf 131956429430984)) (node (lf 132507124990160) (lf 90169349013516) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 7748434236364146507923) (lf 954870334661230632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93091568025198314593337364) (lf 837755296490618908) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 51133398278219) (lf 981901273039798336) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905708437688) (lf 7674692292762348781588) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 121506840682645) (lf 107214866481210) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723839311925) (lf 7822320299542938452008) (lf 68723839311925) (lf 68723839311925)) (node (lf 106389051217826615441096736) (lf 1004384090159480844) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 3219847) (lf 97867675353126) (lf 3219847) (lf 3219847))) (node (node (lf 88859811084653856798556166) (lf 1008923977362178134) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1053955576127045770) (lf 113254932774956) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16712081609) (lf 14966997074) (lf 16712081609) (lf 16712081609)) (node (lf 3522881) (lf 9002947957855609290808) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11476885643) (lf 13086654480) (lf 11476885643) (lf 11476885643)) (node (lf 7583686697) (lf 927851479636181008) (lf 7583686697) (lf 7583686697)) (node (lf 64327403610195) (lf 1135030259721961524) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867093) (lf 8707691942095406694412) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1237139) (lf 109962102112300) (lf 1237139) (lf 1237139)) (node (lf 9076653869361651826838) (lf 963856087936237596) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 1008916274136842312) (lf 1810525) (lf 1810525)) (node (lf 68727732084797) (lf 7674593222366639472676) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 270351) (lf 117660831105088) (lf 270351) (lf 270351)) (node (lf 516155) (lf 837765192095219756) (lf 516155) (lf 516155)) (node (lf 1892581) (lf 12819005460) (lf 1892581) (lf 1892581)) (node (lf 3293461) (lf 7748542331546732412970) (lf 3293461) (lf 3293461))) (node (node (lf 22542605918217) (lf 1135043458626453624) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1080981565829988396) (lf 1695823) (lf 1695823)) (node (lf 16846266603) (lf 846753699786227720) (lf 16846266603) (lf 16846266603)) (node (lf 3490127) (lf 936852082492309564) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1597575) (lf 3473761) (lf 134154378182736) (lf 1597575)) (node (lf 129205167022219) (lf 109955994976272) (lf 129205167022219) (lf 129205167022219)) (node (lf 62127843434573) (lf 981880382318706734) (lf 62127843434573) (lf 62127843434573)) (node (lf 139104396091621) (lf 11408850952) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 5301739535) (lf 89620667007004) (lf 5301739535) (lf 5301739535)) (node (lf 102816619585683) (lf 1080981565829988368) (lf 102816619585683) (lf 102816619585683)) (node (lf 65426915254355) (lf 963872580610555962) (lf 65426915254355) (lf 65426915254355)) (node (lf 2023543) (lf 909804096448970764) (lf 2023543) (lf 2023543))) (node (node (lf 6107389979) (lf 954870335063883822) (lf 6107389979) (lf 6107389979)) (node (lf 94902964506261946789871642) (lf 954855485616783400) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 68725718491165) (lf 1008919572671742028) (lf 68725718491165) (lf 68725718491165)) (node (lf 1139548160517701820) (lf 8707691955289546227748) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 4362346525) (lf 116561319460940) (lf 4362346525) (lf 4362346525)) (node (lf 98531217785703672605851654) (lf 100059853537324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2007269) (lf 12819152934) (lf 2007269) (lf 2007269)) (node (lf 3211559) (lf 9002902918560800620594) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1105927) (lf 3309941) (lf 9003074068540780544074) (lf 1105927)) (node (lf 4094009381) (lf 963865983540641808) (lf 4094009381) (lf 4094009381)) (node (lf 62127843385361) (lf 900822184887795764) (lf 62127843385361) (lf 62127843385361)) (node (lf 16040943791) (lf 720904) (lf 16040943791) (lf 16040943791))) (node (node (lf 3422724115) (lf 981891931620196380) (lf 3422724115) (lf 3422724115)) (node (lf 64324987412501) (lf 837755296490553372) (lf 64324987412501) (lf 64324987412501)) (node (lf 9076798001593970114710) (lf 1135017065582231616) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 6789203541226405904404) (lf 2039929) (lf 2039929))) (node (node (lf 85837127537679366701088780) (lf 900827140072210486) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 35738222026805) (lf 1008898681950601256) (lf 35738222026805) (lf 35738222026805)) (node (lf 1135030266232471708) (lf 1135043453861691468) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1126035162746568894) (lf 7453376408669798318116) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 1351717) (lf 1008919579315667022) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 131948912050220) (lf 48933703852041) (lf 48933703852041)) (node (lf 16712081639) (lf 1004411581171810364) (lf 16712081639) (lf 16712081639)) (node (lf 3506487) (lf 115461069619256) (lf 3506487) (lf 3506487)))) (node (node (node (lf 9740205152083120300036) (lf 3359103) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 131403384938639) (lf 102258876825616) (lf 131403384938639) (lf 131403384938639)) (node (lf 102158438002440724053245970) (lf 116553870311476) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 9002749775282748817420) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182981046450943836164) (lf 1080971124227833896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 93696104730989123407855638) (lf 963856087936040988) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 981902372551442496) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8255135803) (lf 115458653700116) (lf 8255135803) (lf 8255135803))) (node (node (lf 103914386137229) (lf 927843788759089210) (lf 103914386137229) (lf 103914386137229)) (node (lf 33538661785629) (lf 9150485872852442087464) (lf 33538661785629) (lf 33538661785629)) (node (lf 123709890896033) (lf 1004400582834143244) (lf 123709890896033) (lf 123709890896033)) (node (lf 3350935) (lf 115459861659686) (lf 3350935) (lf 3350935))) (node (node (lf 127005338443943) (lf 1135024766928781398) (lf 127005338443943) (lf 127005338443943)) (node (lf 59928820162635) (lf 123151745384492) (lf 59928820162635) (lf 59928820162635)) (node (lf 1117024664420122824) (lf 15839518828) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3260743) (lf 9003074058645175894072) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1155085) (lf 109964249595920) (lf 1155085) (lf 1155085)) (node (lf 4362444841) (lf 1080973869248479248) (lf 4362444841) (lf 4362444841)) (node (lf 64327672078421) (lf 963870381587300406) (lf 64327672078421) (lf 64327672078421)) (node (lf 112434528969722038816768052) (lf 7674692288364302270476) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12282159251) (lf 116561319460908) (lf 12282159251) (lf 12282159251)) (node (lf 31339772813353) (lf 1116978477548535836) (lf 31339772813353) (lf 31339772813353)) (node (lf 53332555816989) (lf 8265069196502723313736) (lf 53332555816989) (lf 53332555816989)) (node (lf 114852675792889672658288700) (lf 93469494558756) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1319067) (lf 131952334995520) (lf 1319067) (lf 1319067)) (node (lf 1564855) (lf 927837185984806956) (lf 1564855) (lf 1564855)) (node (lf 1876131) (lf 1062972117538930708) (lf 1876131) (lf 1876131)) (node (lf 3440925) (lf 101167015591986) (lf 3440925) (lf 3440925))) (node (node (lf 3825541157) (lf 1080949679992307728) (lf 3825541157) (lf 3825541157)) (node (lf 100948774286038799349235726) (lf 1080987063388209196) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943787) (lf 738671705165299720) (lf 16040943787) (lf 16040943787)) (node (lf 3277139) (lf 9003002003250161090620) (lf 3277139) (lf 3277139)))))) (node (node (node (node (node (lf 155655) (lf 3490135) (lf 129755660517446) (lf 155655)) (node (lf 12416524455) (lf 92364077334544) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 1135043453861691436) (lf 114912858300559) (lf 114912858300559)) (node (lf 1941613) (lf 801730896981164040) (lf 1941613) (lf 1941613))) (node (node (lf 42334217805837) (lf 116559171977232) (lf 42334217805837) (lf 42334217805837)) (node (lf 7583670289) (lf 131948912148496) (lf 7583670289) (lf 7583670289)) (node (lf 121510330785941) (lf 7822320307239519846454) (lf 121510330785941) (lf 121510330785941)) (node (lf 139104664576213) (lf 111060070252556) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12416376981) (lf 123158389325868) (lf 12416376981) (lf 12416376981)) (node (lf 35737953542185) (lf 8043744272225569259548) (lf 35737953542185) (lf 35737953542185)) (node (lf 51133398229021) (lf 9298113886230101524552) (lf 51133398229021) (lf 51133398229021)) (node (lf 139105067245757) (lf 6936777502612443775012) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269911) (lf 927851487487967304) (lf 1269911) (lf 1269911)) (node (lf 581699) (lf 1116988373152940076) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 1004400584444756004) (lf 1990891) (lf 1990891)) (node (lf 3408159) (lf 103366038880306) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597587) (lf 3195235) (lf 14764703832) (lf 1597587)) (node (lf 8633913991695749628042) (lf 119852807585808) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 62128917192783) (lf 900815588086579246) (lf 62128917192783) (lf 62128917192783)) (node (lf 138554371817700) (lf 846777889042399240) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 13892706439) (lf 878304192388087836) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376418857106) (lf 1117015860944044048) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038939215151126) (lf 9298059835337991585850) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986667575) (lf 8707800028486463782924) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 107214866432052) (lf 14698111123) (lf 14698111123)) (node (lf 138001394393267) (lf 1116985074618040360) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733455517) (lf 1117009263874179148) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 846766895805202468) (lf 1007727) (lf 1007727))) (node (node (lf 1319069) (lf 123156241842252) (lf 1319069) (lf 1319069)) (node (lf 127008023060679) (lf 102258876825644) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892455) (lf 860290894866645042) (lf 1892455) (lf 1892455)) (node (lf 3244331) (lf 1098976173398622258) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13355835527) (lf 3449251) (lf 9003074071839315427408) (lf 13355835527)) (node (lf 7315234829) (lf 1135002771930857488) (lf 7315234829) (lf 7315234829)) (node (lf 132506252353743) (lf 116553870213172) (lf 132506252353743) (lf 132506252353743)) (node (lf 1974385) (lf 990907372917112840) (lf 1974385) (lf 1974385))) (node (node (lf 12013707411) (lf 107213658357800) (lf 12013707411) (lf 12013707411)) (node (lf 64325255864357) (lf 954848888547016732) (lf 64325255864357) (lf 64325255864357)) (node (lf 66526963769431) (lf 131948912148544) (lf 66526963769431) (lf 66526963769431)) (node (lf 13872496543863466033208) (lf 7748434233061047418900) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 86322065875085) (lf 954870335600754742) (lf 86322065875085) (lf 86322065875085)) (node (lf 33539064504349) (lf 954855485616947240) (lf 33539064504349) (lf 33539064504349)) (node (lf 778319) (lf 8265123246295321624660) (lf 778319) (lf 778319)) (node (lf 8658034801) (lf 8707800041680603316260) (lf 8658034801) (lf 8658034801))) (node (node (lf 88255274414891845003001860) (lf 963886881576763476) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 50033081294923) (lf 954873077803057196) (lf 50033081294923) (lf 50033081294923)) (node (lf 15503794345) (lf 1099000917242314812) (lf 15503794345) (lf 15503794345)) (node (lf 3506491) (lf 7674737348549831868472) (lf 3506491) (lf 3506491)))) (node (node (node (lf 5033517067) (lf 3506559) (lf 5033517067) (lf 5033517067)) (node (lf 8781505959233624260750) (lf 117653516058640) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8929206034056162730178) (lf 981901273039798324) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16577880275) (lf 7674611223571009454092) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537312389) (lf 10939170860) (lf 10537312389) (lf 10537312389)) (node (lf 101717107859607) (lf 85767007764508) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003542139083) (lf 1080987063388209216) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846315739) (lf 7453376399873705295892) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117288054694580748428) (lf 1080966176089964602) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12685099164) (lf 8265096200508301541416) (lf 12685099164) (lf 12685099164)) (node (lf 876645) (lf 909804095509356556) (lf 876645) (lf 876645)) (node (lf 3326217) (lf 97867943788586) (lf 3326217) (lf 3326217))) (node (node (lf 6715398561535624495238) (lf 1135026965952036954) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 59929625501773) (lf 1080977167783411756) (lf 59929625501773) (lf 59929625501773)) (node (lf 1117024664285675688) (lf 1099000918181838922) (lf 1117024664285675688) (lf 1117024664285675688)) (node (lf 3375437) (lf 12617187388) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 1138821) (lf 3473755) (lf 13556711498) (lf 1138821)) (node (lf 32438747504683) (lf 1080956277062172688) (lf 32438747504683) (lf 32438747504683)) (node (lf 8191291231262545068174) (lf 819750793988456494) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129722466349) (lf 90165859352584) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 85771370446980) (lf 123156241842192) (lf 85771370446980) (lf 85771370446980)) (node (lf 7583834129) (lf 1117005965339246608) (lf 7583834129) (lf 7583834129)) (node (lf 120960574963860) (lf 1008906378532192310) (lf 120960574963860) (lf 120960574963860)) (node (lf 139104664461525) (lf 120955675049996) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101165808402580) (lf 136352529055788) (lf 101165808402580) (lf 101165808402580)) (node (lf 12416639145) (lf 92362466754600) (lf 12416639145) (lf 12416639145)) (node (lf 53332555767837) (lf 9150548940839411433544) (lf 53332555767837) (lf 53332555767837)) (node (lf 139104664527069) (lf 7748434241857140441124) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1237135) (lf 1008916280780783688) (lf 1237135) (lf 1237135)) (node (lf 1663171) (lf 4295393324) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 14966620196) (lf 1990819) (lf 1990819)) (node (lf 3178789) (lf 108863597101106) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1409392645) (lf 3285391) (lf 134155183489116) (lf 1409392645)) (node (lf 7315234859) (lf 138546786959376) (lf 7315234859) (lf 7315234859)) (node (lf 62127843418185) (lf 8855446057362144362542) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584210991) (lf 12616957960) (lf 7584210991) (lf 7584210991))) (node (node (lf 1140957193) (lf 107212853313564) (lf 1140957193) (lf 1140957193)) (node (lf 31339638579221) (lf 756690502258327580) (lf 31339638579221) (lf 31339638579221)) (node (lf 118211661586583) (lf 927851479636181056) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712130743) (lf 6789140490831622602772) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618171440365453450) (lf 116561319460916) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 138001260109979) (lf 7822203205952626606120) (lf 138001260109979) (lf 138001260109979)) (node (lf 139103322218653) (lf 1008926169741606988) (lf 139103322218653) (lf 139103322218653)) (node (lf 2056415) (lf 108862657576996) (lf 2056415) (lf 2056415))) (node (node (lf 319523) (lf 138551552344140) (lf 319523) (lf 319523)) (node (lf 8486430125394151096454) (lf 109955995140140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892551) (lf 1004413779524010034) (lf 1892551) (lf 1892551)) (node (lf 3211569) (lf 7674692312553558081592) (lf 3211569) (lf 3211569)))) (node (node (node (lf 891803995751956615) (lf 3219847) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 59927477723149) (lf 116553870114832) (lf 59927477723149) (lf 59927477723149)) (node (lf 131955422773448) (lf 136347495432244) (lf 131955422773448) (lf 131955422773448)) (node (lf 132507192107217) (lf 6272631652368769122316) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12013756563) (lf 107213658521640) (lf 12013756563) (lf 12013756563)) (node (lf 64325524299797) (lf 1080949679992438812) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426865737) (lf 1008919572671742016) (lf 66526426865737) (lf 66526426865737)) (node (lf 136905775554745) (lf 7674674278363839266836) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 121506572230797) (lf 1080963977066709046) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723570860061) (lf 1116985074618204200) (lf 68723570860061) (lf 68723570860061)) (node (lf 1827023) (lf 105015708942344) (lf 1827023) (lf 1827023)) (node (lf 8657838145) (lf 1062939679261392932) (lf 8657838145) (lf 8657838145))) (node (node (lf 125355399856260) (lf 1117009268907638868) (lf 125355399856260) (lf 125355399856260)) (node (lf 129206509461643) (lf 1080973869248479276) (lf 129206509461643) (lf 129206509461643)) (node (lf 16711983305) (lf 14966980688) (lf 16711983305) (lf 16711983305)) (node (lf 3408193) (lf 9002920936257845018680) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13624254603) (lf 13086588944) (lf 13624254603) (lf 13624254603)) (node (lf 7583686701) (lf 136347495432208) (lf 7583686701) (lf 7583686701)) (node (lf 8929206034056095482002) (lf 981902372551442484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16309182643) (lf 101164465455116) (lf 16309182643) (lf 16309182643))) (node (node (lf 954848892909928580) (lf 10939269164) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 7010591510958326464662) (lf 7896107269240841109532) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956933029675162) (lf 954873077803089992) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846119099) (lf 1098959680724205588) (lf 16846119099) (lf 16846119099))) (node (node (lf 8117414157133615890572) (lf 13086851136) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 138551150198940) (lf 9150593959243499175976) (lf 138551150198940) (lf 138551150198940)) (node (lf 942187) (lf 1004392886789505044) (lf 942187) (lf 942187)) (node (lf 3457297) (lf 114360618450986) (lf 3457297) (lf 3457297))) (node (node (lf 8486322024707295297670) (lf 1135030264486920288) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12249124504285802504266) (lf 1117009263874179116) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 8255266891) (lf 738667307118723080) (lf 8255266891) (lf 8255266891)) (node (lf 3408207) (lf 7453376421863937851452) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1138823) (lf 3375457) (lf 13959364688) (lf 1138823)) (node (lf 102816082649227) (lf 100059182366736) (lf 102816082649227) (lf 102816082649227)) (node (lf 1712209) (lf 927837185984954414) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630434348) (lf 828753594659684360) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 10470137988) (lf 136352529055760) (lf 10470137988) (lf 10470137988)) (node (lf 1466419) (lf 1080980466318344208) (lf 1466419) (lf 1466419)) (node (lf 134155184283796) (lf 900822184887844922) (lf 134155184283796) (lf 134155184283796)) (node (lf 1117027414004498644) (lf 7674737324360576057356) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 1269787) (lf 95668450885678) (lf 1269787) (lf 1269787)) (node (lf 136351858475176) (lf 900812289283031080) (lf 136351858475176) (lf 136351858475176)) (node (lf 68725718556749) (lf 9150593976835685220424) (lf 68725718556749) (lf 68725718556749)) (node (lf 1139548161054703836) (lf 101166076067876) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 8191210140627507527822) (lf 113260637044812) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687948871) (lf 131948911951916) (lf 56630687948871) (lf 56630687948871)) (node (lf 7315693605) (lf 1062972118612672548) (lf 7315693605) (lf 7315693605)) (node (lf 3309861) (lf 11946098738) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074117765) (lf 3482023) (lf 9002947965552190685254) (lf 11074117765)) (node (lf 33538124898317) (lf 900815587817930768) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418129) (lf 900819985864507444) (lf 62127843418129) (lf 62127843418129)) (node (lf 16175194319) (lf 13556596744) (lf 16175194319) (lf 16175194319))) (node (node (lf 5435957257) (lf 954870333855924252) (lf 5435957257) (lf 5435957257)) (node (lf 64325524299827) (lf 783712100156801052) (lf 64325524299827) (lf 64325524299827)) (node (lf 999917328870719638) (lf 1008916274136809536) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16577781943) (lf 7674584206371291693076) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 131954482479156) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 92363272126504) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9298167940976811344028) (lf 1080987063388209228) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2023615) (lf 11006574628) (lf 2023615) (lf 2023615))) (node (node (lf 1368227) (lf 963883583041880142) (lf 1368227) (lf 1368227)) (node (lf 48933703852103) (lf 117653516058668) (lf 48933703852103) (lf 48933703852103)) (node (lf 16577781959) (lf 12819300408) (lf 16577781959) (lf 16577781959)) (node (lf 3424565) (lf 108863999754296) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760605864921497911300) (lf 3441021) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218744414351) (lf 900819985864507408) (lf 96218744414351) (lf 96218744414351)) (node (lf 1728595) (lf 963880277192015924) (lf 1728595) (lf 1728595)) (node (lf 1990771) (lf 7674584201973245181964) (lf 1990771) (lf 1990771))) (node (node (lf 1220629) (lf 963877533915988008) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593222676) (lf 85766202359836) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 67626206978123) (lf 1080980466318344256) (lf 67626206978123) (lf 67626206978123)) (node (lf 2056315) (lf 846758099712180244) (lf 2056315) (lf 2056315))) (node (node (lf 103914654638221) (lf 900827140340645946) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738221912093) (lf 7896107275837910876200) (lf 35738221912093) (lf 35738221912093)) (node (lf 106390194929471084095537184) (lf 1004392886252634124) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3285391) (lf 7305757421183091310630) (lf 3285391) (lf 3285391))) (node (node (lf 88859811120682653817520134) (lf 1080981569252753494) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1053962173196812426) (lf 116553870311468) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712081577) (lf 1826904) (lf 16712081577) (lf 16712081577)) (node (lf 3547567) (lf 8117513249515194957880) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624369291) (lf 107214597963792) (lf 13624369291) (lf 13624369291)) (node (lf 4362461201) (lf 954873077803057168) (lf 4362461201) (lf 4362461201)) (node (lf 48933972369429) (lf 900819985864589366) (lf 48933972369429) (lf 48933972369429)) (node (lf 68727597867061) (lf 103363488743436) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1237127) (lf 109964249595948) (lf 1237127) (lf 1237127)) (node (lf 9076653868811560468630) (lf 981870486714155036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555817045) (lf 1080973869248512072) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732019261) (lf 747687704002871332) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 221207) (lf 119859854393408) (lf 221207) (lf 221207)) (node (lf 516151) (lf 95661806960684) (lf 516151) (lf 516151)) (node (lf 1925349) (lf 14966489108) (lf 1925349) (lf 1925349)) (node (lf 3326229) (lf 936842186887659562) (lf 3326229) (lf 3326229))) (node (node (lf 3825541159) (lf 756690501989793808) (lf 3825541159) (lf 3825541159)) (node (lf 61028197556295) (lf 1117010363385823276) (lf 61028197556295) (lf 61028197556295)) (node (lf 15906726091) (lf 9395339272) (lf 15906726091) (lf 15906726091)) (node (lf 3539279) (lf 9002947960054632546364) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 1204363) (lf 3490145) (lf 14093582418) (lf 1204363)) (node (lf 837765199679471754) (lf 5100634128) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 44535523155985) (lf 1008901980485582894) (lf 44535523155985) (lf 44535523155985)) (node (lf 1135039063399416036) (lf 93464394285064) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301985295) (lf 107212853051420) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 1008926169741606928) (lf 133603213631667) (lf 133603213631667)) (node (lf 48934106587159) (lf 1080966172667019322) (lf 48934106587159) (lf 48934106587159)) (node (lf 8121147507) (lf 8117477196528920117260) (lf 8121147507) (lf 8121147507))) (node (node (lf 10537361555) (lf 963877534318641198) (lf 10537361555) (lf 10537361555)) (node (lf 94905178124558541550665754) (lf 963862685005742120) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 123709890978005) (lf 1080977167783411788) (lf 123709890978005) (lf 123709890978005)) (node (lf 1139544861982818492) (lf 9002839860469435924516) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 6509830173) (lf 117658683621452) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821732469624815622) (lf 900819985864507436) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876133) (lf 14966636582) (lf 1876133) (lf 1876133)) (node (lf 3309863) (lf 936846584934170674) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2617319431) (lf 3342709) (lf 945870276863344720) (lf 2617319431)) (node (lf 3020201997) (lf 981880382318559248) (lf 3020201997) (lf 3020201997)) (node (lf 62128917192721) (lf 102259682132020) (lf 62128917192721) (lf 62128917192721)) (node (lf 16040911055) (lf 15838576648) (lf 16040911055) (lf 16040911055))) (node (node (lf 5570207763) (lf 1008913529384468508) (lf 5570207763) (lf 5570207763)) (node (lf 33538930286629) (lf 85766202294300) (lf 33538930286629) (lf 33538930286629)) (node (lf 53332287348821) (lf 116553870311488) (lf 53332287348821) (lf 53332287348821)) (node (lf 70926621122649) (lf 6936777493816350752788) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 85837127663781805736280084) (lf 100066497495094) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 819747495453573160) (lf 35738222026797) (lf 35738222026797)) (node (lf 1826911) (lf 8855446074954330406990) (lf 1826911) (lf 1826911)) (node (lf 8658067577) (lf 7674737337554715590692) (lf 8658067577) (lf 8658067577))) (node (node (lf 29140078370853) (lf 1080977171206242382) (lf 29140078370853) (lf 29140078370853)) (node (lf 12101460473106039095304) (lf 136347495432236) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 16175128777) (lf 1004413780195098684) (lf 16175128777) (lf 16175128777)) (node (lf 3522871) (lf 12348751928) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 855780147877691534) (lf 109955995140112) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953392339) (lf 119852807847988) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577896691) (lf 747674509863337996) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182981059645083369476) (lf 1116999921246863400) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730989123407757334) (lf 1134992876326256668) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 1080981565829988416) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599027) (lf 9932832788) (lf 16980599027) (lf 16980599027))) (node (node (lf 121506572181645) (lf 954870335869190202) (lf 121506572181645) (lf 121506572181645)) (node (lf 68723570810925) (lf 954855485617045544) (lf 68723570810925) (lf 68723570810925)) (node (lf 123709958095056) (lf 1004406080392364044) (lf 123709958095056) (lf 123709958095056)) (node (lf 3178761) (lf 11140792358) (lf 3178761) (lf 3178761))) (node (node (lf 100616656707719) (lf 1008926176385433690) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535388921869) (lf 131948912148524) (lf 44535388921869) (lf 44535388921869)) (node (lf 1117024664420122792) (lf 16376127604) (lf 1117024664420122792) (lf 1117024664420122792)) (node (lf 3293511) (lf 108864268189756) (lf 3293511) (lf 3293511)))) (node (node (node (lf 15944059559947) (lf 10939367440) (lf 15944059559947) (lf 15944059559947)) (node (lf 3020234769) (lf 1117002666804314128) (lf 3020234769) (lf 3020234769)) (node (lf 51133264076821) (lf 1080963973643763766) (lf 51133264076821) (lf 51133264076821)) (node (lf 112434676543674628493180980) (lf 7748479264659274694668) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14429642899) (lf 117660831105068) (lf 14429642899) (lf 14429642899)) (node (lf 66524279136309) (lf 1134992876326453276) (lf 66524279136309) (lf 66524279136309)) (node (lf 51133398294605) (lf 7896161336625625464904) (lf 51133398294605) (lf 51133398294605)) (node (lf 114852675792889672121417788) (lf 7674611236765148987428) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319063) (lf 131954482479168) (lf 1319063) (lf 1319063)) (node (lf 1564847) (lf 954858784151683116) (lf 1564847) (lf 1564847)) (node (lf 1925351) (lf 1099000914557960212) (lf 1925351) (lf 1925351)) (node (lf 3473693) (lf 7305739413381651562546) (lf 3473693) (lf 3473693))) (node (node (lf 2751766537) (lf 92361929850896) (lf 2751766537) (lf 2751766537)) (node (lf 100949364644900102929465358) (lf 1117015860944044076) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846250187) (lf 801722100888010760) (lf 16846250187) (lf 16846250187)) (node (lf 3342675) (lf 111063962566726) (lf 3342675) (lf 3342675)))))) (node (node (node (node (node (lf 548875) (lf 3539287) (lf 134153707094086) (lf 548875)) (node (lf 12416524453) (lf 954855485616750608) (lf 12416524453) (lf 12416524453)) (node (lf 131405666967751) (lf 95661807009838) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129722712141) (lf 828752495148040200) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 80999653353768227677749252) (lf 116561319460880) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362412049) (lf 136347495530512) (lf 4362412049) (lf 4362412049)) (node (lf 134704470319253) (lf 7896107283534492270646) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104933028069) (lf 114358605185036) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12416458901) (lf 131952334995500) (lf 12416458901) (lf 12416458901)) (node (lf 66524816023605) (lf 8265105201110486532124) (lf 66524816023605) (lf 66524816023605)) (node (lf 68725718605853) (lf 8043744296414825070664) (lf 68725718605853) (lf 68725718605853)) (node (lf 139105067180253) (lf 97867541135396) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1269903) (lf 954873085252239432) (lf 1269903) (lf 1269903)) (node (lf 614467) (lf 1135002771930857516) (lf 614467) (lf 614467)) (node (lf 1925315) (lf 1004403882979688484) (lf 1925315) (lf 1925315)) (node (lf 3440927) (lf 7674692309255023198258) (lf 3440927) (lf 3440927)))) (node (node (node (lf 7158066364012550996100) (lf 3342691) (lf 15838576728) (lf 7158066364012550996100)) (node (lf 3020251173) (lf 123151745122320) (lf 3020251173) (lf 3020251173)) (node (lf 53331750412305) (lf 7896107279136445759534) (lf 53331750412305) (lf 53331750412305)) (node (lf 138554573168868) (lf 12348489736) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 13892968591) (lf 107212853215260) (lf 13892968591) (lf 13892968591)) (node (lf 8929061901273685835922) (lf 1135030259721961488) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 103367511432038939215052822) (lf 1008908577555447866) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130803) (lf 1062926485121859596) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550627467) (lf 109964249595956) (lf 12550627467) (lf 12550627467)) (node (lf 103916399583387) (lf 1134999473395957800) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 1135023662652096588) (lf 139103053766813) (lf 139103053766813)) (node (lf 115457138689183988937637950) (lf 8117414159328276348964) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 15100813469) (lf 123158389325900) (lf 15100813469) (lf 15100813469)) (node (lf 118210990497927) (lf 102259682132012) (lf 118210990497927) (lf 118210990497927)) (node (lf 6912794663) (lf 1004406082942500914) (lf 6912794663) (lf 6912794663)) (node (lf 3309867) (lf 103366441533496) (lf 3309867) (lf 3309867)))) (node (node (node (lf 11208417415) (lf 3506553) (lf 1062964968028831826) (lf 11208417415)) (node (lf 33538124849165) (lf 100059182432272) (lf 33538124849165) (lf 33538124849165)) (node (lf 132506252353737) (lf 117653516058676) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584194641) (lf 129749620555784) (lf 7584194641) (lf 7584194641))) (node (node (lf 14161191059) (lf 878297596123529256) (lf 14161191059) (lf 14161191059)) (node (lf 64325255864341) (lf 963856087935975452) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526426882121) (lf 136347495530560) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872528070710259286072) (lf 801722103438393364) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 103914386186389) (lf 963877534855512118) (lf 103914386186389) (lf 103914386186389)) (node (lf 68723570860085) (lf 963862685005905960) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 9150593983432754987092) (lf 1843423) (lf 1843423)) (node (lf 8658034785) (lf 9002947946860493013028) (lf 8658034785) (lf 8658034785))) (node (node (lf 88255274414894044026257412) (lf 981901280086278228) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 99740291233317385788735498) (lf 963880277192015916) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712081637) (lf 14966898758) (lf 16712081637) (lf 16712081637)) (node (lf 3522875) (lf 891813887195267128) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9597722763) (lf 107212852920336) (lf 9597722763) (lf 9597722763)) (node (lf 3154485289) (lf 119852807749648) (lf 3154485289) (lf 3154485289)) (node (lf 8043744303020015894674) (lf 1008922871206674484) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16577880243) (lf 765688908372852748) (lf 16577880243) (lf 16577880243))) (node (node (lf 14295474325) (lf 13086654508) (lf 14295474325) (lf 14295474325)) (node (lf 135802102669479) (lf 1080949679992602652) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733373595) (lf 1117024657037197376) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846315707) (lf 9002902902068126203924) (lf 16846315707) (lf 16846315707))) (node (node (lf 8117414157133615939732) (lf 1116999922454822970) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16912982202) (lf 9150539916047970631720) (lf 16912982202) (lf 16912982202)) (node (lf 942181) (lf 1004413776973873164) (lf 942181) (lf 942181)) (node (lf 3195149) (lf 103365502009386) (lf 3195149) (lf 3195149))) (node (node (lf 8486322024707362447522) (lf 1080987066810892384) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 51132727140365) (lf 963886874261880876) (lf 51132727140365) (lf 51132727140365)) (node (lf 1925227) (lf 1098992666073096272) (lf 1925227) (lf 1925227)) (node (lf 3391821) (lf 120958896275516) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1204357) (lf 3490139) (lf 120959835799626) (lf 1204357)) (node (lf 90068884532267570048622626) (lf 1116985074618007568) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8781650092566125297806) (lf 8855256906177794457646) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68726792233005) (lf 1062939679260966920) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 9463480452) (lf 123158389325840) (lf 9463480452) (lf 9463480452)) (node (lf 11216124835161132335144) (lf 963886874261880848) (lf 11216124835161132335144) (lf 11216124835161132335144)) (node (lf 1098999269653364884) (lf 8265069186607118663734) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9298276040563618513108) (lf 129751768203276) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12349259924) (lf 138549404860460) (lf 12349259924) (lf 12349259924)) (node (lf 136901614297257) (lf 819747494782402600) (lf 136901614297257) (lf 136901614297257)) (node (lf 68725987057741) (lf 9298122893429356281928) (lf 68725987057741) (lf 68725987057741)) (node (lf 139104664527037) (lf 801730899531415588) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564823) (lf 1080973874818842696) (lf 1564823) (lf 1564823)) (node (lf 1728707) (lf 109955995041836) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1004411579561197604) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3195173) (lf 111062620389426) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2483134469) (lf 3375473) (lf 134156257230956) (lf 2483134469)) (node (lf 33538124898341) (lf 95661001654288) (lf 33538124898341) (lf 33538124898341)) (node (lf 44535388905489) (lf 9150666020136072118318) (lf 44535388905489) (lf 44535388905489)) (node (lf 7449731119) (lf 936852081955274760) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 927831143905607708) (lf 44531361882121) (lf 44531361882121)) (node (lf 64325255864371) (lf 756690502795198492) (lf 64325255864371) (lf 64325255864371)) (node (lf 135804116164759) (lf 954873077803057216) (lf 135804116164759) (lf 135804116164759)) (node (lf 16577880279) (lf 6936714443421567451156) (lf 16577880279) (lf 16577880279))) (node (node (lf 1286173) (lf 117660831105076) (lf 1286173) (lf 1286173)) (node (lf 7010609527555859234970) (lf 8855220874082240544808) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053717661) (lf 1080983764853276748) (lf 139103053717661) (lf 139103053717661)) (node (lf 2056383) (lf 111061680865316) (lf 2056383) (lf 2056383))) (node (node (lf 352291) (lf 954876381639639118) (lf 352291) (lf 352291)) (node (lf 8486466154191170060422) (lf 5100797996) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892519) (lf 1004418177570586674) (lf 1892519) (lf 1892519)) (node (lf 3244337) (lf 846777890921480248) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926016521) (lf 3375485) (lf 40134926016521) (lf 40134926016521)) (node (lf 1433647) (lf 131948911951888) (lf 1433647) (lf 1433647)) (node (lf 131956429430990) (lf 138546787123252) (lf 131956429430990) (lf 131956429430990)) (node (lf 16175194321) (lf 6789140486433576091660) (lf 16175194321) (lf 16175194321))) (node (node (lf 14161240211) (lf 900827139132686376) (lf 14161240211) (lf 14161240211)) (node (lf 64324987297813) (lf 1116978477548273692) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526963769417) (lf 1080977167783411776) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130745) (lf 9002839851673342902292) (lf 16712130745) (lf 16712130745))) (node (node (lf 88521223348365) (lf 1116999922186387510) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738221977645) (lf 900812289551695912) (lf 35738221977645) (lf 35738221977645)) (node (lf 1843297) (lf 122608163454984) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 1098968476817227812) (lf 3162371) (lf 3162371))) (node (node (lf 1368103) (lf 1135023667417153620) (lf 1368103) (lf 1368103)) (node (lf 1053962173398212802) (lf 1117002666804314156) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16711983273) (lf 14093533247) (lf 16711983273) (lf 16711983273)) (node (lf 3440961) (lf 7748569360841078079544) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11476787339) (lf 95668450738192) (lf 11476787339) (lf 11476787339)) (node (lf 4362461225) (lf 138546787123216) (lf 4362461225) (lf 4362461225)) (node (lf 1744981) (lf 1008923970718318644) (lf 1744981) (lf 1744981)) (node (lf 9224480056519836713138) (lf 7674674273965792755724) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1237015) (lf 4496818220) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 927827290380402716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9224371956933029609626) (lf 963880277192048712) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9298289549712696230074) (lf 9003074038853966594068) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270363) (lf 113262784528448) (lf 270363) (lf 270363)) (node (lf 16912982172) (lf 95661001654316) (lf 16912982172) (lf 16912982172)) (node (lf 942115) (lf 1004400583371014164) (lf 942115) (lf 942115)) (node (lf 3522833) (lf 11409227818) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 1117024662070427760) (lf 1384489) (lf 1384489)) (node (lf 12249052440094493458444) (lf 1135023662652096556) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 7181262891) (lf 765688905285599240) (lf 7181262891) (lf 7181262891)) (node (lf 3440975) (lf 7748524327043827548220) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1204359) (lf 3408225) (lf 120960238452816) (lf 1204359)) (node (lf 129205167055019) (lf 102258474057744) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535523156041) (lf 954858784151830574) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016824881924623227781164) (lf 936839987327189000) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 1171471) (lf 138551552344080) (lf 1171471) (lf 1171471)) (node (lf 32439284441139) (lf 1117009263874179088) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 102259682181178) (lf 1761367) (lf 1761367)) (node (lf 1135041812513980628) (lf 7748524300655548481548) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 3959660571) (lf 107214061174830) (lf 3959660571) (lf 3959660571)) (node (lf 1531963) (lf 92364077367336) (lf 1531963) (lf 1531963)) (node (lf 51132995575837) (lf 9298276015816687157320) (lf 51132995575837) (lf 51132995575837)) (node (lf 1139548161054703804) (lf 7674674287159932289060) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 1318945) (lf 113262784528460) (lf 1318945) (lf 1318945)) (node (lf 47834057990151) (lf 136347495333932) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 1099000915631702052) (lf 7852564517) (lf 7852564517)) (node (lf 3326245) (lf 120958225186866) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074183301) (lf 3178869) (lf 936859779073704010) (lf 11074183301)) (node (lf 59927477723179) (lf 927837185984806928) (lf 59927477723179) (lf 59927477723179)) (node (lf 62128917192777) (lf 954863182198259764) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 13959299080) (lf 16175194287) (lf 16175194287))) (node (node (lf 82209907356971112272592904) (lf 963859940924637212) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 29140480991253) (lf 85765396987932) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553951382) (lf 1080973869248479296) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 738671708655091732) (lf 16577650871) (lf 16577650871))) (node (node (lf 51131384569877) (lf 138551552344116) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227823600260169882) (lf 900812289283096616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1135030266232520860) (lf 1117015860944044108) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1958111) (lf 129753378816036) (lf 1958111) (lf 1958111))) (node (node (lf 1400995) (lf 981897981551394894) (lf 1400995) (lf 1400995)) (node (lf 44535120453641) (lf 119852807749676) (lf 44535120453641) (lf 44535120453641)) (node (lf 16577781927) (lf 12819333180) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 111063023042616) (lf 3359031) (lf 3359031)))) (node (node (node (lf 9740205152082650513412) (lf 3506557) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403384971431) (lf 1080963973643681808) (lf 131403384971431) (lf 131403384971431)) (node (lf 50033618231379) (lf 1008916274136809524) (lf 50033618231379) (lf 50033618231379)) (node (lf 7852679251) (lf 738667310608580620) (lf 7852679251) (lf 7852679251))) (node (node (lf 46732801187861) (lf 1008913530189774888) (lf 46732801187861) (lf 46732801187861)) (node (lf 1499191) (lf 900805692213329948) (lf 1499191) (lf 1499191)) (node (lf 51133398212635) (lf 1117009263874179136) (lf 51133398212635) (lf 51133398212635)) (node (lf 8389615707) (lf 9002857866071852417044) (lf 8389615707) (lf 8389615707))) (node (node (lf 121506840682637) (lf 102265520750650) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723839311917) (lf 8043681228427855724584) (lf 68723839311917) (lf 68723839311917)) (node (lf 106390194929471084095471648) (lf 860280996711710732) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3293443) (lf 7748479278952925855782) (lf 3293443) (lf 3293443))) (node (node (lf 100617059377319) (lf 1080981571400237142) (lf 100617059377319) (lf 100617059377319)) (node (lf 8634058124478159274122) (lf 117653516156972) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16174882985) (lf 14967079004) (lf 16174882985) (lf 16174882985)) (node (lf 3162439) (lf 1062950674377670712) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13624500363) (lf 10939269136) (lf 13624500363) (lf 13624500363)) (node (lf 7583834159) (lf 963880277192015888) (lf 7583834159) (lf 7583834159)) (node (lf 64327672045651) (lf 100060658925622) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528305913909) (lf 7305757406889440149516) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1499287) (lf 10939367468) (lf 1499287) (lf 1499287)) (node (lf 1515577) (lf 1008892084881031196) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 1117002666804346952) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 6789167521225479897124) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 123156241842240) (lf 221199) (lf 221199)) (node (lf 516143) (lf 900815587817930796) (lf 516143) (lf 516143)) (node (lf 1990885) (lf 1004413777510744084) (lf 1990885) (lf 1990885)) (node (lf 3375389) (lf 1062942977796276266) (lf 3375389) (lf 3375389))) (node (node (lf 2751782921) (lf 85764859985936) (lf 2751782921) (lf 2751782921)) (node (lf 43435743043599) (lf 1008926169741606956) (lf 43435743043599) (lf 43435743043599)) (node (lf 15906726059) (lf 76971719622664) (lf 15906726059) (lf 15906726059)) (node (lf 3211601) (lf 1098981670956761148) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1335435) (lf 3514795) (lf 120960372670546) (lf 1335435)) (node (lf 1053944579064422562) (lf 113254932512784) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750412361) (lf 1080959575597252654) (lf 53331750412361) (lf 53331750412361)) (node (lf 1135039063399416036) (lf 11945787400) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 11745222795) (lf 878297595318222876) (lf 11745222795) (lf 11745222795)) (node (lf 837769598262853778) (lf 1080983764853276688) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 65426915254343) (lf 1135009369000771642) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121147495) (lf 8707773006888699510796) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537361547) (lf 1008913530592428078) (lf 10537361547) (lf 10537361547)) (node (lf 94905178124558541550600218) (lf 981877083783659560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103322218715) (lf 981901273039798348) (lf 139103322218715) (lf 139103322218715)) (node (lf 1056887) (lf 103365099356196) (lf 1056887) (lf 1056887))) (node (node (lf 4362346513) (lf 117660831105100) (lf 4362346513) (lf 4362346513)) (node (lf 98531217821735768159698950) (lf 100060658843692) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443613413) (lf 12819185706) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 9002947954557074407474) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4764803079) (lf 3252619) (lf 990906273405534288) (lf 4764803079)) (node (lf 7315234853) (lf 1008901980485435408) (lf 7315234853) (lf 7315234853)) (node (lf 101553901283135817486237712) (lf 1135009369000722484) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 936857579513495560) (lf 16040911023) (lf 16040911023))) (node (node (lf 5570453523) (lf 1080971123422527516) (lf 5570453523) (lf 5570453523)) (node (lf 33538930286613) (lf 900805692213264412) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106603593) (lf 117653516156992) (lf 48934106603593) (lf 48934106603593)) (node (lf 66528305946681) (lf 97866467393556) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 85837127663781805736280076) (lf 107214598144054) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 9150404808059149271080) (lf 35738222026781) (lf 35738222026781)) (node (lf 794719) (lf 9150593980134220103758) (lf 794719) (lf 794719)) (node (lf 8658067569) (lf 9002902910864219226148) (lf 8658067569) (lf 8658067569))) (node (node (lf 88253503491431971867082756) (lf 1080977173353726030) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14027399367) (lf 138546787123244) (lf 14027399367) (lf 14027399367)) (node (lf 16175128745) (lf 1004418178241675324) (lf 16175128745) (lf 16175128745)) (node (lf 3359035) (lf 120958627840056) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2885787659) (lf 3408255) (lf 2885787659) (lf 2885787659)) (node (lf 1071961176664260774) (lf 5100797968) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092925651) (lf 123151745384500) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846332147) (lf 6789167508031340363788) (lf 16846332147) (lf 16846332147))) (node (node (lf 10537312403) (lf 1135014319756378152) (lf 10537312403) (lf 10537312403)) (node (lf 101717107957927) (lf 837755296893321244) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 1117010363385823296) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599019) (lf 120956211920916) (lf 16980599019) (lf 16980599019))) (node (node (lf 121508719730837) (lf 963872585778118714) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570810909) (lf 981877083783921704) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709958095008) (lf 12818939916) (lf 123709958095008) (lf 123709958095008)) (node (lf 3211529) (lf 7748542329347709157414) (lf 3211529) (lf 3211529))) (node (node (lf 127005875314855) (lf 1080983768276009050) (lf 127005875314855) (lf 127005875314855)) (node (lf 59929625469003) (lf 136347495530540) (lf 59929625469003) (lf 59929625469003)) (node (lf 1080990369708572840) (lf 16376389748) (lf 1080990369708572840) (lf 1080990369708572840)) (node (lf 3342663) (lf 111063291478076) (lf 3342663) (lf 3342663)))) (node (node (node (lf 24740957921293) (lf 13086851088) (lf 24740957921293) (lf 24740957921293)) (node (lf 7583670313) (lf 113254932774928) (lf 7583670313) (lf 7583670313)) (node (lf 64327403610133) (lf 1116992771199598646) (lf 64327403610133) (lf 64327403610133)) (node (lf 112434676557187076642734132) (lf 8707709956493916209164) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12282159239) (lf 119857706909740) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 7896161312436369653788) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718605909) (lf 8043735289215570313288) (lf 68725718605909) (lf 68725718605909)) (node (lf 114852675792886373586534460) (lf 765702102512386084) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319055) (lf 136352529055808) (lf 1319055) (lf 1319055)) (node (lf 4362575929) (lf 963865983540641836) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 1004393987374891044) (lf 1990887) (lf 1990887)) (node (lf 3490077) (lf 7748461271151486107698) (lf 3490077) (lf 3490077))) (node (node (lf 3825541129) (lf 783718697226534928) (lf 3825541129) (lf 3825541129)) (node (lf 100949364644900102929432590) (lf 1135030259721961516) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 9932275720) (lf 16846250155) (lf 16846250155)) (node (lf 3359063) (lf 114362497499206) (lf 3359063) (lf 3359063)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3359067) (lf 114362765934666) (lf 77978150488493595035746308)) (node (lf 101166412513444) (lf 963862685005709328) (lf 101166412513444) (lf 101166412513444)) (node (lf 113813078204559) (lf 1080959575597154350) (lf 113813078204559) (lf 113813078204559)) (node (lf 62129722662989) (lf 11006148616) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 81000834017446539126980612) (lf 117660831105040) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7583834153) (lf 1008919572671741968) (lf 7583834153) (lf 7583834153)) (node (lf 134705007206549) (lf 8265042165009354391606) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104933028053) (lf 115458116829196) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 101165808402580) (lf 131954482479148) (lf 101165808402580) (lf 101165808402580)) (node (lf 66524279119913) (lf 8265123215508996046876) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332555767885) (lf 8265105225299742343240) (lf 53332555767885) (lf 53332555767885)) (node (lf 139105067180221) (lf 7305712384087305895972) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1564827) (lf 963880284506996808) (lf 1564827) (lf 1564827)) (node (lf 680003) (lf 100059182432300) (lf 680003) (lf 680003)) (node (lf 1925283) (lf 1004406082002976804) (lf 1925283) (lf 1925283)) (node (lf 3490079) (lf 846774592386596914) (lf 3490079) (lf 3490079)))) (node (node (node (lf 872488965) (lf 3178861) (lf 16375513176) (lf 872488965)) (node (lf 4094009387) (lf 131948911886352) (lf 4094009387) (lf 4094009387)) (node (lf 62127843434513) (lf 1008901980485681198) (lf 62127843434513) (lf 62127843434513)) (node (lf 1957999) (lf 936849882931986440) (lf 1957999) (lf 1957999))) (node (node (lf 927837190347636870) (lf 900827138327379996) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286643) (lf 1117024657037197328) (lf 33538930286643) (lf 33538930286643)) (node (lf 103367511432038389123694614) (lf 1135009369000869946) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130791) (lf 9003074034455920082956) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698111115) (lf 13086851124) (lf 14698111115) (lf 14698111115)) (node (lf 138001394393259) (lf 783718698434543656) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103322218709) (lf 981902372551442508) (lf 139103322218709) (lf 139103322218709)) (node (lf 2056439) (lf 8707709969688055742500) (lf 2056439) (lf 2056439))) (node (node (lf 1843361) (lf 131954482479180) (lf 1843361) (lf 1843361)) (node (lf 8486466157489772093634) (lf 1080966172666970156) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1958119) (lf 12819251250) (lf 1958119) (lf 1958119)) (node (lf 3326251) (lf 7305757431078695960632) (lf 3326251) (lf 3326251)))) (node (node (node (lf 13355901063) (lf 3539321) (lf 1098999263142838360) (lf 13355901063)) (node (lf 59927477723173) (lf 4295393296) (lf 59927477723173) (lf 59927477723173)) (node (lf 1080987069898670280) (lf 119852807749684) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 13577380161132323242064) (lf 81373255860236) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 12013723795) (lf 107213658423336) (lf 12013723795) (lf 12013723795)) (node (lf 33538661720085) (lf 981870486713892892) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332425) (lf 138546787221568) (lf 53332287332425) (lf 53332287332425)) (node (lf 13872528070710125068344) (lf 9002812830075578630164) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 121506572230805) (lf 981891933365026870) (lf 121506572230805) (lf 121506572230805)) (node (lf 33539064438813) (lf 1008898681950699560) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827035) (lf 9298167936022699835476) (lf 1827035) (lf 1827035)) (node (lf 8658034753) (lf 8117513238520078680100) (lf 8658034753) (lf 8658034753))) (node (node (lf 125355601207458) (lf 1008922877850550356) (lf 125355601207458) (lf 125355601207458)) (node (lf 129207314800843) (lf 981894675969933356) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175112393) (lf 13557555274) (lf 16175112393) (lf 16175112393)) (node (lf 3350935) (lf 9002902921859335503928) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10403029131) (lf 107213658325008) (lf 10403029131) (lf 10403029131)) (node (lf 4362461229) (lf 123151745286160) (lf 4362461229) (lf 4362461229)) (node (lf 8929188018558074372242) (lf 1080980466318344244) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16846315731) (lf 8707628891700623392780) (lf 16846315731) (lf 16846315731))) (node (node (lf 14295408773) (lf 107214866432044) (lf 14295408773) (lf 14295408773)) (node (lf 135801968418983) (lf 1134992876326354972) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956933029675210) (lf 1135039055815114816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846250203) (lf 9002947938064399990804) (lf 16846250203) (lf 16846250203))) (node (node (lf 8117414157133615939724) (lf 1135014320964337722) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 138551150198940) (lf 8265105207707556298792) (lf 138551150198940) (lf 138551150198940)) (node (lf 876647) (lf 1004418175020449804) (lf 876647) (lf 876647)) (node (lf 3244301) (lf 8707709972986590625834) (lf 3244301) (lf 3244301))) (node (node (lf 8486285992611741450374) (lf 1080987068958376032) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 59928820162573) (lf 1008922871206674476) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742795) (lf 1062972121699680338) (lf 7315742795) (lf 7315742795)) (node (lf 3457357) (lf 129754989428796) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1335429) (lf 3539291) (lf 129755928952906) (lf 1335429)) (node (lf 90068884478223274941366282) (lf 95660598984720) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125265038) (lf 837765192497971246) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 110016824881924623630630956) (lf 1098968476816801800) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10470137994) (lf 131952334995472) (lf 10470137994) (lf 10470137994)) (node (lf 11216124825265393434640) (lf 981901273039798288) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 134154714497172) (lf 9150539923744552026166) (lf 134154714497172) (lf 134154714497172)) (node (lf 1135043461982863588) (lf 134149814779916) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12349341846) (lf 138551552344108) (lf 12349341846) (lf 12349341846)) (node (lf 16711622839) (lf 837761893560320040) (lf 16711622839) (lf 16711622839)) (node (lf 53332555702301) (lf 9150566955237920948296) (lf 53332555702301) (lf 53332555702301)) (node (lf 139104664395965) (lf 9002812838871671652388) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826967) (lf 1117002671837872200) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 5100699692) (lf 1630279) (lf 1630279)) (node (lf 1876069) (lf 1004413778584485924) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 114361155321906) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3441009) (lf 7748542346939895201862) (lf 2483200005)) (node (lf 24741897609229) (lf 819750793317302288) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 9298239972726016966702) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194347) (lf 1098981670956531720) (lf 16175194347) (lf 16175194347))) (node (node (lf 5435957261) (lf 927848736091652124) (lf 5435957261) (lf 5435957261)) (node (lf 33538661834789) (lf 6862945485923151052828) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804116066455) (lf 963880277192015936) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880247) (lf 90169885884436) (lf 16577880247) (lf 16577880247))) (node (node (lf 33537051025421) (lf 119859854393396) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150620029098) (lf 819747494782468136) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1135030266232520916) (lf 1117012562409111628) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 2023663) (lf 114360215797796) (lf 2023663) (lf 2023663))) (node (node (lf 417827) (lf 954876383787122766) (lf 417827) (lf 417827)) (node (lf 8486466157489704943750) (lf 113254932676652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 1099000916571226162) (lf 16040911047) (lf 16040911047)) (node (lf 3162419) (lf 8707709980683172020280) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3154468903) (lf 136347495333904) (lf 3154468903) (lf 3154468903)) (node (lf 1080987069898670280) (lf 109956263641140) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175177937) (lf 6936714439023520940044) (lf 16175177937) (lf 16175177937))) (node (node (lf 14161436819) (lf 107213658619944) (lf 14161436819) (lf 14161436819)) (node (lf 93089501971846011145191444) (lf 1134992876326191132) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1794139) (lf 963886874261880896) (lf 1794139) (lf 1794139)) (node (lf 16712114361) (lf 103364025614356) (lf 16712114361) (lf 16712114361))) (node (node (lf 103914654638229) (lf 1135014320695902262) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738221977629) (lf 7600959370658021179432) (lf 35738221977629) (lf 35738221977629)) (node (lf 106390194929471084095537232) (lf 1826824) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3187075) (lf 9003074047650059616292) (lf 3187075) (lf 3187075))) (node (node (lf 30239724216359) (lf 981902379597906006) (lf 30239724216359) (lf 30239724216359)) (node (lf 981897982089117834) (lf 1135017065582231596) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 15369576617) (lf 14094426194) (lf 15369576617) (lf 15369576617)) (node (lf 3506497) (lf 936849883469054008) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13624270987) (lf 107214061027344) (lf 13624270987) (lf 13624270987)) (node (lf 3154452497) (lf 109956263641104) (lf 3154452497) (lf 3154452497)) (node (lf 51133264076883) (lf 1008926169741606964) (lf 51133264076883) (lf 51133264076883)) (node (lf 2007157) (lf 828739303156154380) (lf 2007157) (lf 2007157))) (node (node (lf 5838921751) (lf 13086752812) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651925142) (lf 954848888547278876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956382669815962) (lf 981894675969966152) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2072701) (lf 6789149506826970382372) (lf 2072701) (lf 2072701))) (node (node (lf 270359) (lf 116561319460928) (lf 270359) (lf 270359)) (node (lf 532543) (lf 819750793317302316) (lf 532543) (lf 532543)) (node (lf 106994141370981130044981282) (lf 1004406080929234964) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 129753781469226) (lf 3277077) (lf 3277077))) (node (node (lf 2751782949) (lf 1135039060579942512) (lf 2751782949) (lf 2751782949)) (node (lf 100344827939109294114947084) (lf 1008923970718318636) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040960235) (lf 828739301008310280) (lf 16040960235) (lf 16040960235)) (node (lf 3457359) (lf 7748542341442337062972) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1335431) (lf 3440993) (lf 129756331606096) (lf 1335431)) (node (lf 129204361715851) (lf 4295327760) (lf 129204361715851) (lf 129204361715851)) (node (lf 53331750412365) (lf 963865983540789294) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104396091627) (lf 91265370996744) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 3154255887) (lf 878294296783290396) (lf 3154255887) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 1135023662652096528) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 48934106587207) (lf 954865381221597242) (lf 48934106587207) (lf 48934106587207)) (node (lf 1135043461982748884) (lf 7748542315054057996300) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 6107144219) (lf 107214061273134) (lf 6107144219) (lf 6107144219)) (node (lf 33539064487979) (lf 927833887449907240) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718556701) (lf 981897974504865868) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054572732) (lf 828752497295687716) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 2214830097) (lf 116559171977292) (lf 2214830097) (lf 2214830097)) (node (lf 98530627489893313900199942) (lf 138546787024940) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1941733) (lf 1004406082137194534) (lf 1941733) (lf 1941733)) (node (lf 3162407) (lf 134152364916786) (lf 3162407) (lf 3162407)))) (node (node (node (lf 90169886736517) (lf 3277173) (lf 8707809069770579001418) (lf 90169886736517)) (node (lf 59926403964941) (lf 954858784151683088) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 102258876825652) (lf 53331750363153) (lf 53331750363153)) (node (lf 16040943823) (lf 14093533192) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 963877533110681628) (lf 1204243) (lf 1204243)) (node (lf 64324987412517) (lf 819740897712635932) (lf 64324987412517) (lf 64324987412517)) (node (lf 1108007568553853078) (lf 1117002666804314176) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 9150697582724241866934) (lf 9002749779680795328532) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 85835946946058649289785356) (lf 107214598045750) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 963862685005807656) (lf 1548349) (lf 1548349)) (node (lf 1135028616763703452) (lf 1135030259721961548) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1958079) (lf 134151425392676) (lf 1958079) (lf 1958079))) (node (node (lf 1466531) (lf 1008919577168183374) (lf 1466531) (lf 1466531)) (node (lf 48933166964745) (lf 123151745286188) (lf 48933166964745) (lf 48933166964745)) (node (lf 15503777959) (lf 14966816828) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 114361557975096) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9740205152083120300038) (lf 3539325) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 131403384971407) (lf 1116992771199516688) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222141603906) (lf 1135017065582231604) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 8707601870102859120652) (lf 7852679219) (lf 7852679219))) (node (node (lf 10182836931262867980292) (lf 1080956280485314600) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 31339772796967) (lf 85767007666204) (lf 31339772796967) (lf 31339772796967)) (node (lf 67626072629275) (lf 1135023662652096576) (lf 67626072629275) (lf 67626072629275)) (node (lf 8389615675) (lf 108861583835156) (lf 8389615675) (lf 8389615675))) (node (node (lf 121508719763613) (lf 107214866579514) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311901) (lf 8265042157312772997160) (lf 68723839311901) (lf 68723839311901)) (node (lf 106390194929471083827036192) (lf 1004396184787566604) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3326211) (lf 9002857875967457067046) (lf 3326211) (lf 3326211))) (node (node (lf 96218610196615) (lf 1117010368419266646) (lf 96218610196615) (lf 96218610196615)) (node (lf 51132727140427) (lf 119852807847980) (lf 51132727140427) (lf 51132727140427)) (node (lf 16711753897) (lf 15839256684) (lf 16711753897) (lf 16711753897)) (node (lf 3211591) (lf 1098979471933505592) (lf 3211591) (lf 3211591)))) (node (node (node (lf 7453250302387237781643) (lf 13086752784) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7583686673) (lf 1008916274136809488) (lf 7583686673) (lf 7583686673)) (node (lf 64327135158293) (lf 954863182198341686) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329169461) (lf 7453331359479384997900) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1761431) (lf 13086851116) (lf 1761431) (lf 1761431)) (node (lf 35737953558581) (lf 1080949679992700956) (lf 35737953558581) (lf 35737953558581)) (node (lf 68725987057755) (lf 7896134315027861192776) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 6936741473815424745508) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 86441664369572614215221262) (lf 123158389325888) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1564859) (lf 95662612267052) (lf 1564859) (lf 1564859)) (node (lf 1876163) (lf 1004418175557320724) (lf 1876163) (lf 1876163)) (node (lf 3391773) (lf 6936804531906789441586) (lf 3391773) (lf 3391773))) (node (node (lf 31338833174537) (lf 85766202163216) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465414) (lf 1080983764853276716) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943819) (lf 1062926485121237000) (lf 16040943819) (lf 16040943819)) (node (lf 3162451) (lf 8707854098070271393852) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1597579) (lf 3539297) (lf 129756465823826) (lf 1597579)) (node (lf 1053937981793255562) (lf 116553870049296) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843434569) (lf 1116988373153087534) (lf 62127843434569) (lf 62127843434569)) (node (lf 131957302051044) (lf 945853783786012680) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 13892706443) (lf 107212853116956) (lf 13892706443) (lf 13892706443)) (node (lf 1089973376620322978) (lf 1135026961187029008) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 48934106488855) (lf 7822320309438543102010) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 7748569336651822268428) (lf 8121147479) (lf 8121147479))) (node (node (lf 12550643867) (lf 1080971124630487086) (lf 12550643867) (lf 12550643867)) (node (lf 103916399648939) (lf 1008898681950535720) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977949) (lf 1008922871206674508) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056879) (lf 7453331372673524531236) (lf 1056879) (lf 1056879))) (node (node (lf 6509830161) (lf 119857706909772) (lf 6509830161) (lf 6509830161)) (node (lf 118211393167559) (lf 1080963973643681836) (lf 118211393167559) (lf 118211393167559)) (node (lf 15906676901) (lf 1004418177033715754) (lf 15906676901) (lf 15906676901)) (node (lf 3162411) (lf 9002956961756329164850) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 1062963868517204048) (lf 4765048839)) (node (lf 4094009357) (lf 1080959575597105168) (lf 4094009357) (lf 4094009357)) (node (lf 123709085573321) (lf 109955995140148) (lf 123709085573321) (lf 123709085573321)) (node (lf 16040714415) (lf 114355115524104) (lf 16040714415) (lf 16040714415))) (node (node (lf 10134659219) (lf 1116999920441557020) (lf 10134659219) (lf 10134659219)) (node (lf 64325524332597) (lf 85767007600668) (lf 64325524332597) (lf 64325524332597)) (node (lf 66526426882133) (lf 119852807848000) (lf 66526426882133) (lf 66526426882133)) (node (lf 13872528070710259515448) (lf 7305712375291212873748) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663780156267462668) (lf 927841589735833654) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 7379535391378320605224) (lf 68723839311931) (lf 68723839311931)) (node (lf 778331) (lf 8265105231896812109908) (lf 778331) (lf 778331)) (node (lf 8658067553) (lf 7748542328248197529636) (lf 8658067553) (lf 8658067553))) (node (node (lf 88255274414894044227608610) (lf 1117005970372755534) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 13960290502) (lf 109956263641132) (lf 13960290502) (lf 13960290502)) (node (lf 16711999689) (lf 122608163684412) (lf 16711999689) (lf 16711999689)) (node (lf 3391803) (lf 129754720993336) (lf 3391803) (lf 3391803)))) (node (node (node (lf 5033271307) (lf 3441023) (lf 5033271307) (lf 5033271307)) (node (lf 1071961176664260750) (lf 113254932676624) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361361107) (lf 138546787221556) (lf 133605361361107) (lf 133605361361107)) (node (lf 16443662547) (lf 6936741460621285212172) (lf 16443662547) (lf 16443662547))) (node (node (lf 14295408787) (lf 95668450738220) (lf 14295408787) (lf 14295408787)) (node (lf 101717107957911) (lf 9297996768450533867548) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 1135024762163740736) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980599003) (lf 129752305074196) (lf 16980599003) (lf 16980599003))) (node (node (lf 121508719730829) (lf 963877535123947578) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 1008898681950797864) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709957996704) (lf 14966423564) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227913) (lf 936839987864404006) (lf 3227913) (lf 3227913))) (node (node (lf 100617059360903) (lf 1080983770423492698) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458688525) (lf 138546787221548) (lf 51132458688525) (lf 51132458688525)) (node (lf 1117019166727536808) (lf 1004417079401119814) (lf 1117019166727536808) (lf 1117019166727536808)) (node (lf 3457353) (lf 114361826410556) (lf 3457353) (lf 3457353)))) (node (node (node (lf 42333143965709) (lf 113260637044752) (lf 42333143965709) (lf 42333143965709)) (node (lf 4362444817) (lf 116553870311440) (lf 4362444817) (lf 4362444817)) (node (lf 64327672045589) (lf 900819986133090358) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104933028083) (lf 9002857861673805905932) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14429642887) (lf 119859854393388) (lf 14429642887) (lf 14429642887)) (node (lf 66524816023607) (lf 8265096193911231774748) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 8265096218100487585864) (lf 51133398294557) (lf 51133398294557)) (node (lf 139105067245805) (lf 8707628904894762926116) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564833) (lf 138551552344128) (lf 1564833) (lf 1564833)) (node (lf 96718788228421268288241696) (lf 1008901980485435436) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 860280998322323492) (lf 1892547) (lf 1892547)) (node (lf 3522845) (lf 828760193877082162) (lf 3522845) (lf 3522845))) (node (node (lf 101716168335525) (lf 92362466721808) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912858300615) (lf 1117024657037197356) (lf 114912858300615) (lf 114912858300615)) (node (lf 15772246187) (lf 1098959680723648520) (lf 15772246187) (lf 15772246187)) (node (lf 3408215) (lf 115462009143366) (lf 3408215) (lf 3408215)))))))
set_option maxRecDepth 524288 in
private def p28089 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x88e0da8222875f0e241d743ab87120eaa1d3c389074d0ea61c483a887a30e2c1e843d387160f4a234c38d08d112c62a484b089671524259455d8a8a1572277c54709dd13ae2a384ea89d3151c27444ed8a8e13b22adc5450ab545b61c4916ca2cf0c3c8b350e18b3e4382897c38d225d446e0da911aa2fb16840e450918a9242420b5c1b702d5425e1bc90968c2b06cc30a45b18b321a3a12fc1e303d216c412f47838f0605da8bdc0c5017e442c872517981ee04228bbc7b91007207440147b790861eda8bac0f50626043241cc1a302111dc63b88838a2e701048b581e6a2e3069c087516f8c2e18642c642598e7209640c9516d809216dc1d7516b8142027401251698afe00640f3516786f21aac07a82eea2cb14f43a58552a2c7149c2ae50dd885e43728b0c27b04fa29a28afd15f08e211f476c515fa03611dc76d4467871a119a8aec199067a045409d515b8b2e177a8acc7450992142c8a491578336207c09d877f8fa61dfa8aac1190db2115426d51538dc20cba2abc53d0aad454626484bf16cd453e2d685dea29b18c4317858ca297205c420c8431081452629e819b0a16154a8a3ccd319b6115467051458b5a176a8a1cee1204e11cc81051418e4e1c4a233c66b08cd44fe1c6848e8747152435883a3096d119e0678466a27b42f4896858ca2770e2c2ff858ca26f151489b433186ee0cc289cc1790306041a89bc1a70ab91e9e3e387a6a26b42740d1818302c944ce0628468a2633cc42378f32a25f151c2a48462a25b16d42d88738a25709dc60f5129871a031423351278dc20cc2892c38d08cd1d864088760a24703d41785121836616b40f2433386ee0cca88fc3770dc20cca88ec11f02cd446e2ff8075044144662958450a22f1cec33986f884c30dec13041cb836216840e5511584ba444e31e86390b1908460d6805d0421157e222855ea2233a2c74683dd1d05443e1f283db201937be05780b31bdd443639e86f8a21703dc25a510987be40a2883c17903060422031c1ad00c60842880c1b122014416348865f0915440e0bc8183021d1dc64088770a20300cc0e550ff8b3a1c3434747738f8e1dca87ec57b0afa1bb259ec5b7167943ee06a813aa1f3165c2d690d2a1ef13242a950f58e820dfa879c59b0b2e3cd2878c6451e5d43be8698738a1db1b3439c50eb80c6083a3d7c8490f5d07260d880350391044608885950b2640b2088cf350b223cda086c10d02f60442874c0cf08d50b661b982d8a1cf166c3fc50e58712010c05283aea1c7166c870c0330ff1437e03583cea1bb10ec2118a7ca1b714f42aa813921b3205486bc8510eed435607b810ea1a71b7436d858c81272afc27c8bd6811f023c005809283cf06cc0f34b3d83662cf2866d017219a401a868c5fb07a20f3400e86e30b19433e08b84dca19b0f84742440d8a96029420650cb80d60f4a864d01707d23a12863c5970be6187a862c7cf1037207440d50c3806202fc01250c18db2046418d50bf86ee1ba485ec62f0e7142ee2a285290ab942e6343871682d719ac06782a082d305a40bc816aa16f169401f839aa16b070402990b38f1a1d76425875ca16318d432850af8062022a856c013011542ae0188159012542a6018815b0125429e3708738a14b20a43c750a38062056c04540ad804e0f9c0568086a1431c44310509f8c2215bc4138849104119ee37a847f0cf542760d1810aa13702240a1814d032542661928192905320f441450978d6a040417750958c921ce2849c6690dd60a8a848c6b5020212d23b7c79110561dba847c177101221443c1508d8d921ce2845c6330ca1422631a8260a10f1b143da885b107d421636f84ea9c1b166c0e34df79c1a08f411d8df69c1b37ac1218e0ca10701a404450818a8a157a060c38b018118562d6820305c601140f446138c2a158c309507f8206064a060c5ff00ea0f4205fc0c1017e064a41ac7af109220d2206c63f081941f61bd863f04c141ee1bd825ea0cf152c31f84108fc306dc833479d8a9610323acc7590f391f6e40887da8fab21243f0474f8e9e1f523fcc1b103911f9e41987e68f3f21243cf47d781ee064a3a9c7530ff11d463a887d68f33212c3cc50798b323cda12dc37b04b541de3cc884b0f411ec62cd8e508f2f21243cb47a38f6220f43d150758362072a839c8190ed720cc3b5462581f603fc01246218c4a15cc31040f981fa03e4012507181e603c4012506f8dbe0484275506d8c1a02041f74c7d8b2e194259ec04903d11a5e06182a08d231a5c2ba869096772cec18282f706062cf259dcb3b18fa0be45a54b3b85f60c1c59d506b847a08ec1128e669cab3d2c1218e549e9f3d3c1218e58a0d33eec2378fb8a0cf030c33082a0a0cb068c831c0f5021d41867da83e11f7d07060d481c0a0b706cc2be829b03d53c06780905b20c23ca41548f889e033c0415f82a705763c3a830c2ad05863c0a82ed05512f621dc13b8914a0ab415448f82731121416e82d8f01a0ba0acc1648f00a0bb3c6c1578f80a0b73c447bb82b71f61415e82d905720ba417e678843b14dd417621a841f1a31416e82d8d33150610dc679505ba0b23446688843114f14166214842d082a2a1a82bc42b085e106467c505584ea0a2c4375053808201140c9505184ea0a2c520504f861603d4086504d806203aa825c1a106fd) (ReplayFast.packedGroup 6 0x4854780523780d248d62fa821ea23f0d8488f4cf58f7a0c72542ca71150a10dc67a4a71882e10c42148a70a467047c8934a5785ee295a918d12721f7198434945e3822e13fc87d45e18bc215c42f1522f8142077c130522d81be039c012522b88b612d2914c59d0d1d482e31f920aa44f096c0c582f2a44b003404652238bfa0882910ca6b19ca0a0c5dd521f8f8604ea90ec3fb24371fbc40c5219852a430290bc29506354856061829ca4271ef48605211820212da907c55322861be28aac73f22a948368b5826089d30e341c584e8a417029413052098d460b62903c40d223645ca902c10f021a039c83851b7a36e1fb2901c7850fe5480607786a321f147fe8d1813c8f871df43e151fd8062420a3bbc5110eed47ee0ea825d04b61cbc0c582f0a3f3116c8485173814a45ca8eac37723a947de3e381170daa05dc24d84daa3eb020c73e51f3a0e2043a8f8c5730b061a4a8f7c3a1081d47b60d18166a3d7202440a51e9827a39e63be87ce9c5b39e40558e2ca3cf068c0b051c3822a470a08dc11b023a00928f2c0f7096d470e1a591c2a3c720243f5511f823e447a8f0c7270e31477e100917ca3bb068c88e51db8d5a1ce28ecc3c323af18b41fd51d58dca0cc4332c6650e71474e01a9074a3a31f3c40d8556a39f1ba419951cd8346043a8e5c74d0f1607128e4c65b0d25041e01a8106a38f144439f839aa38b1ca419951c38dae0c728e0c5f50439398e11d8e628faf15243eb51bf8df646f641b87ca8fbf1f7c40c51bb81c603740125139a272058a8dcc15d021946de40084a498970bd40864b9584b6098431c8220949f293c5ca827f189546d628e855ca3671b641e184dca363026c1fe51af8dd613ba8d6c17d0316041a8d5c4c123530e4435180ef0949469e07a82eea31f182439e8519022e1b541e186fb231e13728d2d0d70f05468e3bf8856a343046436c831ca33f05f40c58108a2ab45541cd519d8b5a079a8cdc1a5210146662cf81c6a32f0484276519582ea464e31483faa32316dc1d6518f8f8e21528c6c31d041241ea8c5c52b22fd46260698108a30f43141cd518581ea042a8c1c13d21b20e6a8c0c62907220ff28bfc1a50ab91db63b6880ea2f718d483d51738c7e41ea8b1c6d509b545860728108a2bf20dc42c51558df6450e41b8814a27b00d487351238eae204a88ac5ab2213165c2ed50f982ee209287bc39f096d43d636a880ca1d718d412e47c58f8a207a86dc7bd06354346067866b0545433e004801501d5432637c85910df542f61bd917aa13706cc89e425986f60962825c0312135097e0d9825e90c70de4891486186f6445242fc19b21b521760d9917290b7457c8a148518e8a43da33dc5910cf5213e8649014909715148b1484984f24582421c53f22a920f61f0910890671b7485e481d836643e2408c36f21e917b62f690ea901b14fc8674555871643420dec1a9037908360d6820c841f06b410743c5870a0f121cdc53d0aa90b6e1c1839a852f0dcc16d41d38356074a0e8c1ab03a109461ba8250838706a40e141bf835206fa0e2c1a9038906be0d782968fa70dbc825437f86de0dfa22cc38708b10e5e1c1839687330e0c1cc439d87060e7222bc38708ad136629f84d889bb14fc26e43fb8a860fea3c2c7d30f091f463e987d08f8b1f4c3e247bb8fa61eea3b6c7d30ed905de40e81768efb20743be47f1903a1fc23e3c81d1019001e3e380068f2b1f1c3ca47638f8e1d8a3aac8110ea91da64088768906320cc41847ef90661fba3efc8330fbd1ece42187b29003210c400483790a2213a404c85110111f9642887e48f7f21443df482190b620823abc85b0ead201e42d88068ffb216c3fe47e990b61fa23dec85b0f791ed642d87b4905720ac41b47ad907a1eb23b3c83d0ecd1fd642587f48f57212c3d5478990921e223a6c8490e991fde42487f68e4b2184392485990ba1c92412c8630e49208e42f872490432164392456f904615ba3c4c8210add1e1e412856e82ef1e1c0bb47858f1205da3c0c78502ed1d5e3c08176800f1d5c00347558eaa001a3a6c74d000d1dde0cd853d0aaa20544288777022a04ec42786d70df2204c42d87bd05720c6a18cc37106310c6e1b8831a863b0dc418e44db8a7e136a251c5410945129e2a084a6894b150425243f98a860fe21fbc54307ed0ff62a183fc8aa714f42a9454f8a7a153a2a8c53d0aa145960d09164a2a70ddc8a950858a8e42122afc5450abd442e2a4910aa27706d489d512786ee449a899c38d2265018e2f68062a1bf0e2c86f50e98cd643a2865c38b219542ee0d290baa12706dc84950c186e24302706c1b11c1942de1c190b6a1130dec844506f8a4a41ba83cc59b20f109761bd825c84c70dec13141c78362071a208c54b0821086e0da821a843f06d410f421d836a0872273c54709cd0f561c583d4879f0e2c1e743cd87160f3234bc1b70d2d102e2a5840a8813152c204440f8a96103a176c37905d90bc61bc82f085e70de41794463871a118a19ac37706690cbe1bb832e865b0ddc19641e9836607a20f2c1b303c907ae0d981ea844306d4110429d836e0a72150c1b7054111ae1c6846a88cb0e3423241e38366078a1d6c389075912e62a484b8896f152425b44b58a9212d2175c37905d50bbe1bc82ee854b06dc152429f836e0a7a151c1b70545)) (q (ReplayFast.packedGroup 6 0x3f4659512f88da44ba989c51526254b8607a92e0a4a30d2c92851c78336471a9b2c1a721a917b60d685ec8fa71d2c3e9526b890a49aa8f7c44123dd41be2a3906ea6c701742f4820ea6c3137c1e9535f82ba03aa05fc0bf01d5484635a9210a6bb169c2d4873890a3132442853558a464d529adc59b040d4d66034806520f54d5e1cd921ba4360ff29aac45b26a704842755161834645829a8c72f0e5219b48a643b59c720ed4800534f8bde165c2c6534d8b5e0eaa82cc7370e5e152407f84b71c7f010c0c94a7da0b229f454084211a3129f621b841d14f9332e6658437086a10a45414ccb99962a842158a80999710e42168d329967076c1784c8d999610846594c87991a10846434df59c7e02cc0578df49c7f38fc0558ea0a6970a0c1458baa9d833b0415a82cd1f393b0677382b71d813b969a582b7056a3b929a5cebf059a3e6267cc1f119f2013a9a4c66505452d8e2618b62a68f3f941ee8fdca68b0a5416853438bfe01d429283d2a68318dc2c6533f8132109c31483fca67b01cc27283d2a67742cc027533980d2088299bc7290e2546360898185231944be239847d1bba44bc6e84d83822e360a99ac19b0275493e0cf8425249d360e0cd813c9a4f0a041458a2496c71d148064b05859a0ae46c14b038a92151c28784f91a4d2bc62a285490a8e2bc458184f516092d865b084c316c54cce2a485470cbe11aa998c8410d814cbe18f907a9b1b15242a58d8ca65b0d8438b532b818603aa994c159215d4c9e19a8364a64b1a1c29a532380d20232990c5830aea188a98fc7630fb9495e01d9256a63b1c5429a4d579aae0f546b24de785420cd26f0cde109a2379a98dc481225d3686124822f1b414c6605e81aea62f121c6ee530582ba15142a3848726094c562fa8220a5e3120c9784d8d9afa45b46c652038e1e1a5287cd20307f5135626a84d321f14bce2a4854725e54c4e2a2854709fe142c69553118cc24c3e06182a2a61b21044114399807e16941cc530ba2961b12984c15f0e292b5e62e8ad709f2316a983c31506cd0f562a3854b00ea17fc1ea53058e1e14ca981c0d325f50fd61fa83f321f14c0638f839a8b43168488052ff8a92151c87452fd831e060408752fb831e060408451438db2450c90c52f983421d2c36a84f706a2498c8de86f8a5ef009c055823b25eb33e402c52f3818a11aa6acc2b51ab14bc62a4854725dd44be32f912ea5df031423250e9871a43a2976c2cd03854bae2cf91d2a5d3151c2a592e78be60f32972c6eb02520cca8c8c0492321214629e85090ce22144971d14b0d814b8618582f09c0700fc0e84dfb8bba177c31990ec9bf337ec15b82b91bf137ee6fd82cd1c054b7e327861b0af617c42f790ed25594b762d583aaa52f4a5c22b41c5859209140e252db8e224b5a96cc6df09cd4b5e2fa8622a5ab17d430f52d38bfe0f4a960d2c1035d4b4602f83e1010d4b3e29785390f0f048427742118bd208dc10847598eb21e1a966c0f70965490e35a9242a59715cc2b883ff07564b2600983d0a58f00b40148df2a58b137c89952c386ee49ba960c7af0f154afe3ab87c8a57b4a146ce52bb867e2e2a423c7d1108d4ae626f83cea56f1e5c0e852b5801a006c04652b380260232958c00d0036022a956c59725594abe1bb837924294a6612481c0a14b006c15241bf837e18468528610983b09a413f8c1c9b334a646cc52ad8c9e1762955ca1116da09cc5c54107820e41d2948c37706f20dec10e929104354aa6584827316214a9e2bd861aa54b0a2c13b8c14a547160c34752a18cbe03142429124a53f0adc6d3529d807a015294ac03d25294a6e1bb837b044717fc03a8222a53306340bf837906f64484101810ea5070ddc1bc9282a52f1d4c3ec5295a166015267cd0b3038129c6538905919f2106c53b52938b6e01240f552918af6004c0f5528f8be6432a946c3ff01814a2e067866b05494a262f9861aa50f20a4307528586ee0dec939477186ee0dec8e040db85fe036c3b88678980f31241398c06a507198414f52818b3e440293fc33d187949f601a81caa4f7197c93cc5990d2541360ad904ca4ef1c2c3485177a2ee492293acad315a20cfc56d527380d2086a938c5ab075920ae0e286790f2320ac3c8526f8e1a0d92936c18d02fe043a935c65f226549a60c6817f0215499e0c6817f021149962219080a4c70d44408526186e21b5c4104c39a4c230fc19f8c38a4c30d141a88c92a4bf0cfc07786a3052a0bdc16c88110f6a1f2292ec1b503660972332c6690cc93b2e7658fd1059a3c5292dc07f032e04f292cc5f50c35475e04d91d6a43b067c04c921d0aad495e02a90b30385495609486eb09d5494e34386d0a41f1cfc9075251822a1b5c18d524f8e7e13dc1cd524d88964202925c19f086e155a924c6a301de0a5a923c7b70f81450e3df88588dfb450c37e50c380d206d48614f19848608f47264e719ce208ec78c4cf5822a0d2c36b8cf49cab3954922c23d04763a92921c101097142b636a9154a01b1a7c36040cda22220f480640c9819a03240c94d3d82ce447408e822096031434287850716012a8e00490ac951734f45518417151534f6218841b1a7949061bb811f032547be051863323dd48fe08f8332a47b1b943748c7d0b1948ee31f80a5081d48260779208a3430cec10591a0a473) (ReplayFast.packedGroup 6 0x433406083d100b60274107901704b501861458a1a800b1e7c2a185ed041e0834002806106e21b5c1fd87ef0e4a1a6c34e87889bcb4e5c31f8ecb1bc9410e5d7828b1439405e12a8f6a9d9710e45e08427143102269c485cf0111380e943878e811319140448e03047a307431f844b183a18fc5a493d3202d380e0448c1d1692191411e8281050618fc52f841f1bcb112c80b46f3a0e602d2190c5a51c0502269c48645037202245dc8a27179609cc0ce8b810c7e2f8c2108321040e17340e681d517fe2e7c3a386a105fe4e4c5fc936517e2131484392488643289c5e5819585ea18fc5f18bb90e520c2c1888b9f17fe2e4c3508599273a0cdc1a88715180102269cb863f08964ecc9cb863f08724e2432281b90aea065410385990b9a07549cc93cb06e61a849b893c31d961bcc0188088832b4ecc9cb863f08724e2432285750ae60bd42e69399040616640ca830b27964dc41b986a10de6436476083210542027491246f38e861ca43138715270619cc7f98de520861afc379930c832b1d0c17a93970c7e10e439b8735032a05ec0be825b267201a482593db27961a849c981a71a4f349c5db53db8e521cbc1799371063e1c549c186731dce0b1c7f944398872107c50e53d18346023a9e5cb990516284a9dfc19906ae20429dac8090f954b0606484689c4338ec6ffd003076e40926fcc657258105060dc8df91bfe0ad4710413f827e05b40a0515981aa45629d1c23d04763a329b5c07f1629436639b873502b242bc081809d00ce064a590c511238e43640a0427d84fa4dac5908a2704de2e029c4c84927124e8a3bbc73f0eed42f639a872f226e069c08490bd090641329d0c3ab0142096a879ca5105f6291a878c28105062982703c281050629aa322c645274243c49ad859b183a09547034c1d983a0a04141826b1461420e02281e89c0307f40f98e009e7b4f6c9ee4eb19e7a3ac415c8f069c0f381c79a4b49a7960a041418a5a94173cd41218e5084fb282c141826b04fa27f2424cb4910924ed2703c22b1df129e67998f2f0772381a3d8c12906691bde02481e685c7011417146458b364e8437b85710c8a420c87885cf040629e487993bb04861ec460e863f27a24efa878d3a10b3643c2779ce0b03ea3bca841c64504fe43c42e782030ae2307465a863f21e64eec12192dd277e002484187b0a1e32d24322c28304fa19142e78a030c1643ca77ecf4b04563bf27a1d39522fe023a322c26b05061914225863f080a4eec51946459e8619148794f43a1e23d0a9eeceff0452395a9edc2430456392a707cdf91c1d4f5e9eb93d995122a8420b8a82a7af09fc666842519c54f4e9e98a89082a2a0a9eac37f108e1b129e9c27f084233329e8d2dd0012420a74cc3c31d314eb633992e30aad2cb63508850947f06149d6825a94172cb45058265147d2cb6134827b16594f3e62493cd84fe29329e5ca7904fe32d260ecc1d14d2099c51f4b499692212450553c58cea40b29dfc63f277d4ed6141828114014e862cd93b5278a4e8c2e68bff27423c4a9e4c73b0ce61b029e3c61503254f169da86f717724f149bd85cd17fe0cdc17a8bb9172616642e78bcb06162e7c350863f17c6289c9cec747033a10841bf93930f9a2fe4420939d0d7d4f169da93a2a7874ea45d082f717754f063b087a4a6d74dac1388289141d4efe9a683a70026028482c8b95064a096a83bd07703a11e6e3cd87db216d0b8e17181e8a76b166c9da53bd806204229ddcf331c0e0edc79553b9834247429dad3970c7e4e242e790f3276a112c9dbc1a721014ed69cb863f089e43c29d9d34b14314ec61c893afa3ca2eca3efc7df0aad4eb6192807117294eae1928220a73b1ca49ce53a985f60c145cc43218e6e1cd4150829f0642031c0c953a783424e4a9d2c19b2725420e0be81532106096a252c39109494e7633a867317d24e7460053a396422ee41428a26a7432e4c1828bb8a73f287c1458bb0a18b459486287d2a3a31d2c8e887d2a73b149c389539b975609d45ba539997763a8e1458a2881131ca49cb81d504aa3a8c389815f01120d8c00d80671bcd3a8e12a87290e6a1cbc1b2836d023e054c9cc82589c833a8c0558e40a7334dbc19a5397a72e09dc13a8a16a72f2dcc1458a0ea72b057c047537f819211aa9b5d36b16111bde37b937ea72713349c7d30b0aad4e360ea92e0a70f100406052d18ed24b4237bc5990ded41e69c68a1a8def1ca438a938f04824e1c60086f720f14e1e3948715271e09049c39078a7231a84362538f8b363c725a4c27f04f62d229c6c28b17594e2e2128be2a7134e2450b828713f54e26144828b16214e1e37b9382a70b452c2ab5383977a4e061458a2a905f191c3628841105d4dfe2cd8f34906320644188646a6fb0d44600537b944e09cc5c053798ce60c147d85377980a0d6c61052bba5762ea69bb835106722ea29bbcba3068a2ef29bacf2d07c239429b9c23f1d194db65c9936d174d4dc6508828b17154dbe06382a0a5772e5c95d8b88a6db0ce45dc536b84ee27ea9b4c071043d4d9e12a821c99f300a467c41bf8b2606fa91ec72924794bde0fd92f690a31cec42850ad89ee42b290ec42524391dde1a28776a69f169c9a74d8389f2360a94cc02d2531429e1bb90a6a3b3026c8ec51b3823246ca8c0c41f23014d8e11b93629967))) (q (q (ReplayFast.packedGroup 6 0x40e22f5c175034e4204145872f097e24245d941d18c6a18f4002943503a10e561458099236e2eca1c9c0ef094907469d981750c6a18e400281a70c3e41e40e8884b2706182481241d1800a50ac0ba939f0c7a18e4a1781a7210241e44fe841327321cbc9c693cb0d420dcc89b87430ca618fc821854303da0934394862726e24ea433a882f0d82211441f88030fe21ed441081d1144203bc251920908a611541498a230cda147434841d18516026499f88e911da2ecc1fd8393072a49242f5875903a127f60d390810e5e24261de91e491c72104a0a866f201914f647288e30b1905d6693853d285618e431e80050e5e50bc0ba84c7099a4e7c9cc841f86221a043684175800a18f431c942f0c7e18d429e83b1089e093420f942b0e5e27f414581a11c82205c40988010f7a1fa4a1b817512120c44885865f0da105d682183b103aa0c34a1c82ed23f60e9c51082930cc20a6c1048391230240cc50a93711f8605d415f831893fb18fc82187490a7a1cbc50b924b10261fa44fe933ea87307541868194a86f14f4002863d0c6a50d61d885d88a7b14f4693482f8c0e20ba29ed42b0a7a21462eb93b28a7b214429e543385ee293a29ed42b0c7218f431f80050e5e4e64821942f271a4f2c29e84c3243b2ecc1458a208a7b1a8421187490a7a0a2c0d082ff1442390440b8841282a19bc360453d86e6108c3a4853d0e52189c50b8bb3033e026490e80ef1c820f0440b8813100220843ab84a30226135c22984ef1769214642886390c7a00143979399285e132438e939ea86346ac2c648518e9250ac31c863d0c7e0014313872f2732410ca178423271a1c748f2910b27964e7c1c784610cbe1a84a1882ff034218fc82184230c6a18e400287292772214419b941f270550c650b8bb5033e02642799356a85f504414588eb11de1632a16c4b5096203fc1d551ab871a0e24258490b836e0e34335858c9213287450991ab1441240e484890b0b19240648089030b1950ae31a9388a8530bfc9c854158d4603bc394872f10021edca0a5427860a2c2aa12c29b0661508e1658f4ca8430ae4786541f8c3e1c52a0ed41b17f613045f9541b899a13145f75419a832131425e8beaa8332f942658bf2a82f02648db54158946482422982930cd91db62618557102e21049c8471d88ba442a363c76d01691b0e363871d0d85504e3878690a82321ac434858ca81b503413f826727ce5014a07c1a70abd5036a0481a70abe3046608826914b5416639783a70756442c8bc801520b2120c0a380ea970728a41398b82a8172dd41398a1896ff2dfc5125409a7ce09a460d540780fe3a229d8c6ef175a069c50b8baf17161a4485d855d06da023c55d851b06ba01fc1e68bb5078639da8ebc4c5236d461e0d0874b0a1a461c593c30324c5280620e8c1093fb0e3c9d84005800a18d44fe81ed164e28022a7c81b0fe2153c8a491d709e627dc1e093e314c9029e0538192a80319cc3a29400a5c71d1433a850725c54f4e2a693d293fb001431a85c913f95016608827f1465436e07b91608f1321043c4416d909a05b486d54038a0e142c55f53a58e8a4e92a00c7210a9d4f7650e841d14311c8640b8815108220dc3608721222d4f4e9e993dca7ff0fa474440fb896e03ec25853fd80da087a9fdc26d218a2c7a9fccd151a0619d462b4d399a7219d462f53f7a3663dd68f191d89dfb3dd477e53f5813646de07791b6a6631a8499853f38daa045c37c91a302754fc633b8a4ea7df0d549dc51b787221a8c8db53ed8f6e0b627bac225047a3dd29f5c35121894b8e971854ea7d32db41368b0aa0d719d45164f3da0d63cf29aac5110a1213dc4fb8a6126aa29929f3ca6727cb099c51e53e38a4a465a9f0cbad04e62dda5bccbaf04e62de29efcb8504e62ef25bfcbb704e62dfa9eeca1d1436105c51251438d4214fc8a153db8e8a155a9e9c42508622f429cec01b002a029a954cb2713fa2806500827904ca28c2500ca1704da283a4fecb2713f627f41338a00964f2c9c13d828504de2dca593d2a904fe09a4593539b82020bca9adce7f04763ca2986c9f504de2aca97ac0ef09451bf628891c706ba1bf28abc44d1c1d450e1b991429deb455c1cd4e5d88763972760d38b144d39762118a1c9c1f3b047a28eb305723c220a0c1411c1d393677a8e4d044a397277ac23b04523bd295bc2291ca11e6e3cd8320a50f1cfc2848552a36f46dc1fe5225a3161882843c6731fe541ce11d8ea0a0c330749cb482f8e8620ba07dc0fb08d12f0628a8e8a883f2f045bf8bc90c7e107c5f04bc1886a108c9cd863f1781405e00483aa800b165c0024ee594aa09fc63d4ecb869a4ee2758c74b230e1f4a720c7490aad37963a4854e97033b947584a3f8a3a13b23c4c6750d811a7660e939705191a6e51f81928c8b10749dc458fa0c239aa178c02925e908361a790c4811300f40274005a712173c32293890112001431f8c1d0c7e0834146ca27170209cc5dc40058c8a02249d1844b0009065608082f0800b19149c48089041a17345ff8be30ae615c43208645271202241068a271796108412681ed0352163c3138e41258e07043c5878f0f5a20a41468747000a405c0ca935a800b17a4002860e8bdb4adc3c5420da746173c9cb863f049a07b42b9858f1d964b1c0e0878b0f3e379422590790c0a) (ReplayFast.packedGroup 6 0x214469392a901ea0c2c08592ab06da121c339835d1fe9074606a80050e5e0bb43178631041a445c5bc91490c6218cc1d38175000a1cbc5bf832f16fa40cc0e8830b25c2469c3cd92ab0d3e1d1432682011e760684182939283a305d45be86330c4e07447ba5033886e4f7279dc63311de2ebc81c914d083a0e443308f3b058640ca8a4c6310c661cbc38e80f7235612dc8a680170755445e10685d505d9074682181d111d92df65d98a2104e62df282cc09b083a46da5bccb79099a506c38e890096f32f2447988f10986163438e8bc481ab05d447480d5034e05d4176855f16f23b04265832ea02f4f8450d4b7982ea03540d382ed0abe0cbc76086330c4e4aac33a8fcb202e4ea45bc50178c4e05d41768633041a03540d3855f065e3b0495586751f96405c8315039975e2ecc50b839108423f0a80bc2f506162de27e5c1a70abe18c4319872f23ca157480b905896f32de47bacbaf142e10842304b798e8e23b435086c1108a200c7ba8b7904e60e4c5be4f75943a0e4c5104a3f83320d3c1bf446196e62ebc5d993f517310cbea058baa85db107c0ba828c81ab05d44748175229603542648b7e81ab05d406a8b7e82db118433640d582ea4aac06a8a3f229618c4319862f02ea001439782ed05ea0c149d4879b234e2dcc4778baf0526242c2c6829b174605b48378bb5175a13cc8d984171ee905b65d18675177a2ea428486d7222e05b490742ed841a28fc8a5867501aa0014197907905da06843a2863302ea23b435086c1108a206c9e9855691db2dbc1398a1285db28fc318862f000a1cbc07a830b05de0bb40d086330e52410c33093d323a23f4419b864b0e290bb634888ed05360bb2197c6750c662ebc1978b990d422eb420b92e293fb067c2128556865f23ac318862f11de1634319872f01ea0c2c177890b0cc20a6c176906f079a40e47e5420d82ea4aa206aca3f229605d40029181255618c431787290e5e035417a83052752469c3cd8cb311de2aec970858d13fa416c8ac81151745035633a874501aa083455b8abb0d421b04422881b28064592106c6750e8a142c90f914881ab19d4318862f0e521cbc07a830b25c20bbc3cd8cb30526035444d8abb0b1a0cbc330905b06c63ec206ac6750e8a142c06a9149041a205c47787b30b1a27f4168518182ea46049f48b8aa30305d48c091a3243a4c3290fc20d102e4cc45cc521d8cea1d143909148a3472aac5888b090a160d3c9fd5181860e0c14588514b82ea3b02830c1fb1c2d28fe20f800517fe2fe45f48bb920c22b2c5ff8be909921ca45c9830520f230045ed863b147d41e628493eaa0c32ee4264850b17260836182820ca08718c43178175000a5044821827311bd214642889f4a08718c43178175000a50448a6827311c140e65d78bad07862ed2760cbb116f609cc50f4d27a7be28aa5c4c13b2346445a51fcbe90a0e431419b936d0e2a047c918432f865e14f651f8ab5067a2e22197c3370c6218bc394832f0a7a20bc1a7889a905f1cdc39487350e5e453484d81b5036e20ba51fc34f06722ae24fec33706860cbc5d1490f8a1a2f6a176c36517523ec207ec2ef05da03f40f3432f85360cbc9b48330921b049410f482f905e0bca484c50f17b523b6486890f0b1923a65c18bba90a32aec1398ab288bb117425a45538e76066c2a9482f83060cd23cdc1b3036e0bb2390d14b0d85154e1ae85110ce61c842a94781a4a20d2c08a921e8e4b169c2ec463b8bde187a20fc64302ea41821cac63b268107460d0839482eb18fc31a817517c6150c0028905120e444ca15872f144e02640e8938d17722e7c1b7819d0e3a2fc4077841f17fe0bfc3928bf9034e157442590bb0a3630045658bf706ae204408b92be8e4b289c0ce8ec10729107e397841e872b1d2c17f84c30aae238c40b41d18c7e18d40ba8be3144e0264a1586270e5e2fa40e88395271a0c442eb8b9f17964d942108bf1097a46da1cac63f0c6a05d45f18099000a24144839113285618e439486270e5e2ffc9c681a717722e7c84082ff033a1d1c35084130e4a2fc425f80ef11c60e543e68c0124c62e4a392c1a72102104c1b7854322164794230865f071e2fdc1fe87f30fde1f44392837f0daa0cdca0f8c0089af2b2c1ab8c0088731cec33886c0852f211441f87f10f6a0ff43cd8296872b0dcc34f85430e52189c47187ed0f02208c1fd811309ae0f0451f8bf683a318d40ba8be90c7e2f8c5138099000a241448391132856189c3978bf91d8207449c683110bae2e7c3688bcb0cbe131c8db910b17e1074631a8a2717f2067c31f8ec117d22f8c04c8905120e444c313872f17fe1d142648557102e204c3f483fd071e4e348f28bb9173e2fc417f88e282eb07440ba942b0c7218f4002872f083e50ba0bac395285605d40e8939f10a212f4188936524390246008801f01210e56a15817503a218f431f86270e5e410c42883b108724e3418893cb26ca0e541d3921d26e2285c1c882f71f891d661ae8aba8bd750645e28bcd097e2f0a0e8c17503a2069c840863f0c6a4e642ae844b20f2410c9b885eb142e1d649cf884b2176146c9c189f514460d448c7475982ea069c840872f097e242451045eb85164dc40ba81d1034e15749cc80050c7218fc82186350c3e41e42f5939f1096146c9c183cd176a19cc9d886090786)) (q (ReplayFast.packedGroup 6 0x42ec1b68aa913f2023c30691f485a7293400281a70c7618f406a872f01ee47949b2871d221645e454990bd0cbe034c8e9867505a6349c9ad43938c760e4c4718a9882e31f343f68a3f06fe27e40b8851f07f60f0c54e4393834e18f439780f723ca442c8bc90bd16f9094614b81a7000a0354105841f183a0bb4889863f04a20a0c7038a5f148e44dc31d8a5d0726108453184bf21e2212c85d851b14da27dc532835b231d1086305872f0e3a442c878865f27890e4e06a860b2049094614b81a7000a0354105841f183a0bb4889872f271a339477293cf14d218ec66180810726094425f8cd3109642ec673836d011e0d6c3068e7c84a318f4397825119b619d407b91e5221642f432f8e8e872729a40d390811986020431d8413226e18fc66680990c720e4c21084610e76339c28e918b19c20f340478e9888c3334c33a80ef092a0bec35087290c4e1b044718845107e1fb440187b507f6128c90483c108a6451c14a84ef0252326a210c1a71986212c85d8ce7183e2b921c9c1a70c7618f4397825119b619d407b91e5221645e485e865f23a6491472c4297800a0354105841f183a0bb4889872f271a18fc14b827f05022a9c52a8a4d1c2a0e4c26484c315261c7454c439385fe0a042308e14852f001406a820b083e307417691130e5e4e3431f824d03da0e4c1d884210506381c52f8a5114ce291c14b84c90986410c878429785f61a841b984230a861d1414187290c4e0a5c47187ed102e208c7208de502e2066c27883fb13ee0f04269919714c90a5e17d86a108461d1414186270e5e298c14b871d0d8219d48784421800a0354105841f183a0bb4889872f271a33946718ee5279e29a421084c909860942210c2fb0d421d1431f8ccd13fa205c42088e30d8219d41284393841600143924319996e12f466a428d99ba32bc2658cce84a31cbc4bd8cd319b61c74889420b81aa001439786330c6a18c431782510a9a069c2af8a41281a3f2c1d3828d25c20c2c07a879b05de082c13f8267206628d451c858d07220a6c3308a2d069a0c147e38fa706320d92105c0050c5e18c439780f505de242c149879b0c6a153406a940d0c661ca4313820b206628c46098c170b1a108404c869f098a0e4414d866107fa301460787ed0fd60d0440087bf094a43040b98c1906361b5c610851d20de0d8c38b420b8e5e03d4177879b01aa00141058f68851b3f2c31a854d281a18bc31886330c4e0a341b7827f04ce3cec3a38a2f206628d44368a390d4216342a184c501de0e4c47188050ffa208c3dd883f05b24034149866f26a20c6452186d5087228ec22f8a36863318d40d3884b20d628da146c6350a9a50343198627051a28c46058c13182e108404c91d6851b18d42a6940d0c66189c1348a5f14a2298c04d84c5236e105452e42518c6a18cc06a80050e5e2804520854f25c20c2c1058f750baa501412884cd04fe28b451a834d060a1912128c635146218cc609842501321d14317863101aa0014313828d280a305c266924b0722486a105c62f0c621cbc8d3890b0526073431987370e521cd4313826904ce297c43b809b21360a6c5238a590682082c12887a90f7e430418c8a65022a41bc4fb454f81aa00142a785d50c6a3dd43199405099a1e2413f8f3b145a28d420e8eca8f1313343a286350c66189c5188c0518163bb492582fb0d42452440b87891829153e31a80d5000a09a413393e7148e29442ea86a105f61d143198a5f0e52189c52d84cd083a4164531914914c219d42a788450d81280631a80d514821934604862f0c6218d431980d5000a1cbc59691a70f363da4819858d0cc20a6c1b285d5140209fc5218a2d06aa4de2500cc2126ee301450090869ed318bc318863501aa0014134826714da21dc523858d06b619cc330829b1d4a0d9452c820b1ed12cb631a80d5000a40e42ea8b2d1e76301417d8c0aa07318d431980d504d2099c9f38a6d14be291c528835b05f640e2821c71d14c5302618582f501aa001482185d5165b18d47ba8b2d0c66189ca029149099a3bb413f8c09083a28d2821c30b05ea18d431980d504d2099c9f38a6d14be291c528835b207340e42ea8a5aa0731ca431384cd083a4164a00935514c53bb65188c13181628047764c099d964fbc6044a01983628046094eeda82e305a596ceed04fe06845964eed946230846058eed182940ce48a827f10dd2cb65218a2f165a28da7baca3d04fe502279dc27f05fe28ba78cc38d09113bc6485848e9ce3061419a4c1f8c1a04b40418e7094833bc4520827f183d3bc6134826714d52e2636a8505022e2e22776c19f16593a962fc821c972b004c0508b949ce3023c7524e1599c609fc5504d2781aa08f411d8eed21b23a9a5bed1d31ca92de61b6833090a33c64738481185ea081a14bc8451036155c0b8816f052d11869eb8eca883f107c447827f12f1107e140828310e90bb6176897b04fe2242176c281050621da106c1b5036606dc91340d581aa0bb42e9820c851b1cbc659909702024d3448584b883a31c3434a41759c2a07ec77840d582ea23a406a841f02ea001431381d1034e212c85d908108260a34319855f22920cbc5be8d2710a2131439d8b7908c223b4821819906ae0bfc47187cd10212de60ba81d1034e107c06a884b0aba0a342af832f000a45245be84c52176) (ReplayFast.packedGroup 6 0x199e33386630e71410e35687390cce12e2691cd2518b219cc69150398be2188a819c09d20f5403e04e82209f974b742d58251009242227e3c2051c193e9e2d681e89f3b197432d87389f0b080c8a74f818d9e504a7bfc6e106693dde35386a50b193dd607a81a70d56459c187810b26221b42431c30f10c53da6355938c9ecf16fc2e590d29e770e7c91d4f278e22058a255cf7f1fae0adc78b40598956011c1d640578d5212da000c0590002015a54ec6750ce2315a536ca9d14d903e61d380f91def16cc39c4ef1a6ba1762517c2fb145d1dbe61c876e947b441c0b14a2d947a28b2776d19104c218fc07c411d81c603741bd916b032604748dd42638366098a651c30b20c91dbe65c83391945035e01781c30ede035a773d37117253b9673c84089d9715f42ec4a9395263b2c145827f17d12a4e5498a6096932d2450c934b17952a9e553827f17fd2a4e5498281143d3b2e5d890f119a5312625e89ca894b1a7c26284a491e723cc6248283148d23ce14093cc91e323c447980249d3315f41284e7d8ae24a9a607c1b701e203d46074e79875a010c3ce42d98bf60f320b9c7cd0f921edc3de817305b139b6296871a9ccb16ec2e390d29cbf1ca43284e5b8b8a16e48694e4f81ea0bca725c5bd0b92434a671c0ab0476338c0274e4598ce310c1458a4a9c8307ec6fd4e27817602e47c8445d8d5a117270dc1a71095385e31691b09bff17e49b34dfb8b264a626f2c6df27c51c76356871c832b1ad40ca46f78b6e1bda6a1c3612465135629f84d481b70bdc06d4d3b8a7e47da689c54321f1342e2cb92de992b152c6fd4c899a76325468984bb1a152d4e6448301061231ca105c20b16a5322664482fd196d1016202934c995719246554ce5a19a0f6667283e707b23a0a125c63f0716092c176422f846a08ba64acd3b0992325269dccff1a02130c67d464193aa277c22a89c8846b08d43204d278bee0f32672ce8d07b6403a125c01d222508d61258235048e392a320c6411c9e08c472f4641849233922d3c5a70c811e462cb861e8cfb1e4433e4cf98a06143c6a147f58fea1d92418c74910620e6a673cb1116460bfc5864ce5846e092c77b4ce3a16606f2670d3c100a5336e1848301173133363b18050940314845004cc3898a132c4e14cab8b4e326e2cb85dc992b12fc6834b67807633e25a9cb5916ae130c5a9420b841613142668b66991b40948168471203d30be79e80d4985b0bfc2c74c2b89f23472117ce7d1ece08bc79340c981921192614c11709f24cd2486d153121a449a610c389077d307e067848e8f8b471c3e291c29837117c29c4c198f664d1260bc71d2861304e3a293ac96c71d14261938516c5303e150858920e130360c1818b00ee41c2605c5f708020f32550c1a70616418a0b9c17306352996550828b14c930162908712907b067c60240cda222033441e83e9201d302628f917e980f0d1464a4c0580fe143c8c14b89884a32aa361c8470d8528ee42393c890b337bc73680ab1c4d1efe14a88590f7e49420e9c03f03a528be51d8a2e96fb0d0c1a28ae6965b0d745c44ae5883634ea56fc6730e7606741829263108e4032554c2c71dcd2a769528a9d19a52a865328273185d2a761398c2894db29845498275146d295e0d08556947328e45364a3b94ae0a2c51d46f38de60e6a544c7450d3e130c9c74a6f873e484252fc0f522e1295e52f8c7a948b29148798a6a948b295c18282ff1489295e52b8a4e94d329c453e8a6e949b1a8417f8a4c94cb339c13b8c2094ab0d5c35082ff0e4928be5288a2f14a9297e13b8c0a94bb1cfc9ab4a598ce619d454b4a43833e290a526c747274d290e3a28437272524861398920947709cc6064a2f84ea28ba516ca3b145928f6603828b04ee301251dca4d04ea291a51cca4304ea2aa251ac43f276d27e60cc89f894630d5c39249f793ee28d41458a3093ef27dc5504a3599c609cc61548e391c628d46728273185928d6828912a91c7238c5534a3184ee306a500c46b091d27f66468a6693f30d3c39249f7947a09d453348e3a0a229aa411c0c509110e86007801d0115012e1d0804a8fdb1fb40558e1b049e385a3f6ce5b049e39923efce29015639ba210c6572631105620a8421130610a44ca43bb8fbe0eea3ddc29519151ea63a3837e8f373e741578f448f133c847c282b71fe51cde30490ac8e4b1d1c9ea46c1805242d234dcdff1c8918c681382b71f250ed61da901281f316bc1d34017802e004c00481db01f2012a306c2b11f01182e7d88ec905723dda2a7c339069e0d4456f44d38cc23bc2178c59305e1128e26984a30a9e130c4c344d389a627a22a7c4cd09450c661828c88851b0a3418c84c5097e32b2269c9d70982263a251c9d1098a262a230c7dd0ec6015a210c41d082e260220ac9a5137210544c5413783320d3c51f8e79026d107e0cc834f23d228fa1c9c60920590bb62fb83d085a725a4453834f1249019e03380650325001600280d505a618d442442578e6e1cd412a82570d350b4e00292a8852f1cdc39a8ea527fa4262128c0430755082e5b584c116d105c60388192800b0354397820b183a4e3414b825104fe0a045538a5501aa09fc14081a721022a0c002863b082644dc17f8747183a18fc544841f05da444c3138a4d069a05c43d9839305a62a6425f8a931096)))) (q (q (q (ReplayFast.packedGroup 6 0x3641f38f8f181614bc1c587390bf60f4c00e8ddb08a10a4633392c4800703641f38f8f037e36a41f48f9507c23e340018f9109be4b1460586668007036422c8291000612548c88f8b0acb125c7c9455589c60b62148c3e11f1a0fa47ca8da9037e0f9c7c785ad01b20a442b485650aa915a62b285de85230a442b2c5691e4d0a461f08f8d04023c1412480d5040616b40d9838b052217642b287270bf6163432e86d08acb06fc6d4908d0bc90a460f682011e0a37ec3c788290f5a1e2c3cf83e11f1a0fa47ca8da9037e0f9c7c78e1d015609241018f790b5a06cc1c586430c9a0a441be8f8302ba15942c68f9d0bcb3e5c2b4c4711f25159678282490b260f847c685e50bfe183c7b186ef260e084222cc5ad036603641f08f8d071606fc6d4860300f215ac2b286530caa3c9c7cb858d2276477c2fb85fb1e7a3c1484685df0bb21a340f686430dde380c6fd40039c3a009c2b481ed04023c1472080ab0f161e4c3fb876108b2000c02745698b5a0f9c7c781bf1b520fa47ca83e11f1a15a48a785558bba19342aa85fb0bfe43342b6c1e92242010483d45558c9a16b40d9838b1eee16346ed87390dc61554221852e8ad315a470e40d99c3a0fa47ca84831f22121c7cb865508da0f9c7c783e11f1a03647c5928d07fe16ac7b192dd21660e9c0098f51092a0f3c26784570ff611863d38db281b30fa47ca84830ad23e447c98497007a0edc06c8f05039207b41008f510156118485b45699f260f9c7c783e11f1a166c9658f051f1603661db81fb005a4a546fd407b8caa20aa003c0bb070e00ac01e83b7092e41dc2b6856905b61f743b98763000e036403d8050a0ef02ec015803d092e116483b87faa14b0ffc1d550778ee61d8c06c807f00a13ed632f84df08d13c9e2cc8f969dbf0adc16482cd1d753b1e76382b5058e3e22763ced5055e3b1a733c1d504c1218e35588629caf04541a5813c9bb719348a54dd78ae6468a6e7c3dd2049371e882868e95bb49d42a78b7d15b936d63cf8db3849e4d8a6d3c57d0aea177a6cec54923b535c62ba861a838b16540e24737885e1cda6aec4f507860e6c8f584dc907b10c441e4d398ae215f434a421b814a199c9604171843601b40b84d239a46414469c43e387ca0f8c7464ce98be60f4a5c2c5c10b9a16325c1ce6b1f6e0f6c7da422d9cae08b473348f5836a3cf447a4b7783723abc7cb82b51dc12dce80983e71d11176e2bd85730bb52dc62bf85770bb52dbe2c385790c352db62c285770c35098e0da82629613424459e4a15a4221bdc0ca48ed860a0d4433982d08e5b1aac1774477a5a21e4a0dfcedf1bae06fc121822b257a35720dfcd99037e36cc0f98edf1bae0dec39688ed19d211dc58448ed86ee446c9428dc707c23572396c1bf1b6636640f98b1508ef06fc6d9872d06f64e5c23b85d326f51cb66cc837706f20dec5b98b9919d20b5c10e821b1b4e160c852447786f20dec5c182ff11d90a965ce8bad05fe2f720dfc3771dbe375c23b911b250a35746e383e10e5a2db4136827304ea0dec10e858306f2086c00d82a51b4e090c2f28fc71b1206fc50a829514252db676f8dd708ee4a146ae824306f64e5c76f8dd708ee4a146ae82431b321cb41bc8b99039e2c441bb8ba306f608742c1821b00360a946d382952236371c1f085e5037e08146c4472d9dbe375c23b92851aba090c1bb911b1b8e0f841bd8b7688ef3b7c6eb837706f20dec6ce8ce904562dc45b7847716da485414a8da688ef2e146da837906f62dbc1bb8b711ae211dc6d3829516d911de396837706f20dec94592831b9e376c1b2836308ee1c4c2968b7a970b0dec1bb8b7116e61cb419b833f062e2e146d392830e293b7e1bb837b1dbe1dc46ce8ce9044e2dcc5b8833916d93b7e6da87711b3a3b7c1128f271b113b7e6da877119d24b0c6ed8f271b123b7c9334f2786ee05fc0c392eb06ca0d8c9408f269dbf0ddc1bc837b16da485494f4ce99b32093c6ce4567a04a3b7c239901e8ac72bbc69285111a3d15862178ce8841f159c2b1856120ee083a2b3c1c10bda1e2c2b3879f041d17b62f681c0a37f069c0844c1998321f023ffc4fd10851a2640487fe8d031a24340858c8c7b0dec31e8738a36f16ac1d341278a3a4212091c127024546c620983bea35f197c32d910aa347160c34a519781ee20e28c7d1ff0df1460e37c91bd0f51101e20484070f39460632e865f26a543de09486eb0661211e35490f68d7f211c35f51658b321a32888c38b0b3a44428acc1a724c9048e0918024880f061420384eea2a746fc1bf514b9cb61ce28a4c18509dd451e09491aea2571b8c373858ca22f16a4356858ca22317cc2c650f98af6187a879c483226543c624192c4a1b31aa48854eb19c1a33c62cd91d3040a0432674c749073529c60d08eb094d329a45388cf1084a33a2866c3790d561ce2860c07525a542ce02490b2a17b17142dc858ca16b003c00e808ca0a7414c0f54eaf9d5e0b3415b8ebca16716dc1d54b818d6212da0a0c141076e2e02856c32724453abe75782b91e09403e31a9089201e097284dc57b0ae6177a54ac665053d29665258a5915291f0e08a91c30f86496a84cd3f920a231443398d00905716544155087a10e27344f886751269421e82889cb0ce624aa835d3c721114166009809d03d24222828c67127e1) (ReplayFast.packedGroup 6 0x9bc1368a60872f30541428a36870714e429a830189be123a0fbc5f503ed0ba653384c314c50b664bc828910e90a3e32b81ae84232c545d68285143507de98a821d00da09820f3c3cb0f3906b635484b48257066c27c839a81f317d499c40b7860230c2042c19f27b5014e07a908280a31ad49cd402796ee3cda003c345052a48649239208800701447c980071e0a164c70e800307624bda003c0030762001c70e80270eb61e7c3ee800700060ec41f38f8f07d23e541f08f8d077a08041478f8a804f07b40134051800e07b43b18e1d00060ec4013c0ab0001005e584916c800f000c1d883e71f1e0fa47ca83e11f1a0ef470e8f931f1600f400b85ff00ea0304860936107e2133c7c88497072e1f643a9802707ce3e3c0018e1d1f260ef47c583e11f1a0fa47ca80170bfe01d49b08f91000e3af406083f1076200f424b83970fba1e5422083d3270e3e5c174917d1ea207dc782400788e6001a00bc0171ec5009e32a847108ad005e00183e71f1e0ef47c58e1d007a009c1d880ab00a2000c1d883e71f1e38741de8f8b007a03e47a885ad0156017411b81ad0706009c02981bf1b520fa47ca83e11f1a1d6c3af879f0e9a1d9c00b9363042202dc042824d062a04b40f380450082064c272812a81f302ac01380f880a7000c1d883e71f1e0fa47ca83e11f1a0ef470e8f8b004e02ac01e839908023d8c0298f5101f307d46708db280a70f847c683e91f2a0f9c7c780031c3a02ac1cc8401048605f42d6805300260b62029c3e71f1e000c70e80ab07320ef47c5803d004e0ec407c81051ef207f4029875d0f1a390489e8f0481f30f847c683e91f2a0f9c7c780031c3a02ac1cc84011ec601740d683bd1f160e0c01e8027048615641d88ebd00a21d6c3af879f0e9a1d9c9b180b71c4e021412684df01f24d8409691210a6a14c42c19211140110061de8f8b1f2605ec2ff807501824d842208f910966125c54c8a07050e298a1ccc00307ce3e3c1de8f8b1c3a00f405580271f260ec41f48f9507c23e340f680530eb61d743cf874f0f1a39047828201051f3d446d9828f00ea3d8a174c1bf1b523e5c793908d22890a3e85b8399092e0fc495c8f9081f312047da40d98f421eac147401787c23e34009807503ce3d8c126936280070f847c683e71f1e03647a883c91f160fa47ca800301f216b475e824305d2005c009807505b3079c06a907a802f005c16c43d38bf6138c1e942d980063af406c8f5107c23e341f38f8f07923e2c17485ad03ce0b641c342e9805607b410082031c3a3c147bc803d05d10f261ff90b2802f03647a880031d7a00ac01c8e1d002e07b410082031e0a3de4174c2c119c5005e00b80d91ea201247c583e11f1a0fa47ca80030b5a3af40f2838709be0ba47c8439d8b8a3dda1c3d0c122e60f3a00bc0d91ea2012402283e11f1a0fa47ca83e71f1e000c07c85ad071606fc00b82d9079e0f4c2b985fb2136325439642d987c23e341f48f9507ce3e3c00180d91ea203e475e81bf1b52137c7c882d907fe3e2c174cf9308e6001c70e42d989ca138c2d680c105da112483d855920a61ce4174819281f33af40c5804108060a4496e84df1f163e44224851b0a3e3e4c259849708e62bf403f8a8c81b3000c75e802b07ce3e3c1f48f9507c23e340d580f900de100c14883d10182137c2bd8f631c4e3e44128805d070e3e2c01f80d881f3073416c80f91ec60f847c685ff00ea41f410f40f980ba0f9c7c783e11f1a0b6420083f101f23e2c01f85a5070606ac0018ebd005606fc6d483e91f2a36cc3d287db0eaa0e7405b8e27092a137c333846a85b30f9c7c780f91f16112c1f08f8d01823d8c02e803f070606ac0018ebd00560f9c7c781bf1b520fa47ca864d1b66093c3d287a10eaa1e64713832109be07b40f983cd05b23de4876909a81f306ac0018ebd00560f9c7c783e91f2a0f847c6928d07fe4b747b18039002601741e784df1c4e3e441c380d98eaa1e946d9400387ce3e3c1f08f8d00063d441e480f901b23e2c1ff92dd00260f3a148c06f08060f3a06cc3c91ea20fa47ca83e71f1e06fc6d48f9307c23e3406c80f918160a447c8849721823d8c70e83b7216e11843ee41f783e237ea07cc3e71f1e0fa47ca8f930ab206fc6d483e11f1a137c27184e50a3e3e4407c83ff080607da07ccda9037e3e447c980f91f1600fc24b8447031612cc70e8027076e42dc57587dd00fe3332223cf931f2236a40df80f903ef3e2c24b8193020638747bc8027076e07dc85b931f253903e69ae80f925ba094407f819287933d441f38f8f037e36a41f48f9507c23e3422c84cf09be138c7c88447079242347cb86551f2611c422483f107fe3e2c2d2803f092e4a5c1ce43c987d23e541f08f8d1ea2116426f8f9109c60f9c7c781bf1b5217941f883ff08060f1c1e48f8b0b4a00fc2b2839d0fba1e9c3ca85e90bc23bc40f6859b1bf63c122f4cf51211236cc10f8f628bcb0f9c2248f8e888f193420084468ad315f42ba85d888b311641f08f8d21823d8c2f483e91f2a0364298815d0a5e0f9c7c78c0b035606fc6d482911f220e1c2b487390e020b647cb83f107fe164432a8f8b0b4a00fc7c9856f092e1d441ce456981b2180c39387150b32472222cc3e91f2a0364298815d0a5e180c22c87270d921c5222cc3e11f1a0fa47ca8da9037e)) (q (ReplayFast.packedGroup 6 0x231604285d50aee161430f426b84d60a0447b426b816a245c13588f6914b18ac3148877922e1f6c4ca4819810a17544488819123e02d413f89069033093482e480b8d321a7c8d588868fdf1c9c36840859842021440584db0fde232417b88c68fdf2dc461087ef10c611343ed91689017308404285d111b6136c18288c6810b104c1c4838d101611142e888d510ce236c0cf8745010a2a2440b88d31082490c9c888c89017236426d828b10cd1fbe07a830f22e1074e2d281d28fcf1c9c38a47a189ea4fda26dc0b50f41126624c84da8fcb0e241c587a68943209424c84a1211e136a25cc389071618cc221840887df0fbc25c88c08fc714741fc47c59dbe3b1a3e1c2e503d11dee1c5838d022e045447f914711cd1dae1c5838d12a6451c4c44749825a14d22a8c55113d21d244f645518e861d144f344b993d613e44f143f987160e3496c43f380fe143c74543ef87de141428889da87df22ec27b88b887db0fb428b8511138d0fb64598509117502d605a863511890fae8c991e3101902d63ed896d10ee0e2c1c6896b016a25448a383f2816b0fb44bb88770fb625b44b580b507d625fc1f788a510520fce4b983c312f624541c58e8287df25ac43b801f002204b403f808b1782386c4b743eb816a0fb44bb88770fb625b44b5801f00220e2c36b917f114a022c0cb807f0a320d2c3fb8e9b0eea0f0c3de918d09d225ca05ac3ed12ee21dc3ed896d12d623141c4838b071a0fac4bf80b5032e2294414940f12e625a41e18ffb07224b344b843eb90ee25ac00f8011071614ac28e88a5011625cc076c07f07863a0a05ac4f106e21f6c4b6841b0132150c1c4838b071a1b5c1f588a500fe04541a587c30fee08243ba877b0f7a201c3ab876b236603b405a8973231a09742778727097225c4077893703aa503c465804d12d10fae27883710fb625b420d80990a860e241c6882912e60f0c8d981191016203c3c287e70fde03b41fc83eb0c0642c4222896909660e444b843ed90ee1f6c4b6896b083616242bb838907160e340cf87c509e20fbc4b9914712a20fb42a8897f0e7e0e6c40a90d70fc60fcc3f2897d0fee2294291896f0d1a19c480247f780fe395a3f2c3ed0fb625b43f183f30a9a21dc4b5841b118a0e242e885d312d21124465804d1c791f8e3e284f110ee1f6c4b6896b0836067c2a8897f0e7e0e6c409838d07160fbc4b9914712a2231404c854314ba49843f1897d0fca25c41c885d112d11f9634c91aa8fc70e243fb4551871a0e2c1f78973228e25441b885470f8a13c443b819f0fb625b44b5841b0132150c1bd906f0dbe1484452873909de25bc03f811502f2060c2a8897d0e8a462442f4551a19a1aa449b8971097603bc891855087db1f142788877033e1f6c4b6896b083602643f183ed10ee0e2c0558e3287df1f142788877033e1f6c4b6896b083602641e187e50c061f8c48a83ee8fc71f8c3f387e910324c041fd47e58fb625b44b583c30f8a13c443b819f0a9a106c4628099071625ec672844914020e6c40988150fd2201c3f283fb236623bc836872312a202044bf880d1d3a229412083611ced28063a285d112f925ee00f801101191f1643b896b118a007c008808d0fb625b420d838b0f8a25cc27a83c31d36245604088ee8f8b0e2c1c691470f4a13a42738951114a061436f917b12fe08243e248c592f621dc14188ee9053147c3d247fb8d0e3c623fbc6990d3e47944b847db8c7e0e241c580a5082109b63ed828504da21ba3edc86704e623123ecc6a923551eb61c4838d25991eae1c684c7099612f44f490d913a11e9e31984088f4b048427447a190ee23bc134891482e705cc459479f871603344cc417382e604844e2811f12b60614089917f138e25bc442874b03421b643cf89af084a35744cc479f87120e2c208863f0c661e3e48c827713911dce14589c88df702948334173925647b40b989cd0df60d444b746fb8df645fc4e346fb8b1215dc0b98695139a13a44e2838b09ee3fe437d8ff7268e266237dc73f09ee1b5430192810df63c9442b82c30fa21f4c4b741738b1215dc0b986930ee61b8438b47738aee16240b986930e36272c0118389071a256c15181a302ca059c9408f010206462c25989c713861a7c26187728f1b0b24786477385ea25bc19c81a10e4905ce27489c50b12008c3b989430542350c4ad86d9052a0e340d190d912de15744e182f70672271c35181730fa51dce2c480230d5625bc8b382a30dc248fc38c91dd246e23e49c6827911a11d9e18791848ebf2c44a138b228eb7068c9204755a6ea3cd23a9ca19050a2eaa3a8cabb050a27d23a7c35715b9153e56e854f24fd1d367e88f4505763fca158c2b105923b1a158c2b11d6e0acc75442b185620b2c78746e38e0a1ce2342c19b09f23bd21ddc4cd077519fe796802d1d05009e75780268bdf17bc2f887388ca7404c1f28e88814f019c053460f971628441428b0a8bf73bac75a82b71d8917de889858d0bea41ea2f4c27b04fe2d2a2f2ca6b141a09e451445658d56494a240ca2727162fe2176d20b05da1202271c5732545014602880cf819e4242240c0c104b9079e04f81e688c319fc342858c88b3068c08e810a88af48845538e071d45111e90580c088030d7464e43f1899212ec5b443d39f7211c47e043999dc211e476e4397872e) (ReplayFast.packedGroup 6 0x28d445989c5133222144d7875500fe0f0c1668e488727503c2bb85890d26008c3ec82a115422dc2167c5890aee0b3c35c8393227e1c3c3474393859e0c5c243815d0c2622dc26184c51176229c29381a70abe22ac4608b6d117a19cc1c94613862e184c167476583f64a72309c15d01a60cdc27884db060a1d1c0cc837f0f9a1f3c3d9877d11da1e5c3dc84c3104e1e644f142cf862e0cdc278838b071a1d9417a861301a6057426d82cf061e22fc3bc87cf0efa45743cb8965228e27823bcc7d3277e27a470d89f0859f057426d80d305ea0cdc2788589003215fc34b877b062207a43da88d3116e1ee43bc87b310a60b3a3dcc38b071a45743cb895f228e273a3dac0190afe07a434d87b52412214c46447b5803215fc0f484db066e13c43dc87b50efa1f243e9882710321e5c44b885383f607bc7084827866e13c470d85211176276c3cbc199022e04ea3bdc33713ae22fc4a6869b033248243dc877d027e04ec11d877a8c271d9417a85890aee44fc387868f0f2e459c3098819866e136c3cc89cf13c6251c90487b50f921f4c9df89db0a5222e2309c3170eca44fc337870f0b1215dc347879722ce0bd419b84db10321edc30989d88f6f13c497c87a310a6215c3db87d124124efc4e88529116d2066278894f25f21e8c4a488570a521f449df88a08f471b543a086f88f330e2c1c691470a460d9a3cbd13f0b1215dc387868f004602ea3b2c3170b12008c1c5838d0f321d9415082a3228e1e5c4eb85650d561e8c3b381a70a691e8e24386d08f2f1e8c0d7879710320e247d982c11dad1e5e1c684970f2e3cc41c682c11db11e8e1c687a3104e125c8104827871240123d1c3890f4620641618fb290330e2479547a3871a125c3cb82c31e611e5e1c68fb88ecb0c5c1c4838d0f461e5c34d84870fb20b0c3b247d987120e347cf84971f311e8e18b89d722ce251426d82f71ef11e6618b85890aee05740ab85290a4614b489f868f0cde1e643cb89d913a2273c3b3894509b60bdc97c47998b12008c3b382a08f2f0e241c686050d360b043b2cf7b092e3df234dc389071a3c2c24b8f068c0b0e241c68ec3092e3afa18bc605062e057434d875d8f5a24b234dc3370b12008c00f801107160e34309889f05420a8c6079147125e1a6c2628a4f0e9f0c3c35586d08d37034c492869b022e45c4610893109b6104c3a586848d370c3c1858a4f16e2130ca0789308c270e241c68f91092e3e2a18bc6050bda0c5a308c389071a490c07a89c30216069c44289c709b6130414584c3130a27242e889ca8c0b162401185770e1e06bc347860505420c3c08646058b1215dc1c6868f0fb224b430284971f2118161c48f8a8bdb11b40118011071a17b49af885a8bdb11b42c48577240516960c48738862f44fc49541af890e0212031c0bd062e06bc3d180628b23047c196454f8516136a0d4c1a9005a017c8e5438181ca122a16bc9290fb6244216ac2c9058e3baa132c74f0a9d074e812900b07c23a220d5c5890aee42ec34a40d7869e136a05dc30f05410216011801126bd013e04280bb1302013c04285770afe00441c483b5255a409406b823d20ea3cca06bc38b2016021402783890afe0ed495690250bce15dc2ec864301ae07b405d8e39071a406c8008381061a3ccc1008f5b035616940e990270caa164484f41d38712035c71c80bb03da0214027857f076a4ab481285770bb2190c1c5900b0bce0c3479982011eb609948008589004617b43778613104e1e5c0e982d505ae0a847c945ed809e16242bb868e861b00a41864265809e035c0f680bb1c720e2c80580850aee15fc1c48fbb0bb208143218f33005209941da92ad204a179c11e830d8b2618440e04265810a02ec4c0404f8ade3ccc06b85d3010a1624011804f1f761b3c18684db204e099415085951f260adc499828104ea17b2027c56f1e6618147f1804f1d12312c0ac8090809f38e401480d703da02ec1c49001007a0e2c805823b0156017c04387650eba013a06bce390aee004406b81fb0ff23cca06bc8cf01770e243cc83b51032193c34d80bb10d6035c46182411fc521ae1c487990aee02ec71c801103f61fe49dd40d78716402c1c48799076a2064327869b07c23a246e7902302be024205dc4db10320e243cc81ed0716402c1da864f0d360f847448dcf20460e3480d801f0022022c096815f02b63f8c76d837d01763eec10293bb0b260b1c06b481987121e641da80850896202e3ed905c8bdb07b41c48e39200200f4102820327763d6c01485a50bd91e6600f80230032004404288f110f202340408e888c0f260c22483c310522622302c37d09b515be2bb801120e909961c6901b0716402c4928589004624e41508f93056e0ad414a90271db61dac4a9826509a2121c81142658b12008c2bb80110d2a350c0754085810a07b42bb801104ca02d48b487f904df3bcc0f7906084cb3084042826f04ca0a1c4484265882611142e88893101622343a2826506124c2c52b4265816a21bc132886a864302d448b426f810a0a1413d826f016a2382042c4db010a175440c826b05160c845b690250c122252190c81907620e24042826b050209d4145838107160e3446290250c0a181c800900b203638e41ee803d20461b047998201040a3d6c7dd81ab0b4a0c841be87991fc615bc3878655204d))) (q (q (ReplayFast.packedGroup 6 0x274426489d709b6068c011801f002224b419c895f1a860a84607830f021d0fde02f87ad01760fd437887b707ee22ac29689aa87ef017c05d87ad07ea1bc43ec81310176017c3d683f50de21edc3ec86ef08da1f544d483f7124d1f663db88ab09e2068c29180e5134a268489f81610e7e1b54337811f0df2255c909884c8f6f269425d89988f6b27ac25d89cc8de302ec3d6805f07ea0e2c1c6840b0f6a1bc423684bb0a5e27ac8a387b712c11bc63da80bb08161f6437889cc8fb302ec02f840b0c0a1ed42c485770f721ed405d805f081618141fb893501ca068c0b084db023e0cfc49143f78b12008c1fb82a101ca068c3b343f78d360fdc16484870fb11fae4f5893106a2136a3eac5890aee1ae426189c70f73039404347b7867e136a3dac0bb00be1eb41fa840b0c0a14b43da84bf0986271a3dac38b0176017c3d683f5081618146f2852d09e215843d584bb131627a44ed84550ba21ed41e1880b13711ed61c5838d201115864e589c7138a13044c285d1062f136c0d089c90ac210bc40987e9100e1ed43db89af232a0c5a3dbc7db14d91ed61e189af0fb6246413b88848c0b136c44f834d11350fd61fa8605231622cc25e81a7114e157c432854f117918161fa838b071a181446089cd105212f44f189ab1322115451a89c107864022302c3f50c0a22ac3bcc4db1332181c0d5892706a23fa2303c677124d181620583f507160e343028537228e136c19f88a28c0b102c1c5838d1052466c3bc877b0c0a12e437884bd08aa181c80446f189b60d44495460590521de43bd8b6d0c0a1bc43ed87830f1e22123c1cb6d071a12f43ae898c8ef7271425e89888ef3466c0d28829071a157c21f8b6d0c0a1bc44e289df0ebb18240d58c8c8de30e341e189af137a115433ec609203d18161c5838d09ba1824320900889bb0e241c5838d09b90fd6294852707e9137681b849720610fd6460840b0263136c1a8889e80bf04c41fa805e8263017c06b8131124e01fc43841c580fe2232043c68f227d017e02f87ad0176021c4e884c90e8a270c4ce89d1033604b4278838b071a03b44ec8535228e257c3c0834b24a21b5c0e240ed910e14844e7811709e20e2c41e807f0862217c069913f0e1624b41638754810f0e2c04389d90fc6149c4ce89cf1986261c51a888701da26ca043c8870c0a267403f8e7280bf1eb405d838b00be137404389c30a4e146c4ce89d9139e181430989b3078639dc03f88868c271f6c25c891b110e09dc4ea460586ba24b2043c12d010e15ae2b584da810f11b40118011010e03ac767456b869e24b226ec3f509b60d3c1a988e4893f0e34810449d871211c424b9004887b0e3474384711d1d0fde30282c70d350fd605d840a867b0bdc3db405f8f5a02ec02f83c5081604b41c5838d07ee136c19e83f512b50fde096838b071a12ec26d833d07ea25821e2c12d09e20e2c1c689c313ae27443d5898709b60f1419e895f07eb451c29843c589b61d2c16b89b3010e0f144e781170d0a108c2e889d4878b066c1c5838d228e257c08a8ef5082e2672043c38d08e63f8202fc7ad09e20e2c1c6808700be27444e7819b228e14844af89d90dae494439f834b0f0207163de80d3109a44fc33786f880bf021c05d83f700be04c61c68131092e3a1a098c3891d01017e1c4838b071a102c02f812fa012125c7fd407b87120e2c1c68f39092e3cfa02fc1310712017c24b807b090e3b5a03dc49708da0e24795900505920914016807a80bf11b41c4838d087a121c7ff812f0336150424e849f09ba1cfc1ae835f00be0e347988dcd204200b437881c510561e2c2b587d507ea0f1226ec38d1e624084164802d0b2a19f40e2443d82620e3476c440b87120e3409543f787120e2c1c689db228e14844b089eb069604ae7f084971fb5021e3d680bb010e274426d84d90256223403f89a4810f13743d684db010e0f6e4d982d7910e1f6c139891a810f02ec26e84db0c26021c16b812b07b6220403f899487b71f6c437807f122d0b5e1a782d6810f09cc0438275869e21c2043c087012a1d2c0cd811709e20e241c582751dea104c205888084eb133c09680d3264a44fa095c389071a39d424b8e7a810f1d741fb84c10e960dbc0cd81170a7e099c13a87830eae435c4098d83185204ac02f802b07b6021c3fa843c8ebb0e241c6849b093e3fb2309c9bf0fb62484449461186ae1d2c0cd81171dea0e6c0698815227e20dc33787a28bdb14fc0bb8783104a202424c44dd899e04b43d680bb09e214d41c989d1134a136c1e183f709b316242bb85850afe0d4c48043f787120e2c1c68feb092e3fba1c9c11707120e340cd8393133a26a426086871302123c26d80d30e96249c1a791b11de90e4e26d84170786066c08b874b0736204c40383930fd20c5a1c9c74b03360e344eb8687091e034c77a834f0eb90c5e26e84d90e46125c1fb409b87860dd48ec862d01361fac689880909361362167c3c321e902ee3d683170bda16240118577059e02144e18393139602ec34a861305420c3c30846138c0a1a6c16687d881771c3c2f682cf0726272c4e18589004602ec3ec874f054102ee38885ed059e0e4c4e589c3062e02144cc858900460e2c3aa82cd0586181405d858e872717b416789c3062e02141c586b91986130c4c289c70726421c388918b0fc6) (ReplayFast.packedGroup 6 0x48a213bc05f00f602142bb85850c4609d4015898b0f56271c02f807b010a1c44296840b1176136426d427580be01ec042802b092a000c25d84c104ea128c4c2827706421c44169840a86430a4c8b389390a6a133c3b58295124909de2bb85850a5a188a13ac05f098612ec03d8085005613c42bb8585071a09dc30d8711081609d4302852d064109d603d805f010a15dc2c282770c361c44205875d04ea136a1bad18709b50c86837856084ef017c261807b010a00ac2c485770b0a15fc2e8864f0fca224c54582770102240a13bc389071a3a7c24b8e9284d70d5c26d412f86de0dd405a891c81b718a431589b90fb6247204bc19b07b501ee015805f134a130c26089a9130217442eb89a7119e0a2443e402b80be00aca07807b16da0214190807b00be00aca078b6d010a26ac001829310fa269c452873d01b6268436a80970a8213c409789990a5222ac0cb81171a761282097c07b00be00aca078b6d010a26ac001829310fa269c452873d01b6268436a854109e211b425f853707ee181c8b38779127a0cdc351915f2219036e04b854107160e348a3851b1052255c4cc88ab06e2045436b84bf032e26a48b392011279025e04c809710ed02161c4838d07b204bc1f0877b1d0d01ee02f802b281e1f8c2938a3500f6036c0428889110204f61e1812e81b7017c1c680db136a126c4d740858a4e462c24a838d00fe0fd4459870f0109036e02f80030716184c1e189c5087a1c3c385840b0eaa0abc497407b84d6269a015c05f000601ec4c084bd0056149c4cc402b8526260426284f104ee14a428d88ab135226844d59167276e24f4209887d01de0dcc36a8117032e00ac4ca87db0972245c4d3862b012e1cf42f6402b832e1a8c07783730daa045c25e854101320e4469d87850eae1f3c42a88050fe61dd42538e1707fa02f432c89170e3e02d41ab93bf0f461e5c864813d0056036a13bc981035f12f44cc407b835e017c03d8885097a21e20d7c05f00f606bc00185270a3609da320c9c10c1226f2097c38907160e3409743d987120e3480f8497200509de1c58b6d07b233942a0829310f222442258895111213143ed86090e7a1b54449886f22ce0dd431588730d4620844168646835f0e241c584b910f2220425e8391110a146c44483c31ff501ee02f8495071201ec0d78787072612f49db87830fb612e4378867d16da125c13b85290c82273430490028de3462c29386f08f0726bc29488ae8cfb112c3ed867d0a5209de45e8277113919f65b6838d139a19f44e443938726229c4c1918b09721e0c4c8478780be1d761c4807f0eba1dee24b8e808ebb0e34743449b88aa3a1a0d7c4cf0a361f8c41486f1035e12f44d787db09721e3a0d7c07f035d01ee02f84f107160e3403d84cf228e146c3f188290de201fc24d81af8ed626144c8834b035d126e03f8197013215041c4838d097a0e444ad89cd1d2a358408a87f709364692378c8a7097a22ca03dc05f092a000c2c48577071a1bc41fa8749078601ec3ae877b130a229c8c5815d0eff1a5442d477b87120e2c25e83911166057477182b512551d761c4838b08da0e4c1c88ffa8e9322e4294877a8de30e2403f8613078626241c88e8086430dbc1ba83208c270e241c5838d1d22125c74b456b822e0f0c6b18d1287ef26a44f8838b16da27b46728609087e13741e189be80bf1eb402f43db884618a44184393930a14a4453405f87160e3402f89c3072627441ed88b71052462c4e7899d07ee12e44d983c3201211c40d5901087ef462c4ec899d071a27545b6875c87b7017c4e1856b110e267403f81ae810b021442d41af871a10f47398e87035e11cc723439380be270c19ec4c9098e275c4c382a989b603b62e885d713aa0a1c469405f8b1215dc02f833701da0aa44eb833d072622dc0ae8086872727444ec873b07160e343a4914712be267408a883d110d0cf64ec873b066e13c4294851b116e26744e786d5022e221c0cb807f231e19cc49642a980be03b44ec833709e20aa44e885290a3622dc4ce89cf0c26045c4d983c321ea203c3bf925b110d0aa6001805f01da136c0d089d9066e0a4c1c6892d0f32273c154866f055a0ae4247926302ba1f3c45b877d18510aa64e789d925f2459c17b894481db0cdc278838b071a1c3c388852d0a4e148424788b713a2273c4ce80d30336045c1ec8ef501771d2c26d405f8176275c02f89d90a4e03b43a289d080bf02ec02f88b70dde275c2c48577125a1a3c1ae86731fd103b602f88b70a4e2744076899c8177017c45b800309e21ae426d80bb13b2149c29089d1139e0e4c1ed40bb852624b405d9167128902ee3a0835707160e3414a82f712be4efc8a387cf0f96273c3be88370daa1e5c15c86f880bf000c27886f10a52148c4ec89d1133a273c49684db07160d4416b89b3082e0f0c53882a91e3d000e2c4857701761eb402f83f7116e1bc400187b900061bc41c6833d01ca123a19ec9d9090e19bc4968523139e068c3b384db128a0d4419e40038de2000c4ec84db06a224b2001c4db133a1e1c0018829139e0f0c4d987db097241523c3c38b1fb9000e4e186f113b213c42c480230aee0e2c1c689d10a5e068416b91470f0e26cc369841722aa1a54151800308791bc61c5852d1bca270c4ce89cf09b61bc416b89b307863f72378c5892316)) (q (ReplayFast.packedGroup 6 0xc1c6801f114e22cc2eb84890916021444b866f01a6227c460813109b60e2c1c681a1164e0c0c3e692f90f6622e416891470526228c8b382951141007e02f84bb003e09ac26d834f126a0214495401f80f2000c1c680bb091219bc24580d3027a024400c801f0022225404583f3135504f627c819b0e7e4fca05dc0790122066c02f84c1097615344c287b50ba2272439b89988123021402f84bb098226142eb88d10ba2221414489c8810b000c3fd40798336021405d8078810b017c25d854d00060e2c1c68489138a451c1fc84e712b61ed43f7830f09b624ac92f894280f3017c25d800300f20fe434389c480f319bc02f84c1000616242bb838b071a1a5424580d300f2451c27484e7027a4c4408986d30a22459c4c8893512ce253c2eb829501de1a8c46e831b05f24fb43e040798336017c260898913c624bc0488b210dfa01e43018085134104f6069866f07160e348a384e909ce4c4408986d322ce4cd43ba877d0f7a215437c893512ce485c4a7405f8032000c1c5838d116e017c4e18489091619bc069892d010e27440cd813d0d0e2764288873f06ba4fcc4e7914712be4c443c09167052a251209ec019116e017c4e1808713a2066c1c68003091624b406984890b1215dc4eb868f09461d141fc89cf022e13e40488ef506b223ea048c3892361021e001913680bf000c19e805e80f703ac001838d1dba11cc80e401980f6021c001917f00320aa413a4019800645fc04387a5025a162401185770b0a04f400c89c702e60244260815922ce26143cf82a30ba20d8430e4019800615dc008838d097612f44ed8931131611542eb88d50ff20064187886322d202d418190691fa5006646a8003003215fc1c681e903563d1c7b081f11c8506ae1c691311eb207c471b413d800645fc0d187a5071a1d9c04884bb13b6115476c847b20390246001917f010e04b42c480230aee00444e38173128613044c285d711a202441b0895b054624ac3fc88f9052a06ec34d4091810e000c8bf89c7098226142e880871332000c3d289c522fe271c3da84f7062d01ee043807b07260c8404880ed938e2214a07877309b502461908003097e44dc4f4408780060e341c0407b800609dc02fd13713a1000e3d6813d010e03b4001805f13161eac4e3809102be14b43f5840a80bf017c09e87ad010e128c07684bb0982261426d81ab00f6104c3f284148357249418185d3119901ee27884db0e9606841cd881f0fa22494538926305a614b44c8405f8f5a021c076805f098226342a7887880bf04f44f3805f027a021c4f38451027a1eb404384a30622262c49880ed0006007c00889a50856071404583f500f6136a043c13d035e000c0d587ad01da279c13689e9097e271c00f8011010e022a136c5d700bf017c46a41af83561eb407680030976130c0d789c913da175c49988d9003e004444889a7011610c4296837513dd06be2a781af0bae017c43341c587120e347e184971f9906be09e87ad038a03b20d5c003003e004404581ab02b6052c0aa81af09b5071644684c3112506be8b09267021a063c0c585d520d609b20d5c13d0f5a03b40d589c70ba20c820d5c13d0f5a03b425d84bf0ba227a209ec1ab281e000c0d584b90f5a03b400f8011011604b44148749035e260409e8982835f000c16b81c5035d0b5e00f801105ad06be3d681af01d907163d680ed097a06ac25c8003003e0044045812d10521d2409e87828357007c0018011011606ac0e287ad01da000c2c48577071a056c294918b0d1a0e4442d898483570f140e281ab0f5a03b400185890aee007c008838d011604b40ad852923161a345b6885b1392273430484dd078628d43c143c5838a1eb40768003003e004404585291052278425f89c487270e444c784bf13090e462628c48838b000c00f8011038a0b5e294808a838b000c00f801101161eb407681c5035604b4414874905ae12f409e839285af27242a78884838b06ac3d680ed0006007c008808b02b620a48c5919b087e07144e485d709b60a1c46841c596da0e342b38641027a278c30489de8357000c2c48577071a02440ad852923161dfc4cc40918122000a076c4db000601e4278892d035627443a580ed04ee275c1828087116e0e4420f81c513b1021e2c4857702b614b404340ed83562744496800309e2162401180ed05ae0a844a283d906720d3c4af8d43116d0b5e35c8003061e1aac2b283f50da222dc38783c481db274449684f10b12008c1c5838d13b20d4416b89b307b225148b382a3228e273c1fa88b70a6603b4308841d130d0fd60ad81550ecd0f6616b89b301da0bdc4c3841d14e106ae001838d07b202440ad85290356216c4e143d98006007c008918b01150e461a88673060a1d1c1c5838d0332107c8c18113022e1b4c27789ce80c7196403143218976130c4e54277938613244eb427593861eac4c341c5822e14844e7407b85ee2522001c56f0005017e14384da80570c4408640038006017c015807b010a09d40e289c7097e27a413b870b0e221274205849f056624c213bc29322ce25241c5838d0a5e451c4b082951261071602f807b010a00ac1c68277091e03940e287110f3214d20e2c02b04ea0e3413b848f00be24c407288bb00f6000c20582af0566071472c427784ee017c03d80850e1602145b685890ba2) (ReplayFast.packedGroup 6 0x36611480d926c50fce2c085790bbd02c62d681b30b3242347ce85fd05110006058800087df16bc77b4095812a007a1f6c3051476498a001c00308b10fae00185f687b3000c23043c5800648321cec00307390f060018b84876b000c89543a18006445a091c0030245046e001811a8737000c725439580063d9a1c9c0031cb50e460018f76823b000c08e438d800639921c5c00321790e2600191f28703000c606437580060e521b9c003105d0dc6001935086cf000c9a7435d800646ea1a5c00324590cf600190c28643000c889431b800648f218bc00324090bb6001885c85b3000c8b742d780064532169c00310c10b46001881c859f000c87742b18006434a154c00320e10a5e0018624804b000c012428980061632143c287044a398a143cefb0452394a138c2711e9d09de06083871a4e40ca13ac003211a17f43404271847608f4753426da10a0d9a0c3c1870b4906be2ba81ae810b11e4042426b8a020b3a134c3370561098e36f8c0484af29f453441ab84ae06aa125c74b14ad083e31a8e66841b01a485641e78c6e079a0e2c003049a00748b541b183363bd20d7c57d09a506ae2fc8296834b0c144fc413b8a2a33e2098c33916f9012e051804a822b1d1ca14405d8d9e1a3a01fc01d007e21a400e827311d500fe133826910e9008607b8056803b04c400e803f022a00842128173111d00fe098803f036606d4875888f10ea0a04434403f826249740d981b521d600fc02e8978807f007409d8131034a0a2c18a802102e6235c01f8099033e06c40d981b524ba096c39786270e5206140c5820d129620443a5836f0fa629c43e784f10fe20ff41fd838f078212dc27689d313ba1a8c07784d4834b04c414581b7036606d492e90eb04b61ca47388962804300840d981b521d626ea00ec01d026205cc4f2888b051625d20b9c1b3036a43aa09dc131036606d4875813a827b1324943413b8276223c142897882770a1c16c4115803a04c4010813b022a222a09dc01d0262008421d8427136d0456211887e807f24144bc833b12c50086052863f04c5007609881b3036a43ac01f801d22fe06c42958b6f216a23d200ec131036600741768131036606d412d817d0042157204ac6891085017614180d4804304c492e81b3241606d4875825b012a05f4397820d007e01740c2872903160082011c6a30045008627881b7036a0cd484089931152255443d893b0896150c08a81970042266c1de84b6804306dc0da833512aa0dc44cb858b0042125407791250f0a13bc4078843133d01762ae83a10362149c5b788f4807f06d40d9813104b649740be90eb036204ec1d0855d007e149c02e403f826206cc0da90eb24ba096c0be813b0aba0e840d8803f0a3a01765b78c2e807f15e409881b3036a43ac92e858b049604ec1d08021036211a402e8f3d19ca00fc47e405d8af2161c30f403f8a7e15e409881b3241606d4875925d0e52096c0c2817d0b16092c0db83350276157427883a10e5e08340c580950c4e160420984b521ca04f40b98455007e0f0c49f887f12b222b41b980ef032e04548478842807f06c40d981b50cfe3a5c7b88f3f1eba40bc114805d03de00fc1074173874222c44418941135a01fc0cb80ef0ad504f64ae88b513a626c436c83c307d504ee8bf81b1036a14ac5b790b5185d04c646f891304fe21b2097c6df0e2d03b60d2852902c5036e3a2939081af283450384c3141102ee3258f9c816b45445b0409b99fa327c6818cfb000e320a048cc3f195e31cc6588cb9000e324a043c0870769022e00186e50dd242f2043c0871c620ecc71a4087876e0ee47fe408588e2407203dc47908de408203cc34b1899017e0cd850f086201fc379401f8d46007a027d02d20220f847474023803e1a243ff401f88aa4bd200cc4170f4100461a883050fa5000e02787ad00060e3400c801f00f244dc45d80110912122c042866f01a624c44f5835d00460fbc4ed805f0efa21543d184da80bf045c09d81971119008e00f800300f244dc02f89e7002202144f58019117624c41ae838d0916034c244866f0b12008c1c5914712c20a8c8b38949052a49443e087b3268a0be42e988d480bf007c0018079226e004404289eb126204bc00c88bb00be15042c4802307160e3406d873d00f6451c273896105461b4c8b389490d461efa03dc01f000601e489b8011010a27ac39e80db003222ec498835d071a1224337812f00be15041f789db022e1b548868855109a1f1c24c88208023004400c8023003e000c89b89c700f6021c4f5407b803e000c89b89c7003222ec011801107f2276c27f807a810f0fb403d4079803e01e4043893080f3017c03c84bf003e022c048805f00f21a7c00f801900060e3424480870cde22ec25185d50aa2136c0cc834f060a1afc3d4409180f2007c00c80030b1215dc1c680910912122c043868f01a622ec46a83f9017602d448e809b04e2279a04dc5890aee1a3c00f800307f2276c2518389077e007c00c88bb111a065c08b805f082611044d289b90a06026a05dc9db060e06641a787a90f9e1df43cb85031349024602f84bf003e022e076839280f3007c04389e8803f017c00c80030b1215dc1c6854d0976130c00f89cb094622fc244848b01a6293c34783f913c2035c08b838909b61d2c8d88684803f017c26084bb0032))))) (q (q (q (q (ReplayFast.packedGroup 6 0x152c02e809321d204ec09b927d0b42072c08c800b15ea0f3c0998134826f151c2a4809321d201742a2849b025a34ac5ec854b026e437c6f0823d02dd04ee2a38549012643a402e8545093604b46958bd909e21cac2a5871309de34dc0dd813721be378437a8de309a237a2049c05d09e21cac049871309d213bc09d81c7037712440c4c59b23a504ee02e872b09e2024c38984ef09d206040c481c70276058c8e9857525e504ee2cd91008127152427881810312024c09d92a126664ad40b1413b89e2024c08c805d0a8a151c24d812d1a562f6409d8137826e06ec1ea8da11b2608dc6c041bb9bc209240b7413b89e2024c08c805d0a8a151c24d812d1a562f642a590df1bc205bc123813b09a236f46d68159056a35da09dcdbb1b56056415a8d74826f35a46a98d67046213446ab409380ba15142a3849b025a34ac5ec854b027613a457a868b012649f42d090750266002c00683cf266604d66b284d11acd024e2a2812d093604ec27486871a6a01745ec85470a9604d404983d521be3cf209ac12d0936151457a813b00ba2f642429333256204cc09a8d52826704cc26e41359ab23542049c5450a8e126c0968d2b02de15142a3849b025a34ac02e8de117b2092457a81170e5613c4274871919820c143a38137056a024c2688daa823306040c4927d0b42058a02ec545093604b45ec84ed0232167409a81bb03ba32941a0805d0b06188c3868db680bb15144d1805d03a2322a0eec72b0312350c96b833480bb16740c7873105de0bcc2d682d900b907462a28bd9194a0d0414a926f1b4906ee09a81190a8a126c09689a317b213b4395818f03121cc409d84e915ea1a0c38682d906b2369419885ad194a0bcc3dd41358232151c2a592e70a8a126c0968d2b17b213b439581910a9206248748661026a4bac98887e102de06ec5af820f03a213a457a870d06b2127419992371ab507462768191041e03942788181031213bc0e8911f246e059a09ac5470a9243a40ee81190a8e152c9738545093604b45ec84e915ea1c341ac8d6f026a36ea0eec1190cc213c40c0818902ca136c87f416f9b1e13446c841198a8e13c42a4811909d213bc0b781c721d2039424641c781ca134a0b7c18103124a0497581628233151424d812d09da0464660854506060c145af85d31a6904662a2849b025a151c695872b09e21c5c08c833717b213b40c884f902de071c1b08cc1194a136436c87c90f7a468418e8c27041245ea0e3c49b0a8a04b42a48d2909f203bc64585471a561cac2788717023213b430c86170a964b9c4d18bd915ea07745af81c70376363c6c284d1061e36446608d3525fe1d1c267849d026d07760c8818f0e62083c18592e1196607741b182ef20b60a2227cc545093604b42a38d2b0e5613c438b8119066e13b427c8cc08233045c08c8af506c2329227cc4f9033a2a0227cc36f0a8a152c68c8bd90a7613643e7817701322a0226cc5450f5234d413c85d316bd12762a2807d150104b62a3849b025a127426c84f91c1a362a27cc4f909e62f5c0dd8b5c89f32f4c0dd8b5a89b7063c0c086cf0215136627685d5094f15142a58257094d04b6096818f22c1127662d84f318b104b609684ed093613c424e813b09d22bc426d8af909f22b8c18284d889f304b424d84ed157e2b8c27c834d09b113e60d08af1093613c424e813b09d2136c57c869f09861c9226dc72b0e6242e492985d1066e0bd4571850115d104b6276849b0e62151c09684db09f22c0c24e813b17ae32fc1a984ff1a5e494c2e882f519de1406260864489ff151c261869f034a316a276c49b0a8e13b427f84f90a0113be24d85450a8e13bc6958d3709fa347a276c4ed25f6039424d84ff0a0a2f4c69082811975141624d854709e614066968bd7050232fa27fc5451a6633042a2828117b113be277850909e634c2277cd2509ee3472276c49b157e2bdc1408ae289d3126c2a2854709d234dc695850515e913a626d8afb09ee2bca26ec2431af1136e27c85111a61024e24d85450a8e0d8c26c82b51b5a0c7c6cf823101262f6226cc49b0a8a151c56b44d59bd20b346c844d3899e35ec6b582b71ad9133e5828daf056a365209dc49b0a8e04ec267850b1855133e57984f315dd12862c185750c3d127624d85450a8e152c68b8d1909f22bb209ac49b0a8a151c6958af509a204d46de449b893637241eb849d0a8a152c25044b98b2e4b52250c44d1b95126e974849a893b12842a58547093a0f346e444a78a8a152c2248dca894312841ee8dd88943193c253449d89421274253c3d71b95127624e85f31b91128e00492b28943193c24e449f8caa195c6e892ff1b51127624d8dd907ba372224dc5470a96437c6ec83e91abd04ee2a2854702762bfc57a84fb160d04ee2a28547262604ec68f421b8c7e152c1bd821a89330c841e244958d464bd2245c50d14e107262cd81c888ef027c051834a88df04a437592e5066210740b5914688d31aa4368446188762d8a205c5050815117e22d84b283a316740e844598b321a52023c0471c7d10f62e585bf0511108e341845f0911107e08d8162883b01d42ff821e882f306490c42b99e520ae4781441581460092205c11722c64ed49df43fd8dee103485943f9847602ac01484771c81072610281c887ef1664242865f0d9e1a4a1fac48524f5) (ReplayFast.packedGroup 6 0x90c73942e9830a05f40b242398b12159411c908902fa062c2bc863526b24ef40464239847215aa06bc0d704fe09ec5a38b4b09862d1206bc5e501ae09e4174458182aa052c0c042398af215942c482390b2e16b404785af04a616022d7c635007e45ec1f580f9023e08da2c6c85b152501160348045215d16262c4856b847215ac1208f348b1312e411c85808af308e42bc856a8aef165c2fa858c8adf175419e80168ad73c7411cc23d047215ac7f3404580d2083c0a68045048d15ae2b2803f0ad617d42c486350ade03e42cb85af211206142bb45af8b2e03e431a85f5007e16b41448237023e023a2d2ccad04fe29ca2d1c1a30fad0b367d882cd1d91163630e837b04aa16b42c645438a863fca2c6c5d90b170e440e14589897215aa2c3c411089915fe0598df08aef08dc14485a9059e188a2b2c577048215fc2b28f348b0b4aa42ea869c8aff15942bf92370b033c741138ef88aff15942bb8579847e39422bbcf1d0acb15bc11e82391fce08e491b85648adf08e411d8e728ad7089411c8f648a9f19242a74567858a3ca22b2c2251ec9099e608827f04ce28ca2b0d0f90bb11546033808c8a9f00fc2de8597046e0a222a5c11b0301151e061802485330a6410c802489d74f0c5c38b8b05fe293a091c12309d514de8f285048a67151c5228437150a14dc17f85328a931cbc328402f8b2a00bc9764297852e12ca02ec05d149d151e4fe8a45190e0bfca1945459e82410415b8f9a8a870b34768453f859a3fd229dc2590541018e81d8f9b1ee63fc403190348a6f294c2128c808a672e2452d452b86ee022c0c7405d80ba13342628c6c856b17ec16682b51f451416a0e8bcd178a130c5e445018da21a9415044ff8b2e4a2227cc6b920a21324284904689df1a7c3a391a905fe1ff441f86c489db0de407a818089d30c4452f42b98f8a0ae475643c7878e1b9c8a4841089bb084c09291c520f5136e28d855c821703dc08544d9808a01040c044d589064bba05fc0bf02860602269c07103010cce0948333066203044859146899f1a34267865b0cba1346326818e899f3b2c346404796762cbc52782ff166500a60148046816300a405843ef80520fba05dc029017509d60148274894f00a454a40a78052029a24fc0290bdd1276014875a893700a437140038052000a0b8c02902e11246014863c819300a4064448d8052410a1f8c02926910f560148ef0823b00a408e43af805241aa033c02900cd0cf60148666863b00a47ce430d8052414a179c029219902fe01480be85b700a49ae42cf8052429a149c0291a1509660148664849300a4920424780520cf211bc02923a908c60148258841f00a482541f1805220ca0eec0292259071e01490ec838700a416741bb805242320d8c0292129064e01490be832300a483f418f80521ce20c0c029032505be0d19138827700a4333937e826f0e443684019969e2d345948b57167e00645aa41338052011c1d540b586ae29c202ecc550986314a02ac4c11a8100a66e98d4f25fa00a405a805500ba37540c78181149e04240999317032104d608b8684826701542a28549099212fc63640b58a92151402a92fd094e00a4527866f026a04cc0c7816f0322458409d8137016a080c59c84c3166d02d602a8d8b0b2a02d46cd4137826604dc19b854900aa00a4527818f0cde05bc0c8916100ba37540c0810925e2034c35d81330a9607348b683bf082606c40fd82308363015402e85450a92151c6358c6d15b2045c0d8413ba5fa04d402a85490276165405a81c3037607ec59b41c38406366a0ddc05525fa129c0148545149e130c337805d1baa1cac2a3931d00aa151459c81330a92152c0dd91090c9e0efc8b68136837704cc2d68136832301542a2854918ca130c63040298d720154367813b005205bc6ee8595093e19e441d879503f6070a0b7cddd225e01746ea84711ae64bc46e841358a8a152c1d883b7077206ec2248dde816b00a40f8925680ab063c0c092fd016a374c09a81dd00aa362c0c781810212071c6a78dd1007a00a40b782370fb905be24b820f25fa1cd40c8816f05b6366c2d182dd040607949979214846f1d8c3b2405580aa36a20eec2371b16091c0ee8ddc848f0ec40dd8dc483bb37140c781810212353c2ca81dd002601746ea90a325ee357a11bc20f00ba375498292fa841f063c0c08109041e166497e86cf00aa01746ea848721f636a2107cddd1b6e0b2409dc1331b1504d602e8dd508a64c6c978813482674bf40e492fa80ab063c0c08055055e043c0c781811b1602d60e4810880ab4c0c149805525f6083c05a813303123612099c0b50392362a05ac2b700ba37549828ddc80ab083c6d88d6f00aa04ec0e48d8680ab35bc1078db100ba37542438dbf03921b3c6c392771b8235342c9823d005207ec0e080b50f26080c3b08d97007601541d883b7037636e205ac5450a9204cc05a83f116d508c66c884971b19083e17a92fc83bb15242a581d18b560eba0e5c23d03f60c320e3c1c71ba504ee09d8dc3055e36ba0e3c3b71a9d06ee2a4854b236d05be24b90b682770adc1648da4826f07d40fd8d7c826b151c2a484d321d213546bb41338a8a152405a8b64825b131469f41198342130c34f83ec81272a3c2848a9e80bb126c2a2812d18ba15142a3849b025a34ac5ec84f10a92)) (q (ReplayFast.packedGroup 6 0xd2c9db80871912095c35f40d1805e193c9db803f047616f42cb85f5051202e41bd8649067a4b34113803724760c7412c85d325d6081c04381d5047e186c64480d0847f0394192848881a300bc01b92eb041a193c35f8533095500de11d802f0c92165c01f8227048617542dd803722f643ac0c280a11f4e007419a91ac806f08ec1218227005e08fc086837b0c9200fc2cb85bb0bea0a2419e825904e203442ea9199041a16ec2ea837b0c92193c2cb83bf006e07141e2827b00921594193424384760dec01786490b2e00fc11385ef04ce45ec875818b014216b48a78fa705ce090c39645ef8dca08ea193c5f7240d099e2fa82670e0e1892133c37b0b2e195416d915a81730dec324864f0b2e3f2c052920701723bb211dc20d005e4aa42c2826704764bac35d83268adf03941b64327805e089c97585bd041a19243278597007e0c9c322423b841a00bc2b7877104763f1c93445e98b2e188a2b7ceb1041a191495485bd0b0a099c01786490c9e165c01f8227064f17d491a83270512004c6ce83ad010d0cd619a836484f716ec324859707d615bc844420d805e089c10692a90c924d64994810d04e2195a106c02f0c92089c373822721561754017864f044e06fc13392370b7a1924086830b010e441c3038153232e19ba017c20d005e2122138c18b0c2a0982121c5c50b721b340e1852b06c908361218227005e4aa413885ef0c6a4d64994837b233e0434106917a84f3196413d8279148d09c612185ef04e200bc9548635044e4d6499485e90c2a195e9e881088bd318d49ac93290dc501c603893aa87eb011c13d8a4484e3090c113802f2552195c42885e91caa197435e82710b32453ca0780d7021a37dc0fe83f52122011a2f4c5e90bc9197601792a90c26422232bc6350de1090e706802f848617bc01783110cad090e113802f215600aa017c65d005e090c22b81a7000a19e401f82270dd20814101826111e6062c04e80a102120d2c54986750aba3e041384243800a19e401786e9040a080c130817d03160274050865d08ae090c017803f1caa0424264834b1525197633c80050dd2080c130809d031605f432e82268dd31ba43798851005e115c33c820703aa0a0c47946f3844e001433c86f1a6b24ca408646e9800a19e4083c59b0402041a33cc02f0d39195e2cd8656805f19e401785d3000a089c373d35926521b9608682030dc7467c844402f805e19e62f785c91f8e195e8e9810c863f12a40c7427f8c020a22017c2271e8600bc32b85d314821754133867904fd00be1138f430ba60014942822724e60c7c18a80692652195c52085d504ce07b413f84cd011e057c1b0868f005d1b6636c8206841b08340e3463d983614d221ec6e90dca10f219ac63d0bee0b8419a468f8b320c74347402f856a00ba36cc5ad0619089679782251ed5181e95886068daf0c7419e848e8ac3165c2b046d384aa081a359c72f0da119ee37286e90781033e06790968c5716ac5c045f786ee063c11ec1930c5508e630083a0817318f46ce402f8bee08e48248f4b1f4200bc05c8df8847308f47868f4d04723d2232bc5c922010a3e39386b2847302e432b867b106a0a3a0b8c23902e11a16342818e8d7f41cc7a046bb8ee208ee11d82251b1108ee6bf823b1aa9187624f861c864f17f419346b38c021812358c0c70a751a5637587b08177167405d86948d371674271861c8d170c74914468982b20432342c3ef075a1ab416c46458c8a089411d8e60864f0c9c10e4681867a449233fc2e1093d09fea04827f27c919f665c8c3f0ce632da33cc4cd1df919be01483ac83c713640f1424d8e12063a00ec635049a00741bd86678c2e186438386658c0a063a191c72706460bba32ed329021101061bd825d20f601040ee41e9808207a232dc34b02111966599827f13fd195631a824d003a0dec1c8818e80bf026402f41dd83ba07a2323c2e5031d191695b8ef88c8302bc0598deb044a37b231ec5f10c571b9414446279b3a1ac414445fb8d420bec60942b58bf60ad4a108f4c8c4b0c9c1b2461b949209fc61f44f7a40e45b2049c09309e613dc54b4613831605f408746118dd20a221dac37b07de43920b6c3b502d911f6019932285070bec182828288f711f423d902a8c0f0d8c1b6853b1efd17b600285ec8c0b1acc35782888503437414045f79dd208f475a428188624f62121ce150502090a2f7d3a3141516266ce913a889f113c85091368af307dc12e456b8bea0a22227d17320ae113c143428394a20a0c63d43258e220db2121c28314cd08fe1928071262908e6192818084531c1c0c74227847e08a411c822721c6090a11fc2290472089c871856a845308e48cc82278452089c2bc4229847e08e42cf9075001648d41138229047e08e42cf9075001648d41138588847f089c11f85ef0485090663982fb196d08fe1138241047e3a342f7c2390b3e41d400582010bde43ac84485f5262a06142a745ef8472167c10085ef25d646b431d82608bdf081411c45eda5aa09722e5c39b0e3116fe31186db0511089e11c803325024c8c113422b893e126c31142299ce608a47b242278456089c1208f6e820f09840be818b020d08ae7b2822b1fcd16be0608ce48b13089c11f8e608af3090c2b5c24126e515962da87c285cf07346cc825905ce127c14442439fce) (ReplayFast.packedGroup 6 0x1148bd919c8bdb07e42f0810d227a186c2d6915b0a92014c08781a30a662cf47d380870a6e2a8c5a9885083f3043489e81f90a6516d624685ef171507e623d938901aa07e42da80490bda193c1df45ed8b6a07e42f681df255117b60fc91ef0b6a16b4029810f03462a8c086913d0ada011c1eb80c10b1e0842023c04710a107e60fc847b8ba24e220fcd3890b6a46747d385ad00a6043c0be85c703f218d42d681b307d60b9c35791a683f3440c2da85ad00a6043c0be810d233a18d483d80450b8e3e9c0d181b3227a00742f683bd08824844060847b0b1e07e43aa45ed9cbe18942f68ce504211896322836c8b6b043489e861a84eb09d42da45338a661cac0fe85328c37189430d8e008e7b0b6c1444083810602044f947398d520eb22b6c5ad0ad91cde2fc85fd03751cd637b83be8e63484425890830906450425b44f789ee1bda164c2c91f551cb610a82a28b6b1b240e1831d08b112c68488b3d096212cc2da90828e5707e470542cd859a3c42392c0c705450dd61ba84088c63301c663433986720d4465343ef87de0eb22a1cc390ede315a1f3c2c915510f8e2a18f20864b0c9442743df88662b92192c3e320520f9c745424384860f7c19242358c623cca116c23504591bce16482af1f2d11c679b82b31e090ae67f484711fc109a613482b887df43f41f7417b830605ea35ec15302920602147c72f051d031e06386bc853f4e2484492a8845f160c1e640cb8196031c117829e86030c042494425884a1bca1efce8507be401a212d0dd1506109468d471f85660b2478441dd85e607721afc35f06a6313238cc0c3183d18f631e848e8bb7176c3c846fd86f21aac24f466586f2199237cd12510b51bd68b9911b0df51bce5408d19084e34ca378d0c121ee088a374c6fb08991aee03a80248d6315c487c46418b0635c2133c46d04cd084600e82108a7b2f7c5ec8b8f157e1ddc5d2417b82f60582022d29100890a660da829887d700fc1f5411d83460472121c41304850916122853c820f041c3204369869a0da2122c34d048918de0c686b08847148421143c5a4ba0f120b9c173073506be2c181ae85a700fc16941f383e61aea1e3c637078d137604e84dc870b186430b803f051106a61c281a887771d141dd43af86f60eba33cc1a3147914565d88b19050a287a273c6790a2a2bfa0f0d09703c2242a23fc2c705923b3223dcbdd17b2130c5ea439996e640921cbc39708f60e621cbd023204e11fc76d427f807e09fa175c397168628141398b2a84c7098c290848509cd00de01b81b305d5090e121832481fb19242d680fc86331cec8c1424184820bdc18c46e7860a0bec63a46e5876e3eca361c33d09691afe35083ec8d7b032c0c041f383e6366235dcd9903ea352a096c12d1a890ece1d98fb6824b006c0928de68a331a7c0d245158a2a14646a340d9849e0362329c74122a51006329902280f301e461b41318262100234ac5830bfa08740c746058c0a442a13fc2d704fd19e62a68b010cf1015626384cd00a91a3629c84e1091d026e04d8c508cf3158c284850b15f519765d58bcd060a2e3232ccbcd17560bfc5cd46578cea3f0216cc61905b20ac46ce46278c4e063a32ac673099a1b0c008464586f2035c3284467972e119c5c5464186d21d645de46258c3638140fa8eee81ab007406a461b83de07ec0fc8e128c0f141429b86058e4e189a2f7c307091a2eea039c073079d17b688d9425227514ce71481fb1e2d12ae18e9278864f0c9c2558bc909962fea255c4c709922f32246c3030612293a233c3571569113e394871887eb1d1c3a08c0286d30d441a78ace84731c9c11c4335866a0da45fd84bf17dd0da61b484bb17e50cd65f5833517cd0f961f38e7287af336c5dd82fd17410ece1d98fb287734954233869486d3132419ac4c317c90c9e5e18beb099a2f9a192d015221e3a2a141c58b22b509ee0838ad306aa2b6a13cc34715a5099e233885a848b0cec1a98ad084870f941eb8e82847f0c7434641cf969a073c611423b8d5a17da119c077023604941b4422f86ee0602023cb3b008d08b6117822d0466091477f42279c320ee47b641cf839e31fa07ec3790512181412c80fc844b3f9c73983e11fb902de17285f6808f011c5278309016d08762d486b6841b416410e4107869a0d641ad8ae681af185c30c82b10cc902e63839038805f0bbc01b872f18f9007600e884901ae007401785970172080c18885ec8173035c00e802f044e02e408385d7041a113c10092eb235a096a106c5d701ae45cc00e802f0b2e089c9ca9101089644dc82b8224820f035c05c91fb003a089c0028457020e41ec04e91ad265223cc1418e4c81af007460e40b9805e007425c40378c0a0bba00ec02f0c92165c01f8227047600dc05c85d50ba216ec10680d722f643ac0c2818b01423e9c00e82e705de1c9c993420d8c9209c41898105245e007408e836c81af00bc11d837b0c9200fc2cb80b90b7617d4144831d04b2089c2e885d5006e4baca0780d120b242b46ce80d704f20fd425540d18c0a469a05cc02f044e00dc975823b041a02e41338644817300bc01b92eb0476083432785d3017243ac143820303aa39343208a44817316f42e9802f006e4bac11d837b041a19243278597007e17d414480b92476034410182710af2422424682130142))) (q (q (ReplayFast.packedGroup 6 0x104229fd1450c350b263a682c91e290b065168a2f11c50aee16082bb05863b52155c2ab0c150c7e241831e818f031c14e42d58a7e0b54a118eb48cff0de433f453f9da614fc79146fd85020f8a219cccb0865025661b8c471862025462240e9a16610341954093812603a2373cf53092e3d5214bc0c5052d1b961bb829c8d870b7c949466b891219ac23546bb94ca28e216fd17305bd1a9e77680a1014a0ea216fc2df216615c49d041f590b639120f7c1f503de3822335c823092513f64fb88e3099229b212dc1c504b503a65488aa509fa2a6a070c0e101d204ca219c66b1a2210cc2178a76884b0b7c37b441988c6216a20ac1a70cb50c7e19e831e85730ae47f143dfa2e6430437d432ba322424494942dfa2e642cc1698e9904b50a06212828107bd09961f58161830a05f40b04187838a41ea098c2df05c20cac0c3818080f301e456e8265026101e6132807915b90f7e1ef8a8708324f6204fc09f082919ae665905f19e5103e207809f19d119a672783128cbf132c25e8d4887a74cf41e946458c560422159c2b30f1118ae0a88147030117be88a83be863f43cc270831f010913ee6688c15192e4fdc664447988f23f9215bcf1d1f060adc7f444f5a42a1a5c334923e865706041958724810b0cf4894407b80f6021223acc6309ea316203dc07b08ea01ec81344f389f6316c2798c5c88f33f8c23c8fe88ac7068c2f74085a046021481544e789ce158a312c7270e5e189a27dc50709f631ba302c697054203c408445ef82d24474987412d825a32222f6c48f02d609a2159c71f0f350abe2f682af05661e32157cfa3055e3d322f6cff51f0e0adc79140cb81960a82096c055025911d623a901a87cf33a4298824287c70f8c1f38f4505963aca2dac0e5213915462da875e829705342a840a782aa052c05342ad8bda0ab418282f7191d16962d28bc28bdb0ab463b82fb19a9179e00993148bc3289403f8ac8858b388c0558e68855b293c62182ff18690aae15582c5055a3aea155ced505563e222eec2b10e29162664882f719b904ce01481810266027c012457f9d621622057ce2d015e15fa197c01d065d1626103802e848309042c445cb998a1b9c62044d380da134a2c4c589149d16a6214842d1449162661982ff187d161e5c78bdd060a2eb2033c067215d14ce06183f0875b0e9c1d4857b2591028e8db83ad0026028c674879c891b00fc2e543fd81aa19421f9c01d202d0fa61cd871287af1a9c39c43d3880606021bac79d06ea028c1d643c5a1ee14ba041c083156201f450141cb8bce072a1c5ce3901563a221b9c01d14310c1e55d807f142d09d615982cb1d7108ee01f8223047644ea131d29b0b1108de7df8fbd07d239aa10cc3d31f75082e315828907421b0a0fcc31d22c907963728e2483c318d41e241dd860e2d0459a830516b106b673c91b6834b0f5c673402f805e440c30981a7021e13b40798fa7053d0656a079388831b44ec11b911a82ff1b7c13140fd84320daa017c02f271100de0da8274805f00dc9368613007e00bc32481e5008d00be3098047006e03f40868613007e1744881817f0c9a00bc0d180e3021e0e240c6807506520ff2017c10d005e00dc309820f01fa174400e8b1f163627ec5558b13162a1304a03417fa1624aa207ec03f01ee43540d6846902fe1cdc32f838a806f4e2401b8613008f45ec9544037a7120434309802f041e00dc023915b0c9e16a42d591e506e5011e01b810d0c26083c89e802f008e419407e820b1caa2c8c5888b1b15561a7c0d28b0a81fb00bc0ca9211003a2c7c5918b1313f613346fa83c901f9011e01b810d0c26083c89e802f03ba03dc0fc8413008e2c7c5918b11162629345864037836a16ec2e383f306f203d40f085f50c920a2412c803683c307840868613041e00bc24684410182007458f8b2316362c5426181d2891b00bc1b943f383c20434309820f005e07743278373803a0dca0eec10d227a00bc02383f3163e2c8c5888b0d163627ec209819d03b9083e0da803100d24a14154820e87e700bc0238373963e2c8c58d89fb098637d20f0c5c7021a184c01790d502fe068c8fe83f306e6065450a9097019e4244335872d03c10dce1b98441018200745918b11161a30b458a43f38b8e16ec0da85f50c920a2419e860486e703dc0fcc549096e2cf414f41f3877a161a0eec2ff151103f60e98b14805f00bc0fc81f3021a44f430d81b30b5a014c087817d03ba165c65585dd03ca45ec2b686fd01f907962fa83f283bb4e24086913d0c3616b4029810f02fa06cc01785c503ba45ec0f291670d561b44988866106e614aa0eec0d503f200bc086913d0c3616b4029810f02fa17140f981b30ca2077405880490da21a9489d83fd882211220eecfa703ba459c3f7808b26210fce2e285b9073a09d436843298b5619ba183c48d196e0c1c61f402f83f207cc086913d0bc214cc30d85ad00a6043c0be802f0c9a0fcc00e8505212e1ad48488a15031e4344194917a87e707e42f0802f0c9a043489e861b0b5a014c087817d034617bc8a7859922b614cc6d3909b22062cf47d3856d0026005411080470a0a0c9c29b87310e4e0a845bc402f821a07e42f0913d0c3616b4029810f02fa456c29983f3213615242f6802f0186007428283270a6e285407383fd00921aec8bd45ef9546) (ReplayFast.packedGroup 6 0x27d437781a7020e2aec56484310915135e1de92dc89a3408c9ff9024893319340dd84aa88ef16ac1de90a488eb19c4390928685c3063c17084a688df293c25e858884a7174c2ea812d803a17aa02ac12d1912015432f404584a6011210fc1b50552088410f81c50939119e2fa81b50c66189c22d923527fa004c3ce841108821a1222dc40d0df611043534435803a10aa217d107034e00a422181a722f20ea2215c75115550f9e047922508a10f9620884f30de104e60cb807f02710f161e283e5177d0f761ee900a87cb2f2c2178bc8878b0f14214842b17f10f165ec843517b50efe26b8bb88277143c09d434386860d3c5d143b5895216cc33186b686e305140c8434798ce31a43048c588683350c1e241ef8e521c520bac1ef02e90cce3aa81fb04510c0e2b492788603479419a42ff8a620f9c19242e585ca142c2848ace85f332b464182ff1a010b965fe851715910b761a383410c3e2aaa16bc30305f22e6215bc6a707bd09ee083827a84ff09fc55e834f17550a86938808684ff0d341ac8ae084f709ec233407389ca01ca136d25504d904ee5fa85db17b1005e05b8017027600fc2e8838d0e2a1c4c13f85d5255e057418982e1049a171c16b829b06c509fe2ea813b002e02dc01f838d0e26120c38a80df01ce174418983790b8e0dc412686af05ca12642c24017802e15bc09d41df852201cc3eb4017802e17542e8813b0e320c4c16e80e703c24aa20e4c5f70a65005e0e480b70ba2005c24485d504fd005e0e4813b016e17541df85d10b8e16ec01f84830626152472f86690cda1bdc00b81df0512079c1a541c98276111422080e501be072415b830b02d60a7415084890afa160c2ba83330a690ade95784450ba20c4c17082b70a6a122487483bd24210ade84984d08393175415b84890276037c07285d106260de432683bd067a48440e4846a856f04ec07285d5088a14d40e4d0f700f2072400e82b70c1d04ee05b813b0ba21754247827f8b8e16ec2a48651216218bc48587350cd104ee09d85d1007e1754326838d0626499c8cf818f05ca0a7a09dc493088a09fc29a9197027618d413891608277068c24784410c9a499c36b813a84ff02dc2e88493091e1114209803f0602148c27083b506f618d48cf90890c8e09fa1dac0b7011e4aa4185836d08de01e400e82250a7904ee09d939d08d50ce619c863087070f947f3427f8c9a171c2dd84450926123c36b83830a6a0a2413f845b0d2909fe2dd85c70a2614d4346827e845338ec71983e11be5082e00e88e883e71c2c31e40b7816e175c2f480b70452167410185c303e6082c8d7869284171a6c2ce803f0d060d9c2b5847483e717a4114859d076a00fc05b85e9045207cc1df869b04061bfc341836704161a721afc59d07690b8e06a8e670d3908a60f985e9016e00fc2f783bf0b86173c15882e30dca1c441148a930dd212a403d4229816e0c2c2f786e50e220b8c2e785e90c36499c11442e3816e07cc2e785c3077e17bc2f4803f05c61b943888489061603941b1837704520e84254849e84f70d7c13d41f38bd217bc2a3859d03e60ed437f85e90d961ba20f9c5ef1c36151c2f786830b3a17a401f86b10c7611dc888919f03e51ba606a869d06f6063a2a3c547062202da2a3c5ef0bd218f489b869d218e151a372c5e907d5186e06a8a930d3a01ec1bd808488ef00fc250844d08ee186a114c6b1094218ec35b82288bdf18842f4c5d5016d14ee372853a89ef0074955447b803a3b020a5c08f0062052a05bc47b016d07a68bd81e904b90ed6250869285c718f4249420b876a098205bc6e90bde02dc01f86490b76035c18940b78dd20efc01f8313016e17a42fa90eb0b0902de32485bb0b2e082c05b84f68417165c0e682e30dd6366410546eb839a36642fa849f05ca15b2374c64f271118f638883ea86830d641a08aae8007062c001449187b20e4424845138c7a14e2286c075070d141e2838c6518e2144c62e45078a0e31642848c5e8a0f141c2868c6883a307441df4547877a1ba206bc37901ad0e861d08c16857748e415d435b86b62ea20dbc1b70a8d15ae0da856a8467004c11944ef898a13ba346c6df0d190a0e655828284731cbc11c46958bf21a52173c1b705cd0cce3758332817f00c405f44cf8b32133a32ac3050ca91bf62e182888de72ef49c08c0089030aec34b8f00884f120472e8a25084e2f8233fc2610af20614893461f86862c3a08dc11b02cd0d6e1a6834106b6327230dc367218e07ca030cbad00c22f6a2f6cabb15960a2c4fa45db8a062b222b3c5f5121a4702279c3df21ee1bd223fc0d508eb097434e4471944a2fe41458bb687d74e2422383eb25d6128423a830b0d2e0adc379847088eb4bac2508f010d2e165c23a4347955a2c2c1a38b3087d7176c35884a1233e11fc2cf83eb0d3911fe223904f08fe09a40b5858c88ff111c3108e1b094213cc8cc847f04d2123c24985ed0e321484537846a89e7413c75885ec88ff113437e44758c76187c358803f05ce19fc1034279848a30dc13c8b8a825f14740974447803a3b9a20ec44708390b36279847518c90b2e83d869c85934c3c34b80f509390afe0bd8838857b317c620833f18750aee16482bb057a159c75642bd857e0af475b42c9859a11fc78d82cb1d550b0e164874d057e0b0c790460b877a)) (q (ReplayFast.packedGroup 6 0x6fc01f8597003216f408a81b10c4a17d42ea8059040d01762cb80190baa06fc324803f0b7a17cc144833d063a193c08a86230c4e05a4211906f011e0174129801d00f610045e9405d8b2e17cc31181bf0c9200fc00c85bd05120cf432785d5022a189c0b4906f063a035c2e98711267a153c15d805d04f200742758fac82d3028c20792e681af05a401f8649003216f406b85d5037e193c2cb81150c464c840d885f30bea1ad41ba93b719e2175412b86b50ba61754809850501f60a1c07a85b5011d05a61858019805e02dc00c41158be216fa07dd3b700a903a66fa8372803306fc3278597007e045431180e902ee1c1c14186df0e4e1b6c38285ab0ab60064870913d21ce021c2498169001603ec17f8cea8033193c2cb81150c4606fc07487050ab60b44370900f007e0a0c2d583930e4e1b7c043816d251e1e9c12b8175003105b600e8a190a6e37d208ac1bf093e426c366802e81d3165c01f81b105b60e742ef40bd9f4e179c2b640b3803a0cbc10584cd16fd00ee0dc8189037e193c04385ab0c92165c01f83b1016617d42b5833d063a096401d81150d4e03a4312816d0a1900ee53c801d010e0ec491b832b04de3d6c963823520363e4c71c90271d1206f405e803b0b2a1e2c0d487af2016108418a82228167193c00e808707620b7c02c8f5b2026089c12780b3141d06e632782ab14f2404c0dc80b3816638e2155ccf1233106e60df86490b2e021c2d583b103720aac16f822700b23d6c12782e480b30b7c32485970b56109419591910d86080c02c84a905ce0bba172c01d141d0aae2b5833d0dae0c7412c802710b6292a0fdc01d03f61b0213ac20521cd019e082810300cd092e15582750c1a3b32122c60b0f3905ae380816a81f703ec20c423794fe10dc68f4163807e003400a92b5083d01c699c807102c504c693591330db61c4a065c1310195077e00e832682ef166437f86170c9205ae18e873c824701541a5919e822b482c7e541138886422a083c10302f503f62e9869c8153080c2b240579c4208a41db8ffb07c23a02010d0bb0891005e4fa853d1596005c5668abb050a174c555401780ae2b0c0108ac90a7a2b2ca078abd0996005c71c405793ea2aec0bb8531159a27d455d8273156610d400b85d50b7a2af408981a722b24edc2ae8abf011e4ab428d82770451005e00b8ac5015203f48cf910700ae2b240d384ed156e1a8c70d8acf13ea2aec0ce8107159a2ad41f684c5022a2af2083c0fd0246043202bc0fd021a005c02b8ac481fb005c56280fd020e2b2402bc4e500ae2b34091c3110869041e07e80a9156a005c56289f51c362b3c0918abd009a2aac18881071599048e07e8105022b157c2f640fd81522ad401786132206045456481a71c3603f42768acf0abe2adc55f808f1596188430485d7159a19cc17d8fd9090e08da08ac02f002e2b1408a84e500ae175c5664115957a144c260811481fb2af48818613005e02a455a80d51132069c70d831709da048c5669137090e1fbc36886a50ba606241e08481249a18841e580fd0c01048e0548e1b159e2ad400b8ac513ea041e2628adf1575015e2618114802f02a407b8107157a14f4565812308be4b3402b926b002e05aa02bc107157a048c908853d1596015c08685d50625048e55a80f702460424933810d0a7a2b2c0838abd05ea03dc1d180d511322afc2708acf05b20ef41fe4123820e2af429e8acb024605ae2ea802e824702a455a8107157a0e7c5608057159a14f4565940f15921d1407b8abb02460dec399837906ee2acc9158ab7157209143169143158d048e55d810505ea02a455a8107157a14f4565940f159213cc07b83a30e3a22640338abf02460e1456783690915048e08280e7074a0e7c0b58017090a121c88580cd0e4e048c0ef416b802e121c1924057820e2af405480f713ea015c0b586a921b2211c1c78acf24562b04563824b15964cfc3f48813249e2b2489b8483237d092e08385d11579041e4fa804d1556041c5668abb0ba605de1458aca820f02a44fa8ab5157606741828113034e386c26d8acf020e2b1c2ae86730daa13c418c4113959213cc2668114815317b45618021159227d4a078abd009a2aac1728ac313ea0084564940f157a0134555839502262adc56180211592503c4fa8abd009a2aac55d824b159e0e540d38ac5097a02a48314113958a27d40108ac9281e2af455d8273156613bc3538ac1088648ea054c54113ea06741b7802115920bd4188830b159a2adc55a874701de19d4054900d108a200c0bb8495003e044c2298127158d0e564fa8abd1586008456493650622023c56684cb0715092e4fa8abb033a2b0c0108ac9281e2af4125936506220c2c5668ab7156a132c35f424b84960b962e98acc84972b0c0108ac9281e2af456284bd157627d456f8ab48043153427989f5033e153408a84c90976131c5668ac5157a008407b8847071e2b0404c816b159e0b9452e86290ba22b2a0b5d0d90d52035444c839505e6063c55a816b156e0ddc55d8ab9048a0d8c14a8da2822b10ac29e8acb1576092c40b88410e9627d41398ab30ba6045456642b186f6063c16782b103b2403a08acabb022a2adc9c686990a461b1229ec6430bd914c62e984348a470c1455a4513957a10dc4fa450b8bae00ba279cac909cb2afc21889f489c3) (ReplayFast.packedGroup 6 0x6fc2994315837e12aa0fcc1bf03f10c3e0df8580826706fc099430d837e0fba182c1bf0d010bfe0df8328806f06fc01b42fb837e1af2177c1bf0d2902ee0df80ba847f06fc11f424d837e0932173c1bf0dad0b960df866e85bf06fc34741e3837e078a16dc1bf0b150b660df84d885a706fc2674029837e00a2058c1bf01610b460df84a6859b06fc24d40c9837e032215ec1bf07e10aee0df83d4856706fc18e42ab837e0c32152c1bf05b50a4e0df829284b306fc12c41f1837e07c20e1c1bf038506ee0df81ba832306fc0c8418f837e063a0c0c1bf030109560df825501610a6e6d3916483272c445388b1e82c7459c18781630e9e4c44086416382c60c3c355803f0d6614ac1524163a2ce0a6c0b18863061e00fc2cc85ad05560a242fc8192855706fc2d6861103750a6614c91ce8327440c8e74163a2ce1d3c330819306ca0d8c151930f0e1e058a0c9c6ab0e9e218c2d691670cc200fc2cc828901ea0c3c19181930dd1058e0d18162854b4e247b4869c847b459c18786ab226e3dd40d387670da20a6c243845884230a145154175837e05d20e6c7270479018603081bf003a286c1528b9d039a0bd406a821107e600fc2ea85d3040609c45df8bdd04c21a84050809d14862f6420a8b8f17a612ac33a84cb204d0a96108830b039b08441f982ab040e07540e680610baa174c00c801d14362efc5ce8bdd054a1a845218bd926ca044c5ea8bd1098a45dc8d442b1837e068c2a542ab99e20842143c1a7062d018600e80608507006485840b58a2202d20b5c1bf0b7a006401f81f102d504c638986df026109fe00c862083670ffc1d641ab837e06cc332827f031d05c60df81ab04c205c213fc391062509e60df85970d92170424f83d90c3909be2b1932a84db3f8c12fcfdb076e38aa127c27f171a30fc1a98ad4848f32ec66b860919a508be6568b51050a29ca111c3790d6a07c20b5c22f0b9205ac1114235803a1d4c589423380de027c1e840bf837e02fa0a5c1bf029508be00c848c845706fc12340a38b56028a113c1ed0a7d06d60da8576835b16ac0d64223807e177201bc599006d07ee19c82bc83ef006432841df8a3644da09cc6d50631045e04c8117078604e43ba87e9100e0fec391880c823700fc0d1811a838f433c96e40838106005c9b589fa837b173c37e41b9896a12cc2d983aa8363007428a41a988da1be20c6cd0919da18246864179807a0edc0fd4175838e00ba0b6c305172502f605e857882cb45ec12f85bd03d50236018808c82530a3c8d34067837e019a091c1a3249904561ad8115024504960d1910702c9048e6268b97067630f208ac6ef25760d241aa8c368117022c08686cd022a00fc06a852a822b022c015938881170374071808b0622040c24e81c52551022e091911f03460ddc08f80e301f6022c072803f0c26419486a80e90772056401782330cf604548b9822f0249048e0d18377023e038c07d806d042613b408ac02f1d621b6207dc03f0711022e832808a81d3047c27a832c8117057407280e301ba047c1bb81a3007e022c04f85a301d20d041988591146a1ca419483e4811700fc08f815d011603a407d408b811603a419840fb823e00fc1a08331233610f422540e98fc21402065c259019503861c18fde81af216c2478d0080c7118c899917880bb0dec30b8619007e192c15886250d4e45cc90582b708b61bd40ec8129031a0d841c287110cc609b202cc1bf067900ee5398ceb086233fa00cc01900b2080c32786490b2e00ec2fa81f70c46107402e855b21021c440bc854e80bb00ec2fa85970c46193c00c85bd007e0164101864903ee0c6c0df856b063a096419e80630baa119c12b80d70ace4b6c244805c81af00642ea803b0bea165c31181bf0c9e16f401f8059040619240fb831b08ce095c2b5833d228e0c7412c8063040a174c10990890cfe028409192db207a151424482cc807700642ea803b00b2080c87580630c9e128c150832e8077018c00c80d70b7a174c2ea81bf0c9e19242cb803f01c204540d886b7067a0c742448253007603a2070c0630032016410280d70b7a174c2ea81bf0c9e19242cb822b0d6e096418e93210e2200740708df5055e2842070c0fb014f386c282406380320164102820301ae16f42e985d5037e193c3248597007e0b640b68063067a05d4144856b05a617cc24f83b5095a1e9c04380a7276e095c1438a1916ea4064139867c814f128c053808e80c74b340df803f0b2e00642de81a90512127c25785f10be60164101856b05a605b432482d9040a035c2e985d50c9e05d49db92cf007e123c34b80e10a6a451c203836b04ae007415980b300c503860a8814701c106a6324803f003216f40df82d9264105b6327855b0c9200fc00c85bd037e0b6402c820501ae174c2ea859702da0cf4144856b0be6127c1da84ad0f4e095c0ba81a9003a0c9c80941a9810e124c0a58243050e2efa0bac6490ba61a2a0b6c649007e00642de81bf05b2174c0b6868b091105b6327855b0c9200fc00c85bd037e0b642e985d50b2e08fc03d81df0032175401d85a480bb094c80940598c9e4edc00c8cf101ae00642de85d30baa06fc32786490b2e00fc02e81150362016435b81ad0b061e9c12b801d0c0e404a02cc01900ba035c2e985d50c9e01643d38257010e007432c8fb680b3)))) (q (q (q (ReplayFast.packedGroup 6 0x1ca07818301ea008c081802f065200a4285803f01c60aa4079818b01ca462c310802b09ea164478081150086056c23c8e448087008c081918b01ea068c003940f0c420394014818b01e600fc07182a90a1600bc0c18329005613d42c88115045a13ac7d2402b845601d41098115044a348c7f4402980460394003940f231618843488dd722fe022c51a8c0902b605741e68115044a0182011c023032a001a011c0070b9e00ac8c5802306d2371a011c023000e20e407b80f115423ac4a0781a30052157428f815f04d214a423281f48053068c3028267035e2a4a011c007107203dc07881830056503c33c817b01da147ca0984650b19007e23d80d501fa07e442d4007a2fe14a428f80630a52010c003808b0259001e04d80432316001c0ae80230052007a011c0230a52001c071809b0086147c8c581a3007e184c0879065071203cc150830d03ca02ec0298091089502ee15684cb08dd0246359836b0821008e2948007028e057404d80432316068c69c82e5003f045412f40078136010c294918b021a20e407982a10046112c00382530d9e0a6a003c1a30a52147c04880430136216c00f8007231602ec0af833d04bd02ee883918b06ca479a011c0bb22b220e407980f5233e043404d8043034614a428f80912316007c15080d70d22031c13f885b1c420d1c0a081ff0045035e8ba88388177456441c80f30a3e462c015830d07be09f204dc0d70256068c05d809b0a52147c04881a88177462c06b808b0256150c18880e9276e08f404d8043034614a428f8091007e0374071815b02ba051c08180290656071404f829103c6048c37381cf01760ae2095c0e901ae462c0458043034614a428f8091021a043c0ae80f30a860c3409540e9a316035c11e808b000e147c2788c851a0a328407482f718a503a6686833f0daa29d40ce874119da0dfc32987cf031a1f1c8ac91b319ed035e04d8043000e147c29484f12316068c84c80e9194603d40ee88390656035c06e80e3038a12fc612827314e903a684c824101ae12fc6868a7518a634140ce83510271035e5278d0f14f634541a8819d0e820dfc8de87a28137001c28f852909e2462c6818cfb14e633f40ce86d50136340406b82f921320d4c62840d7994608ba04dc0070a5229cc0ce918b1a06022c11e8c9f1906497c6284043834614a428f80912316010c074810d10720bd407a80d70116026c0d4c6cf10b5035e0748043034614a428f8091000e462c348885b01ae340c67d8a7315be3142074c04303460374071815d01d2040c19581c5065d03a6294918b20ca03a404585431fc503a684c869104823f5a021c04301d24644014857e81d3010c0ae800704da03a41be8fba81d3021c0ad851f2316068c081829306560a4404ac1d300c1010e0d185290a3e0244003918b021a20e48cf80f30542185402186cf10b60bac84480228087441c8cf810d05a6216c8138023075e0d241398a588047112c9058a6c803f20e407982a101e2441c28f85292316068c19c82e5080a0c342b8857d011608fc0d48a92800f462c294851f008602548cb810d05ea20e407a801f03460244011808b0d9e216c0038c42804703cc15082d310b6335466b90270ce6310a00fccad195e32e46588c73003e008c35187fd192620fc0458439196d02568cd81a30086051c29481b906aa0bfc087906501d2014c0fd8fbb055a172c327809483f709047dd40e98346462c0a381b906aa0bfc309803f08960d9c0d1918b0a3e010c0a3852903720d5417f809120ca043c0ae828d1f7609b47108247012a172c04581fa812b0574136815b0a3e13c40e98c0b218218dc0748f93054e0252146ccad195e32e46588ca9196a115430490448373037407181a302060cac0e2815b0086147c8c593b705220a4c0e983f28053068c01f810301ba038c0a3831d013e00a41d4409189aa467c0644063834606e403140438a3e010c04880f7096e4b348cb86ad21e502461b982f50a3e14a48c581a3051a0dbc045823d06220dd40c580c9018e02441b88007097a337c5318cd918f22d1464c8677009a0d1414a841708e6387a003ccd7199e334464b800718ed0dd69db84130116147c29484f12316068c01f883906560374071815b02ba4bbc0e28291013e048c27d8375017702ec08a822486eb045415c40438a3e14a48c581a306ea0a34045830d01e6010c19543758a3e06e607b803f034620e419580dd01c6051c021809f026606e42be90f280c703dc25984b70d5a018a1b9c10d0a520d5414693b7231608f4045851f007e068c071815b02ba485407d8013061a47340c5805308960d9c009830d06de0a341b5858f044a08a42a183b706e20a9c7c54371988a12f4621436f997632a425e8cbc86d7302c1e5836b05661a94368436b8dda0f040ba43678c820d9c27f841080a715fc2d685d300a50da6294918b0d210bae17585d314d90d560d190d483ef00140fb435386a20c621a4c01d16f50cf619e834d06aa31a219ecbed06a22e42165c0cd00c106fe06a82ca832f005c0cc8197142d05960df8164867706fc2694177837e05da19cc1bf085d0b860df82e0819706fc0654331837e1262196c1bf06e10cae0df8644865306fc36c40c7837e031a0e4c1bf03910c8e0df8666810b06fc042431f837e0c7a18ec1bf0c550c6e0df83d2862f) (ReplayFast.packedGroup 6 0x1f7c78b802d267637ea022c5d303b613aa019c6430476074c0224025804a2a8c01940459c424eec71c81cb201500ce01290af00ca01a40b2803300d201ac2e48019007e0a3c2ea85d31f0a16f40e481288067174c00240258ba617242ea8f850b7a00940a6815b22fe00c42e985c90baa3e1400c803f00660e240ad806b00da0182012c143029a00c401f8025008a033c0808132808b1b0c0229292804b05340a182d9007e4844012863505550096018921103d64d6414b8024812300642de8599019a0014159913a80e3069c224405d8006023a02acbb3176e2eec50b8461177100ce07280548057002400980fa8007000c015868701ca00cc06b402b8066000c01f80d527120c541c9802a8067000c011803f0066006413c40338006008c386870b006644d400c80e506bd00ce00180230b3a1bfc01f8177016e0aea013c1030239008e06a81a3004e008c0a4800300660acc381818f00a206040ac919e80a30c4418580f7043900ce01386890047000c01180270b42068c01f844f23c201440a1805d0066083c276907b065100ce0a180e301ba068c03281c500660d7202ec0030046009c8f08051089e05ac07180dd01ca0c4404d8303038a1612028c0230249009e0118003004e49f433c4027804619e406a80270006039418883148097068c19d821e804f038c011800301ca02446a180270e06012c79e802b0da63a92025c02700061c0c072804b0e5e00aa025c027028a000c38180e30046039404881a3007e469c0c781ed0652166431a8639064212442b4804789d6018a013c0e30046068c01f811b00260e22011c0030a5a1c3c38080470096009c02e802b0a5a000c397805102c6469c8f8866100464c42028c14701c6000c3f08d430e5e000c38081a3007e081c1948dff00a20e04118405d804e051c071800301ba011c387852d0e02068c01f8311020e47c40c08233038a027c03883150662169a025c1a324fa02ea023d0a9004f009c086402b83760c52013c0030a5a0c4406a83148007000c023802b004e057434e801903de1f9c0b54027804e0432019ccb3065100ae001869d007e011c00c83e88007009c023802b0066000c31a804b02de037407181e1030e075c88d811b00320172025c0bf000700cc0158027008e00fc0259337018e000c12e40c7804e00ac019804b0e36446c086805d82b20b2a019c02b0065012e25c80d5004e011c01f8579000741ec0eb800280671b84996402b80960a0c0258051081a00ac013918b0502017401980710d621284975859f04c901c66728060806700cc95a928108fa07140f7907a80bb0b0c22340518a4a4d0c8b982768097011c015804b00a217542eb83ea80a3011c015804b007e1c5436d86dd0379012e8c59119089201740b98714805746e4013d18b0056012c0388361004e031c064920700a21c24140844701aa0b84707405180a200ac33c40c980a200ac33c80c7004e01c4015918b0a4a14b40ab844d04361632063c69d004f00640388361009600ac023918b018e1c9c397854905c2080c2ea84492416009c27b40c780e2011c01f80d5049a0fa2038c05100560afa028c0c906c2014402392b506160a72028c051017e012c015918b003a1a7422380a5084e455a028c0c902be054c1b080bf00960144015804723160bec18580f7018e00740df844700e2446c15a85831bca19ac19a40c981e202fc015871b1cda14940aa80f9061e03dc064858c81f3062c015883881e303c402880bf009600ac8c5871107d60f9c21983e3088d03c605f802b01e20ba438b86e101f206fa078c0bf009600ac8c583610e0e035417080b707ce10cc7078446817f0064023803f07d20e6c984404b840a011a021c04b056100ae05f804700561c6c0f787e702d6010a074c25d241611342d7404381ba038c0818042805702fc023803f02ba0fa40a780dd01c600ac19640bf808e02f618880b7017300642b040518622011e0288047007e4aa404e80bc80f71544074816305ae2c4417b8b0c808f00bc0288047028605340c8404780f600bc9c480d5053e011c30c8617035602e438281a31a79011e0239388817b02841ae407b80a2039402880bd02ba06c4098807a817b007405f80bd0c1d02fe0f780510e2a1b8418b40bd80a21c6c0a381510fce39b489e801d005e462c05e83130cd213b406e80e305da0abc2db8300817b00fc38a83932711014600e80512712035495480bf06c20cdc01f918b017a03c41c9817481e34e241fe841301fa00fc2a880f109e21c4c1c693b909260c9a07eca25050a2c7a078c19314e20a14512405181aa4e2405f8361007e462c5db8a1701e2434415e82d106460ff4209805101e70e4c1794051833e15445dd8a89176612c402840f18c1e383401340bd864602f2076c0f522c103a65c58b0b0aa20bf40b18b86817f02fc00c9388817f0afc87192b5003a1c5436d86e1054609a430740bb82c205ec195403b807608dc214842d1521026e0818105017d01b6036902281234c44330932b04de0d8404586908103020400b406d87ba4092031c85100a621641d88e251e260bc47df4053877a00a67dd8e6b1c4a02ac7898fbf1f66164c0bc402381c603746a1911f059201b410f4007a26e008c01480e301ba001ca078043863a00ae0e2869c8053008c0d18189005205742ae40298346)) (q (ReplayFast.packedGroup 6 0x5c02bc00700a303f408c860e808b00842099389003a02d49df80fd0f9a11142218801046a129458b403d803a069401d81b10042104c9c48045002e00f4592804d816a4efc07e87cf0886077c3e38061162e09ac58e403d80424e2400e802d050a00f49df80fd0f9e110c0ef87c700c228741358a228093007458682851425011607281a30626042a01ec0210826007401680b521b6005a01dc1b10042104c00e8bbb142e00ec00380e5176e067c07681a51512465c5d9403b803a285c5888bbd036200842099389002e065c01d8bb7088a110c0ef8061046a2ebc5da807f009a0264363826a807700740cb8017142e2c445de8bbb036200842099389238e204c403803b03fa01345448235176611040308baf005e09ac5da91f9062500ee0108413003a005c5de819717761cec50b9389007608d41dd838f00f64e945448699275d00ee00e844100c2017c5d7402d803a08445de4025803a17941428bba8047132423a4021a71200641fe401f8622142a00ac01d01562d9a009c20d044100060308023004a000401e802d002600542e981f70ab2080c0028cf10032467c8bc80cb211213dc00f852704a6025200fc36d05be09a200ac013007a175400c80150892339200ac013007a009410185d30baa006401081d2802700ec01282030ba6175400c801300420052009c02504061074875803b007a000401685d30baa0064039801309be0114093851b003d0116875801d03da190c2d480b308923dcc81f8f5f1bea03647504013805a1554039802504061074875803b0ba600142ea85bd079e0f34009806f0b060eac00a8087016615640c78051030100ee000802504061754022403980ae0252011c019004600f4000802505ea00b4278801d0ba6175402480070b52465c8cf910723ce068c01c8505075e0cdc5bf820b218a067c5448bb2802b00f40128203005a33c42ea80190b7a07b401f8399012a107400a803a8093000401285d3003a175450c8007179a0bd45e48431033e2a248cb8bc4807b000401285d3000a1754047803d00b20cba01ec02d004a000404793950ba600146788049007a01661388838807b4eec136803d058e13da024c001011e128c2ea919724e10116371832e807b3b6c6fe83b71dad0006012802d0002056c03340018baa0094101802d0ba6001400e8cf1003216f40f6803f03ee0114000841d21d6005401e80490042112403985550ab2063c28d8291079a06042c18050807b007401d8a190fda2dd201dd3bb1c4200ec7444015836611dc1ff8009002a03fc22480730ab204ca000c0190baa174c012820303a60004010c1130079000600e8025003217542e98005005a01140e9804903ee112401085590a4e146c00e801700321754678875503da4b1c01681d30092121c08881c10f261d8411480d30ba6016402b8bcd178e2e340008b2d179d01662ea85c9004a080c00c85bd007e0e9c96e8251285a03fc11c817104f60892024c5d30baa00641298327259a044c00381c6808b01641fb848321e60c7c87881d3009e015c1938bc3179a147454e403b9bf61e2c7b68db51eb500b601d802d004a174c00e85c90baa006402e8dc70b62138c03380452302432c036403b804a080c2e985d5003200ec19284d1226e112401ed20b016500ee0128019007a01b4035808d226e124c1cb8019004a00f4036803f07d2174c0028cf10baa00ec80984490806408c2738507056a0b540a980ca807b174c00e85d5007a0116033917f00ce0394193403d803a174c2ea8493226e0c9a012c10d004a15fa016c5d30baa006404884d1005a43ac89b80b28073284450c8a29142e289432a8a2a8067068450b402d804a174c2e485d51f0a0432012c01d0ba617242ea8f85006600b40128a190cba00e43ef4033803217542e985c91f0a0094016801d0066184c072803d01a616f401f8a19179a2eac12780171bde1f7c42c8747058a19342b7839b014e386c1318bc902fe04d45e3403da2f60cba019c02d0ba6175412081d5065d00b600e80250402175400c81ed005a00e4019809507160f2471093bb1d124b1c6fd87931c7240043b080888073174c2e485d51f0a094c9b2832680670e64030402d804a174c2e485d51f0a16f401f91030c2600e41a58033005a464485983a126ca0f2c03b8217016500b6019802d0ba617242ea8f850c26440c01e921109d500f62e985d509d614140d384ec806700b401f8039069603942e985c90baa3e143098025003216f401e803300ea059400b9211071628845088a290a32285a019c5bd003217542e985c9004a00fc01c834b005a00f40438025007e00e41a585d30b9217547c28613220601dc2de8019005a00f4100864d082200cc022828904b20344275404585de01c42764033807e0e8410b8032807b00fc8c890b30742079c1ff81d30b0d00b601f80390696016c01282010ba617242ea8f85003207b40228fd51cde38a478b802d1bf60fe401e87931f923f143b483c9015a3f3a022c03f00720d2c06f80e701ca174c2e485d51f0a184c8818025040200642de804509da03d40d3804908ba0e8435a9097054607c41b682988093174ca0e4045807e07ac0b2821700ea084c1d08363014e01e47d48e231e2239a41fc8fae8073174c2e485d51f0a0094100801903da00e4024804503ca00b67ea8e6f1c52) (ReplayFast.packedGroup 6 0x38c0e281a3007e009c081820304922e52002c0e5002a175c0018ca3000203740718007007209d43488a2d000a1aec53689f711c613f429d84f902ba0aba01cc0e5000e00d627e82c11f7500ce06e80e3007e027c02140158002001c228801502ba0374072904d0006038c0008007034600cc2978051022a0d04972808b0ad200f4026804a8067000401f859709fe39f492c83810092043a00ac0030066000400384510c4200540ac8058802b001c22881a302ce052c25180f7002a2d22019c003023e04540038001028605140728121028e3f940498451015d00c61a7834d002d00be1ac83428043106c2818116802b0ec4150401380b211dc165400981ce0022007c0130d390036a09804e8013035400880010d3a0024101826102fa004c23f800d08ae2a4c018800b088e19d400791b5070e0c5403084b9009d003e00880011526003422b84470cea0024101803500621a44310811101c609ec1b68e2f1cfe3ca400a8f56801b00e4004c009006a00441038001003a1a74549806703aa00342eb8457099213ac7dd400d802200d410380010d3a07540048067152600745a484c71f7613ac008800100122d2402e8011006a0004103869d03aa00bc23491908013004401a8001040e002434e8a9303aa00340078b4900420a84043802f08d1003e008803503da007401885d7005a011a006c011006a0004004800f040e2a4c34e85ad01aa0034029843f014a45cc01085cd008200cc234813707ae0c141e382b6804300d400882070b5a0082029c011006a081c00080310d3a075400e80650896175c27580528043008402f4065800200b4225405f802200d400082070d3a075400e8457088e13ac32b405d88a2021a02dc5cd037604da02cc32500c100ce01b86d080270044009831108ad004e223801300660162011c01d00b6284a009c06705ea0074011801306a21f4c0d087cf103604f454990db002e02d402ac413078a3cec213401380ce007450b819f177210ec008830b173217ec2668013169100ce00884470616007402f806705ea000c02e8017032e2d241e284cd0aae205c40f88410fa228fc06d8b9880471ae4033801d0ce6008c08c8a2105162fc2011ca17033e0152009c05d0022035410185d704e209840be80a10046004c084402380ce2a4c17a801d00b2115c011819f00650176008800100ca02dc02e80d501d20182033c01d08e101961018010802700fc073834b01be004a02fc7470e862ee202dcb9905162e7a02cc01d0de5015e06085ff06350146070806080431664010404d81ea4dba024c59719360c44010404580fe020201dc019007607cc285803b8e0a0a942cb80210032011408680490e0a0a942cb802100761c2c3598469010a08642d240498e0a0a942cb802100761c2c27886030a4e1484296804909063eec35984690032028c0b4840904ae3f347e184971a0e2bac684809719ed012629685210e0a0a942cb802100761c4438586b308d2123c173816908d643a4958824b1706313a01dc705076201242cb803a80930ec4024864f008b011422840498e161acc1d88705054a165c01f82cd05b61aa47dd85f3035a0eca022c5270e221c2c09784690032128423182191525010606a80b1037d00f62bd8573004100ee152802080730c44008402fa5260954361402d816e00bc2eb8019226e00960f986208043177c00085d880270cec0c340118026009400880d5255248bc016802f0152063c36f8013007e4e24010803b213608d4327800300c2023c01e844309ae0f3401c403d8022000c047806101aa4aa4917802d0152063c36f9389059e0bd4009803f004200ec8a7859b0c9e007400b8413089204ec1ef83ff06660b740c9403b871a00bc054818e805b0354954922f00424e2432780130022000c01f801d053e43ac0be818b013a00b484d82230bfe0184047844503a6196c19a402d853e05f49c492a921d6482c010864f00260044001803f01aa403c37082cf0cca1ad42e38235011e0074030841d0892074c4259418804b0c4c0174013802200849c492a9007e0354001864f0b8a16e41c980f305b606ec0208715042a0d8a008d389255200fc06a801102c617142dc817503d207342fe8012802300849c4801d007600445dd8025176e11140038061011e08d4183802c804b00740088bbb00762ef42648025002e0074307807b0aa5009600e801117762ef401d8a17033e142426486710042104c954803f01aa183c03d85fb28020d6c5b18b99066e13745d9922f06ba465a008c03b003a00945918b25003a27ec0ce803d002203f201ec02127121114003808f010608d4016c4cb1d11004609e881f0fa200443074025804a00b401d80212712007401e80fd088a001c11a801709960d5c1b68fe2807b0094184802d0076007426490790c1d00ee00e807b007a00ec0d8802108264e2400e804516462c94024804d002d012600e8b250092015c58d404981ea00748fc909100922c72022c03d01ea00ec0d8801d004a00b41428045144247e48488a230093114c2059161002d011600e80510d3e00849c4801d088a001c11a8017032e1314518403d803a00ec1fa802108264e240d28049007a0114012802d050a288402c80fd088a001c11a8017032e131452a405983421db2022c03d0076012400e81a516462c9458d80ef008a))) (q (q (ReplayFast.packedGroup 4 0xfc02d4035807e09e2019c03f082900c601f81c2804300845a4402b844e018a013c0c3036e0cec12d40218002004200fc0bd0021006e8b9869c8017007c5fc801109d2004400583110036007c5fc8bb917fe1d1c8c580170332002c17a8b93006228fc70d80350f9e2fa428e877d0bc62fda00dc035001613c460082f5003e2fe400880070622289c0cb8017077e2ffc5dc8b9306da19cc18c86d517ee146c3488027011e39fa005cb9f177200cc00f8bf90d3a289c015801700162fa408680d3003600d428e803b17ee2f6c047802117c645cc860858e806b007c89b8bf88037034c00b8bb918020efc28b93bf0f9e1df4013813e8017007c5fc8bb901aa00fc1438e1b0016006c6008187277e082410987c919ea2e9a015c01f000e2fe200fc02b1772007c0b18b9f00670bdc5c9402b97722ffc0b6801f803e00ac48480168057000c4878c00803f00ac0198bf1098613045ff801f179500ce0198b92803f007c008402b97264314015937c8067153434e805514e200c41a88003180100ae86280030061009e022807d17b500560478242800b004400a8ca301ba03940718007034600fc002809f004e03ec01591730c7e01d4122402b8bae000401a4027802a040c1018032800b0004003844d002a068c0028027005643540e8402781ba) (ReplayFast.packedGroup 3 0x2c00c927107ae004c86c8031090614e200cc01101aa000434e81bf04c20434004801503b200dc3f7800b0075005600880010d3a0354130810d037e06d400e8005002e083c0eb820105c600542758028802b0044000802308ae1a84010801d24e24d9403383c509d64e92005c1a70072085c07d4003802200040df810d041e0b8c00e850b0006173c275802a800700b413f8003003200d4005802500c2005422684b90035005600c90c7002900d600885d7001709fc05c80110006006400f8603006a165c2e0843308a218ec863808f00c200740058e8508d2005c2f080451dca066c28783db143900ee02e80208073)) (q (ReplayFast.packedGroup 2 0x1a7406a82610316003c050809d00662a4c33a818504ba00740038017034e007c0848009004e47f40029137276e015c030800d224e00bc1124005801203ac062827b06da1a4415c40038c260044000869d01aa09841008003002200040df869d01aa0984086820f000a00240eb81d9036a00542e680370fde) (ReplayFast.packedGroup 0 0x110002004400182030022000c223831108ae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28089 : (runProg 6 (evenMask 217) (s28089,get4 s28089 0) p28089).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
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
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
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
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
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
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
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
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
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
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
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
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h34 h68 h72 h76 h86 h88 h90 h96 h98 h102 h108 h116 h128
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28089 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3719,(R (R (R Z7736 u34 34) u98 98) u108 108),(R u1 Z3 1)⟩,⟨(R u116 Z1000 116),(R (R Z4773 u72 72) u96 96),(R u116 Z1000 116),(R u116 Z1000 116)⟩,⟨Z2006,(R Z5416 u86 86),Z2006,Z2006⟩,⟨Z2750,(R Z6748 u68 68),Z2750,Z2750⟩⟩,⟨⟨Z263,(R Z4020 u72 72),Z263,Z263⟩,⟨(R u24 Z1197 24),(R (R Z4872 u72 72) u102 102),(R u24 Z1197 24),(R u24 Z1197 24)⟩,⟨Z2168,Z5609,Z2168,Z2168⟩,⟨Z2994,(R (R Z6992 u34 34) u98 98),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z557 79),(R Z4298 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1403,Z5177,Z1403,Z1403⟩,⟨Z2356,Z5772,Z2356,Z2356⟩,⟨Z3209,Z7215,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z746 79),(R Z4556 u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1659,(R Z5324 u86 86),Z1659,Z1659⟩,⟨(R u113 Z2533 113),Z6176,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3460,Z7577,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3765,(R (R Z7758 u34 34) u98 98),(R u65 Z31 65)⟩,⟨(R Z1074 u86 86),(R (R Z4793 u72 72) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2037,(R Z5463 u96 96),Z2037,Z2037⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z6817 u68 68),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z343 79),Z4140,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1285 u90 90),(R Z4898 u72 72),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2199,Z5666,Z2199,Z2199⟩,⟨(R u63 Z3025 63),(R Z7017 u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z648 79),Z4364,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1479,(R Z5205 u86 86),Z1479,Z1479⟩,⟨Z2380,(R Z5799 u102 102),Z2380,Z2380⟩,⟨(R u63 Z3237 63),Z7241,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4604 u102 102),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1798,(R Z5350 u86 86),Z1798,Z1798⟩,⟨(R u113 Z2576 113),Z6344,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3519,(R Z7625 u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3860,(R Z7826 u108 108),(R u65 Z126 65)⟩,⟨(R u24 Z1091 24),(R Z4811 u72 72),(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨Z2062,(R (R (R Z5533 u90 90) u96 96) u102 102),Z2062,Z2062⟩,⟨Z2855,(R Z6867 u68 68),Z2855,Z2855⟩⟩,⟨⟨(R u65 Z437 65),Z4188,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1302,(R Z5080 u86 86),Z1302,Z1302⟩,⟨Z2247,(R (R Z5721 u96 96) u102 102),Z2247,Z2247⟩,⟨Z3094,Z7100,Z3094,Z3094⟩⟩,⟨⟨Z697,Z4442,Z697,Z697⟩,⟨Z1505,(R Z5258 u96 96),Z1505,Z1505⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5841,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3268 63),(R Z7273 u108 108),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z887,Z4648,Z887,Z887⟩,⟨Z1871,(R Z5374 u86 86),Z1871,Z1871⟩,⟨(R u116 Z2682 116),Z6528,(R u116 Z2682 116),(R u116 Z2682 116)⟩,⟨Z3593,(R (R Z7651 u34 34) u98 98),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1180 u88 88),(R (R Z4852 u72 72) u96 96),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2121,(R Z5566 u90 90),Z2121,Z2121⟩,⟨(R u113 Z2947 113),(R (R Z6936 u34 34) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z492,(R Z4256 u86 86),Z492,Z492⟩,⟨Z1371,(R Z5138 u96 96),Z1371,Z1371⟩,⟨Z2327,(R Z5744 u96 96),Z2327,Z2327⟩,⟨(R u127 Z3154 127),(R (R Z7136 u34 34) u98 98),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z718,Z4500,Z718,Z718⟩,⟨Z1536,Z5292,Z1536,Z1536⟩,⟨(R u49 Z2509 49),Z6065,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3357,Z7384,Z3357,Z3357⟩⟩,⟨⟨Z961,Z4704,Z961,Z961⟩,⟨Z1934,(R Z5393 u86 86),Z1934,Z1934⟩,⟨(R u116 Z2698 116),Z6624,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3661,(R (R Z7691 u34 34) u98 98),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3735,(R (R Z7742 u34 34) u98 98),(R u65 Z19 65)⟩,⟨Z1023,(R Z4780 u72 72),Z1023,Z1023⟩,⟨Z2024,(R Z5430 u90 90),Z2024,Z2024⟩,⟨Z2767,(R Z6757 u68 68),Z2767,Z2767⟩⟩,⟨⟨(R (R Z294 u72 72) u86 86),(R Z4032 u72 72),(R (R Z294 u72 72) u86 86),(R (R Z294 u72 72) u86 86)⟩,⟨(R u24 Z1201 24),(R Z4880 u72 72),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨(R (R Z2183 u98 98) u108 108),Z5615,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,⟨Z3005,(R (R (R Z6996 u34 34) u98 98) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u108 108),(R Z4306 u86 86),(R (R u76 (R Z613 u68 68) 76) u108 108),(R (R u76 (R Z613 u68 68) 76) u108 108)⟩,⟨Z1412,(R Z5193 u86 86),Z1412,Z1412⟩,⟨Z2360,Z5776,Z2360,Z2360⟩,⟨Z3213,Z7220,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z750 79),Z4572,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5328 u86 86) u90 90),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),(R (R Z6194 u34 34) u98 98),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3467,Z7587,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3813,(R (R Z7764 u34 34) u98 98),(R u1 Z38 1)⟩,⟨(R u24 Z1079 24),(R (R Z4797 u72 72) u86 86),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2041,Z5491,Z2041,Z2041⟩,⟨(R u63 Z2814 63),(R (R Z6824 u68 68) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4154 u102 102),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨Z1290,(R Z4902 u72 72),Z1290,Z1290⟩,⟨Z2229,(R (R Z5708 u96 96) u102 102),Z2229,Z2229⟩,⟨(R u127 Z3050 127),Z7040,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4392 u90 90),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1491,Z5212,Z1491,Z1491⟩,⟨Z2387,(R Z5803 u102 102),Z2387,Z2387⟩,⟨(R u127 Z3254 127),Z7247,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4616 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1813,(R Z5362 u86 86),Z1813,Z1813⟩,⟨(R u116 (R u113 Z2622 113) 116),(R (R Z6412 u34 34) u98 98),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3538,Z7635,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3866,(R Z7848 u108 108),(R u65 Z130 65)⟩,⟨Z1095,(R (R Z4816 u72 72) u90 90),Z1095,Z1095⟩,⟨(R (R Z2078 u72 72) u102 102),(R (R Z5539 u90 90) u96 96),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u116 Z2886 116),Z6893,(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z447 65),Z4204,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1306,(R Z5084 u86 86),Z1306,Z1306⟩,⟨Z2254,(R Z5725 u96 96),Z2254,Z2254⟩,⟨(R u116 Z3099 116),Z7107,(R u116 Z3099 116),(R u116 Z3099 116)⟩⟩,⟨⟨Z705,Z4456,Z705,Z705⟩,⟨Z1509,(R Z5265 u96 96),Z1509,Z1509⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5858,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3272 63),(R Z7283 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R Z914 u90 90),Z4664,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1912,(R Z5378 u86 86),Z1912,Z1912⟩,⟨(R u116 Z2686 116),(R (R Z6540 u34 34) u98 98),(R u116 Z2686 116),(R u116 Z2686 116)⟩,⟨Z3614,(R Z7662 u108 108),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z3986 u72 72) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1185 24),(R (R Z4856 u72 72) u96 96),(R u24 Z1185 24),(R u24 Z1185 24)⟩,⟨Z2134,(R Z5571 u90 90),Z2134,Z2134⟩,⟨(R u113 Z2956 113),Z6971,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z503,(R (R Z4269 u86 86) u96 96),Z503,Z503⟩,⟨Z1387,(R Z5148 u102 102),Z1387,Z1387⟩,⟨Z2343,(R Z5753 u102 102),Z2343,Z2343⟩,⟨(R u127 Z3165 127),(R Z7165 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z722,(R Z4516 u96 96),Z722,Z722⟩,⟨(R (R Z1550 u86 86) u96 96),Z5301,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2515 49),Z6096,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3378,Z7443,Z3378,Z3378⟩⟩,⟨⟨Z967,Z4716,Z967,Z967⟩,⟨Z1944,(R Z5400 u86 86),Z1944,Z1944⟩,⟨(R u49 Z2707 49),Z6672,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3680,(R (R Z7696 u34 34) u98 98),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3756,(R (R Z7747 u34 34) u98 98),(R u65 Z23 65)⟩,⟨Z1048,(R (R (R Z4785 u72 72) u86 86) u90 90),Z1048,Z1048⟩,⟨Z2029,(R Z5454 u96 96),Z2029,Z2029⟩,⟨Z2776,(R Z6766 u68 68),Z2776,Z2776⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4040 u72 72),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 Z1208 24),(R Z4885 u72 72),(R u24 Z1208 24),(R u24 Z1208 24)⟩,⟨(R Z2187 u98 98),Z5641,(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨(R Z3014 u90 90),Z7001,(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u108 108),(R Z4316 u90 90),(R (R u76 (R Z617 u68 68) 76) u108 108),(R (R u76 (R Z617 u68 68) 76) u108 108)⟩,⟨(R u76 Z1440 76),(R (R Z5197 u86 86) u96 96),(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨Z2364,Z5783,Z2364,Z2364⟩,⟨Z3223,Z7227,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z755 79),Z4588,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1770,(R (R Z5333 u86 86) u90 90),Z1770,Z1770⟩,⟨(R u49 Z2546 49),Z6212,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3493,(R (R Z7591 u34 34) u98 98),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3829,Z7774,(R u65 Z66 65)⟩,⟨Z1083,(R (R Z4802 u72 72) u96 96),Z1083,Z1083⟩,⟨Z2045,(R (R Z5510 u90 90) u96 96),Z2045,Z2045⟩,⟨(R u127 Z2837 127),(R (R (R Z6839 u34 34) u68 68) u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u24 Z370 24),Z4162,(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1294,(R Z5064 u102 102),Z1294,Z1294⟩,⟨(R Z2236 u108 108),(R Z5712 u96 96),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 Z3061 127),Z7044,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z688,(R Z4408 u90 90),Z688,Z688⟩,⟨Z1496,(R Z5223 u90 90),Z1496,Z1496⟩,⟨(R Z2396 u102 102),(R Z5810 u102 102),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3258 127),(R (R Z7251 u34 34) u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4626,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1818,(R (R Z5366 u86 86) u96 96),Z1818,Z1818⟩,⟨(R u113 Z2633 113),Z6452,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3557,Z7642,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3875,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1155,(R (R Z4827 u72 72) u96 96),Z1155,Z1155⟩,⟨(R (R Z2082 u72 72) u102 102),(R Z5544 u90 90),(R (R Z2082 u72 72) u102 102),(R (R Z2082 u72 72) u102 102)⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R Z6907 u34 34) u98 98),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z455,Z4228,Z455,Z455⟩,⟨Z1311,(R Z5103 u90 90),Z1311,Z1311⟩,⟨Z2300,(R Z5733 u96 96),Z2300,Z2300⟩,⟨(R (R Z3120 u108 108) u128 128),Z7121,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z710,(R Z4472 u96 96),Z710,Z710⟩,⟨Z1513,Z5270,Z1513,Z1513⟩,⟨Z2476,Z6032,Z2476,Z2476⟩,⟨Z3320,(R (R Z7322 u34 34) u98 98),Z3320,Z3320⟩⟩,⟨⟨Z940,Z4680,Z940,Z940⟩,⟨(R Z1920 u102 102),(R (R Z5382 u86 86) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u116 Z2690 116),(R (R Z6548 u34 34) u98 98),(R u116 Z2690 116),(R u116 Z2690 116)⟩,⟨Z3619,Z7672,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z3996 u72 72) u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1189 24),(R Z4860 u72 72),(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2139,(R Z5583 u90 90),Z2139,Z2139⟩,⟨Z2977,Z6980,Z2977,Z2977⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R Z4274 u86 86),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1392,(R Z5159 u102 102),Z1392,Z1392⟩,⟨Z2348,(R Z5757 u102 102),Z2348,Z2348⟩,⟨Z3184,Z7181,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z728 15),(R Z4532 u96 96),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5315 u86 86),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6130 u34 34) u98 98),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3418,Z7462,Z3418,Z3418⟩⟩,⟨⟨Z973,Z4732,Z973,Z973⟩,⟨Z1977,(R Z5405 u86 86),Z1977,Z1977⟩,⟨(R u113 Z2731 113),(R Z6720 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3686,(R Z7713 u108 108),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3761,(R (R Z7753 u34 34) u98 98),(R u65 Z27 65)⟩,⟨Z1069,(R (R Z4789 u72 72) u86 86),Z1069,Z1069⟩,⟨Z2033,(R Z5459 u96 96),Z2033,Z2033⟩,⟨Z2790,(R (R (R Z6783 u34 34) u68 68) u98 98),Z2790,Z2790⟩⟩,⟨⟨(R u15 Z309 15),(R Z4126 u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1273,(R Z4891 u72 72),Z1273,Z1273⟩,⟨Z2192,(R Z5657 u96 96),Z2192,Z2192⟩,⟨Z3018,(R Z7011 u108 108),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z634 15),Z4344,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1468,(R Z5201 u86 86),Z1468,Z1468⟩,⟨Z2368,(R Z5792 u102 102),Z2368,Z2368⟩,⟨(R Z3227 u128 128),Z7236,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4596 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1788,(R (R Z5341 u86 86) u96 96),Z1788,Z1788⟩,⟨(R u116 (R u113 Z2569 113) 116),(R (R Z6254 u34 34) u98 98),(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3500,Z7604,Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z88,Z3848,Z7817,Z88⟩,⟨(R u24 Z1087 24),(R Z4807 u72 72),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2049,(R Z5522 u90 90),Z2049,Z2049⟩,⟨(R u127 Z2847 127),(R (R (R (R Z6843 u34 34) u68 68) u98 98) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4172,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1298,(R Z5076 u86 86),Z1298,Z1298⟩,⟨Z2241,(R Z5716 u96 96),Z2241,Z2241⟩,⟨Z3071,Z7095,Z3071,Z3071⟩⟩,⟨⟨Z693,Z4432,Z693,Z693⟩,⟨Z1501,(R Z5231 u90 90),Z1501,Z1501⟩,⟨(R Z2400 u102 102),(R Z5816 u102 102),(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R (R u127 Z3263 127) u128 128),Z7257,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z864,Z4636,Z864,Z864⟩,⟨Z1836,(R (R Z5370 u86 86) u96 96),Z1836,Z1836⟩,⟨(R u116 Z2678 116),Z6500,(R u116 Z2678 116),(R u116 Z2678 116)⟩,⟨Z3578,(R (R Z7646 u34 34) u98 98),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R Z167 u12 12),Z3880,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1174,(R (R Z4838 u72 72) u96 96),Z1174,Z1174⟩,⟨Z2107,(R (R Z5552 u90 90) u102 102),Z2107,Z2107⟩,⟨(R u49 Z2932 49),Z6916,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z481 u12 12),Z4244,(R Z481 u12 12),(R Z481 u12 12)⟩,⟨Z1364,(R Z5109 u90 90),Z1364,Z1364⟩,⟨Z2317,(R Z5738 u96 96),Z2317,Z2317⟩,⟨(R u63 Z3140 63),(R (R Z7131 u34 34) u98 98),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z714,Z4482,Z714,Z714⟩,⟨Z1517,Z5275,Z1517,Z1517⟩,⟨Z2495,Z6052,Z2495,Z2495⟩,⟨Z3328,(R (R Z7356 u34 34) u98 98),Z3328,Z3328⟩⟩,⟨⟨Z950,Z4692,Z950,Z950⟩,⟨Z1927,(R (R Z5386 u86 86) u102 102),Z1927,Z1927⟩,⟨(R u116 Z2694 116),(R (R Z6564 u34 34) u98 98),(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3647,Z7687,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z247,(R Z4012 u72 72),Z247,Z247⟩,⟨(R u24 Z1193 24),(R Z4865 u72 72),(R u24 Z1193 24),(R u24 Z1193 24)⟩,⟨Z2148,(R Z5602 u96 96),Z2148,Z2148⟩,⟨Z2989,Z6985,Z2989,Z2989⟩⟩,⟨⟨(R u79 Z550 79),(R Z4288 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1396,(R Z5163 u102 102),Z1396,Z1396⟩,⟨Z2352,Z5764,Z2352,Z2352⟩,⟨Z3200,(R (R Z7192 u34 34) u98 98),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z742 79),(R Z4542 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5319 u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2529 113),Z6164,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3454,(R (R Z7568 u34 34) u98 98),Z3454,Z3454⟩⟩,⟨⟨(R u24 Z981 24),(R Z4765 u72 72),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z1999,(R Z5412 u86 86),Z1999,Z1999⟩,⟨(R u113 Z2739 113),(R Z6731 u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3703,Z7729,Z3703,Z3703⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3722,(R (R Z7739 u34 34) u98 98),(R u1 Z9 1)⟩,⟨(R u116 Z1005 116),(R (R Z4775 u72 72) u102 102),(R u116 Z1005 116),(R u116 Z1005 116)⟩,⟨Z2007,(R Z5417 u86 86),Z2007,Z2007⟩,⟨Z2753,(R Z6751 u68 68),Z2753,Z2753⟩⟩,⟨⟨Z267,(R Z4022 u72 72),Z267,Z267⟩,⟨(R u24 Z1198 24),(R (R Z4873 u72 72) u102 102),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2169,Z5610,Z2169,Z2169⟩,⟨Z2997,(R (R Z6993 u34 34) u98 98),Z2997,Z2997⟩⟩,⟨⟨(R u76 Z594 76),(R Z4300 u86 86),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1405,Z5178,Z1405,Z1405⟩,⟨Z2357,Z5773,Z2357,Z2357⟩,⟨Z3210,Z7216,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z747 79),Z4560,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5325 u86 86),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2534 113),Z6184,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3462,(R (R Z7578 u34 34) u98 98),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R (R (R Z7759 u34 34) u98 98) u108 108),(R u65 Z32 65)⟩,⟨Z1075,(R (R Z4794 u72 72) u86 86),Z1075,Z1075⟩,⟨Z2038,(R Z5464 u102 102),Z2038,Z2038⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z6818 u68 68),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z344 79),Z4144,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1286 u90 90),(R Z4899 u72 72),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2212,Z5671,Z2212,Z2212⟩,⟨(R u63 Z3037 63),Z7020,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4376 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1480,(R Z5206 u86 86),Z1480,Z1480⟩,⟨Z2381,(R Z5800 u102 102),Z2381,Z2381⟩,⟨(R u63 Z3238 63),(R Z7243 u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4606 u102 102),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1799,(R (R Z5352 u86 86) u96 96),Z1799,Z1799⟩,⟨Z2594,Z6406,Z2594,Z2594⟩,⟨Z3521,(R Z7626 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3861,Z7832,(R u65 Z127 65)⟩,⟨(R u24 Z1092 24),(R Z4812 u72 72),(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨Z2064,(R (R Z5535 u90 90) u96 96),Z2064,Z2064⟩,⟨Z2859,(R Z6870 u68 68),Z2859,Z2859⟩⟩,⟨⟨(R u65 Z440 65),(R Z4192 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1303,(R Z5081 u86 86),Z1303,Z1303⟩,⟨Z2248,(R (R Z5722 u96 96) u102 102),Z2248,Z2248⟩,⟨(R Z3095 u52 52),Z7101,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨Z702,Z4444,Z702,Z702⟩,⟨Z1506,(R Z5261 u96 96),Z1506,Z1506⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5843,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3269 63),Z7276,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z888,Z4652,Z888,Z888⟩,⟨Z1873,(R Z5375 u86 86),Z1873,Z1873⟩,⟨(R u116 Z2683 116),Z6532,(R u116 Z2683 116),(R u116 Z2683 116)⟩,⟨Z3595,Z7653,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3885,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1181,(R (R Z4853 u72 72) u96 96),Z1181,Z1181⟩,⟨Z2130,(R Z5567 u90 90),Z2130,Z2130⟩,⟨(R u113 Z2952 113),Z6939,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u76 Z496 76),(R (R Z4258 u86 86) u90 90),(R u76 Z496 76),(R u76 Z496 76)⟩,⟨Z1375,(R (R Z5139 u96 96) u102 102),Z1375,Z1375⟩,⟨Z2329,(R Z5747 u96 96),Z2329,Z2329⟩,⟨(R u127 Z3162 127),Z7137,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z719,Z4502,Z719,Z719⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),Z5294,(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2510 49),Z6069,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3359,(R (R Z7413 u34 34) u98 98),Z3359,Z3359⟩⟩,⟨⟨Z964,Z4708,Z964,Z964⟩,⟨Z1938,(R Z5394 u86 86),Z1938,Z1938⟩,⟨(R u116 Z2699 116),Z6628,(R u116 Z2699 116),(R u116 Z2699 116)⟩,⟨Z3671,(R (R (R Z7692 u34 34) u98 98) u108 108),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3738,(R (R (R Z7743 u34 34) u98 98) u108 108),(R u65 Z20 65)⟩,⟨Z1025,(R Z4781 u72 72),Z1025,Z1025⟩,⟨Z2025,(R Z5432 u96 96),Z2025,Z2025⟩,⟨Z2769,(R (R Z6759 u68 68) u108 108),Z2769,Z2769⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),(R Z4034 u72 72),(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨(R u24 Z1202 24),(R Z4881 u72 72),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R (R Z2184 u98 98) u108 108),(R Z5621 u102 102),(R (R Z2184 u98 98) u108 108),(R (R Z2184 u98 98) u108 108)⟩,⟨Z3008,(R (R Z6997 u34 34) u98 98),Z3008,Z3008⟩⟩,⟨⟨(R (R u76 Z614 76) u108 108),(R Z4308 u86 86),(R (R u76 Z614 76) u108 108),(R (R u76 Z614 76) u108 108)⟩,⟨(R u76 Z1428 76),(R (R Z5194 u86 86) u90 90),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨Z2361,Z5777,Z2361,Z2361⟩,⟨Z3220,Z7221,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z751 79),Z4576,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5329 u86 86) u90 90) u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),(R (R Z6196 u34 34) u98 98),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3488,(R (R Z7588 u34 34) u98 98),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3823,(R (R Z7765 u34 34) u98 98),(R u1 Z40 1)⟩,⟨(R u24 Z1080 24),(R (R Z4798 u72 72) u86 86),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨Z2042,Z5503,Z2042,Z2042⟩,⟨(R u63 Z2815 63),(R (R (R Z6829 u34 34) u68 68) u98 98),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4156 u102 102),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1291,(R Z5057 u86 86),Z1291,Z1291⟩,⟨Z2230,(R Z5709 u96 96),Z2230,Z2230⟩,⟨(R u127 Z3051 127),Z7041,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z669,(R Z4396 u90 90),Z669,Z669⟩,⟨Z1492,Z5215,Z1492,Z1492⟩,⟨Z2390,(R Z5807 u102 102),Z2390,Z2390⟩,⟨(R u127 Z3255 127),(R (R Z7248 u34 34) u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4620 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1814,(R (R Z5363 u86 86) u96 96),Z1814,Z1814⟩,⟨(R u116 (R u113 Z2623 113) 116),Z6420,(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3546,Z7636,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3868,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1096,(R (R Z4819 u72 72) u90 90),Z1096,Z1096⟩,⟨(R (R Z2079 u72 72) u102 102),(R (R Z5540 u90 90) u96 96),(R (R Z2079 u72 72) u102 102),(R (R Z2079 u72 72) u102 102)⟩,⟨Z2888,Z6902,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z449 65),(R Z4212 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1307,(R Z5085 u86 86),Z1307,Z1307⟩,⟨Z2256,(R Z5728 u96 96),Z2256,Z2256⟩,⟨Z3101,Z7111,Z3101,Z3101⟩⟩,⟨⟨Z706,Z4458,Z706,Z706⟩,⟨Z1510,(R Z5266 u96 96),Z1510,Z1510⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5982 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3274 63),(R Z7285 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4668,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1913,(R Z5379 u86 86),Z1913,Z1913⟩,⟨(R u116 Z2687 116),(R (R Z6544 u34 34) u98 98),(R u116 Z2687 116),(R u116 Z2687 116)⟩,⟨Z3615,Z7666,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z3988 u72 72) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1186 24),(R (R Z4857 u72 72) u96 96),(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2135,(R Z5572 u90 90),Z2135,Z2135⟩,⟨(R u113 Z2958 113),(R (R Z6972 u34 34) u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4270 u86 86) u96 96),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1388,Z5151,Z1388,Z1388⟩,⟨Z2344,(R Z5754 u102 102),Z2344,Z2344⟩,⟨(R u127 Z3166 127),(R Z7166 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z723,(R (R Z4520 u96 96) u102 102),Z723,Z723⟩,⟨(R (R Z1551 u86 86) u90 90),Z5308,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2518 49),Z6104,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3395,(R (R Z7446 u34 34) u98 98),Z3395,Z3395⟩⟩,⟨⟨Z969,Z4720,Z969,Z969⟩,⟨(R Z1945 u34 34),(R Z5401 u86 86),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u49 Z2717 49),(R Z6714 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3682,Z7697,Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3758,(R (R (R Z7749 u34 34) u98 98) u108 108),(R u65 Z24 65)⟩,⟨Z1063,(R (R Z4786 u72 72) u86 86),Z1063,Z1063⟩,⟨Z2030,(R Z5456 u96 96),Z2030,Z2030⟩,⟨Z2777,(R Z6767 u68 68),Z2777,Z2777⟩⟩,⟨⟨(R (R (R Z299 u72 72) u86 86) u102 102),(R Z4044 u72 72),(R (R (R Z299 u72 72) u86 86) u102 102),(R (R (R Z299 u72 72) u86 86) u102 102)⟩,⟨Z1235,(R Z4886 u72 72),Z1235,Z1235⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z5653 u96 96),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,⟨(R Z3015 u90 90),Z7002,(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z618,(R Z4326 u96 96),Z618,Z618⟩,⟨(R (R Z1442 u90 90) u96 96),(R Z5198 u86 86),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨Z2365,Z5784,Z2365,Z2365⟩,⟨(R Z3224 u128 128),(R (R Z7228 u34 34) u98 98),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4590 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1782,(R (R Z5337 u86 86) u90 90),Z1782,Z1782⟩,⟨(R u49 Z2548 49),Z6228,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3495,(R (R (R Z7592 u34 34) u98 98) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3830,Z7781,(R u65 Z67 65)⟩,⟨Z1084,(R Z4803 u72 72),Z1084,Z1084⟩,⟨Z2046,(R Z5511 u90 90),Z2046,Z2046⟩,⟨(R u127 Z2840 127),(R (R (R Z6840 u34 34) u68 68) u98 98),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u24 Z372 24),Z4164,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1295,(R Z5073 u86 86),Z1295,Z1295⟩,⟨(R Z2237 u108 108),(R Z5713 u96 96),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 Z3062 127),Z7046,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z689,(R Z4412 u90 90),Z689,Z689⟩,⟨Z1497,(R (R Z5224 u90 90) u96 96),Z1497,Z1497⟩,⟨Z2397,(R Z5811 u102 102),Z2397,Z2397⟩,⟨(R u127 Z3259 127),(R (R (R Z7252 u34 34) u98 98) u108 108),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4628,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1823,(R (R Z5367 u86 86) u96 96),Z1823,Z1823⟩,⟨(R u113 Z2634 113),(R (R Z6454 u34 34) u98 98),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3566,(R (R Z7643 u34 34) u98 98),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z164,Z3876,Z164,Z164⟩,⟨Z1167,(R Z4828 u72 72),Z1167,Z1167⟩,⟨Z2083,(R Z5545 u90 90),Z2083,Z2083⟩,⟨Z2912,Z6910,Z2912,Z2912⟩⟩,⟨⟨Z459,Z4232,Z459,Z459⟩,⟨Z1314,(R (R Z5104 u90 90) u96 96),Z1314,Z1314⟩,⟨Z2303,(R Z5735 u96 96),Z2303,Z2303⟩,⟨Z3124,(R Z7123 u108 108),Z3124,Z3124⟩⟩,⟨⟨Z711,Z4476,Z711,Z711⟩,⟨Z1514,Z5271,Z1514,Z1514⟩,⟨Z2477,Z6036,Z2477,Z2477⟩,⟨Z3324,Z7344,Z3324,Z3324⟩⟩,⟨⟨Z941,Z4682,Z941,Z941⟩,⟨(R Z1922 u102 102),(R (R Z5383 u86 86) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u116 Z2691 116),(R (R (R Z6552 u34 34) u98 98) u108 108),(R u116 Z2691 116),(R u116 Z2691 116)⟩,⟨Z3620,Z7674,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4000 u72 72),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1190 24),(R Z4861 u72 72),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2140,(R Z5598 u96 96),Z2140,Z2140⟩,⟨Z2978,(R (R Z6982 u34 34) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z4276 u86 86),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1393,(R Z5160 u102 102),Z1393,Z1393⟩,⟨Z2349,(R Z5758 u102 102),Z2349,Z2349⟩,⟨Z3186,(R Z7183 u108 108),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z731 15),(R Z4536 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5316 u86 86) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2526 113),(R (R Z6132 u34 34) u98 98),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3420,(R Z7469 u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u24 Z975 24),(R Z4751 u72 72),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z1989,(R Z5406 u86 86),Z1989,Z1989⟩,⟨(R u113 Z2732 113),(R (R (R Z6721 u34 34) u68 68) u98 98),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3688,Z7717,Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3762,(R (R (R Z7754 u34 34) u98 98) u108 108),(R u65 Z28 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z4790 u72 72) u86 86) u102 102),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2034,(R Z5460 u96 96),Z2034,Z2034⟩,⟨(R Z2800 u102 102),(R (R Z6788 u68 68) u108 108),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4128 u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R Z4894 u72 72),Z1274,Z1274⟩,⟨Z2193,(R Z5660 u96 96),Z2193,Z2193⟩,⟨(R u63 Z3019 63),Z7012,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4348,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1470,(R Z5202 u86 86),Z1470,Z1470⟩,⟨Z2375,(R Z5793 u102 102),Z2375,Z2375⟩,⟨(R Z3229 u128 128),Z7237,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨(R u15 Z762 15),(R Z4598 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1789,(R Z5342 u86 86),Z1789,Z1789⟩,⟨(R u116 (R u113 Z2571 113) 116),(R (R Z6256 u34 34) u98 98),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3505,(R Z7613 u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3849,(R Z7818 u108 108),(R u1 Z91 1)⟩,⟨(R u24 Z1088 24),(R Z4808 u72 72),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2050,(R (R Z5523 u90 90) u102 102),Z2050,Z2050⟩,⟨(R u127 Z2849 127),(R (R (R Z6846 u34 34) u68 68) u98 98),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u1 Z415 1),Z4176,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1299,(R (R Z5077 u86 86) u96 96),Z1299,Z1299⟩,⟨Z2243,(R (R Z5718 u96 96) u102 102),Z2243,Z2243⟩,⟨Z3083,Z7096,Z3083,Z3083⟩⟩,⟨⟨Z694,(R Z4434 u102 102),Z694,Z694⟩,⟨Z1502,(R Z5236 u96 96),Z1502,Z1502⟩,⟨Z2401,Z5832,Z2401,Z2401⟩,⟨(R u63 Z3265 63),Z7258,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z875,Z4638,Z875,Z875⟩,⟨(R Z1843 u52 52),(R (R Z5371 u86 86) u96 96),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u116 Z2679 116),Z6504,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3579,(R (R (R Z7647 u34 34) u98 98) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z194,Z3881,Z194,Z194⟩,⟨(R Z1176 u88 88),(R (R Z4849 u72 72) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2110,(R (R Z5554 u90 90) u102 102),Z2110,Z2110⟩,⟨(R u113 Z2940 113),(R Z6927 u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z483 u12 12),Z4248,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1366,(R Z5114 u90 90),Z1366,Z1366⟩,⟨Z2318,(R Z5740 u96 96),Z2318,Z2318⟩,⟨(R u127 Z3151 127),(R (R (R Z7132 u34 34) u98 98) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z715,Z4488,Z715,Z715⟩,⟨Z1518,(R Z5278 u102 102),Z1518,Z1518⟩,⟨(R (R Z2501 u108 108) u128 128),Z6060,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3351,(R (R (R Z7357 u34 34) u98 98) u108 108),Z3351,Z3351⟩⟩,⟨⟨Z951,Z4696,Z951,Z951⟩,⟨Z1928,(R (R Z5387 u86 86) u102 102),Z1928,Z1928⟩,⟨(R u116 Z2695 116),(R (R Z6566 u34 34) u98 98),(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3649,(R (R Z7688 u34 34) u98 98),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z249,(R (R Z4014 u72 72) u102 102),Z249,Z249⟩,⟨(R u24 Z1194 24),(R Z4866 u72 72),(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2149,(R Z5605 u96 96),Z2149,Z2149⟩,⟨Z2990,Z6986,Z2990,Z2990⟩⟩,⟨⟨(R u79 Z551 79),(R Z4292 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1398,(R Z5164 u102 102),Z1398,Z1398⟩,⟨Z2353,Z5768,Z2353,Z2353⟩,⟨Z3201,Z7195,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z743 79),(R Z4544 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5320 u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2530 113),Z6168,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3455,Z7569,Z3455,Z3455⟩⟩,⟨⟨(R u24 Z982 24),(R (R Z4768 u72 72) u86 86),(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2001,(R Z5413 u86 86),Z2001,Z2001⟩,⟨(R u113 Z2743 113),(R Z6735 u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3706,(R (R Z7733 u34 34) u98 98),Z3706,Z3706⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3724,(R (R Z7740 u34 34) u98 98),(R u1 Z14 1)⟩,⟨(R u116 Z1011 116),(R Z4777 u72 72),(R u116 Z1011 116),(R u116 Z1011 116)⟩,⟨Z2009,(R (R Z5420 u90 90) u96 96),Z2009,Z2009⟩,⟨Z2756,(R Z6752 u68 68),Z2756,Z2756⟩⟩,⟨⟨Z268,(R Z4024 u72 72),Z268,Z268⟩,⟨(R u24 Z1199 24),(R (R Z4874 u72 72) u102 102),(R u24 Z1199 24),(R u24 Z1199 24)⟩,⟨Z2172,Z5611,Z2172,Z2172⟩,⟨Z3002,(R (R Z6994 u34 34) u98 98),Z3002,Z3002⟩⟩,⟨⟨(R u76 Z603 76),(R Z4302 u86 86),(R u76 Z603 76),(R u76 Z603 76)⟩,⟨Z1407,Z5179,Z1407,Z1407⟩,⟨Z2358,Z5774,Z2358,Z2358⟩,⟨Z3211,(R (R Z7217 u34 34) u98 98),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z748 79),Z4564,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5326 u86 86),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2535 113),Z6188,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3463,Z7581,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3774,(R (R (R Z7761 u34 34) u98 98) u108 108),(R u65 Z34 65)⟩,⟨(R u24 Z1077 24),(R (R Z4795 u72 72) u86 86),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2039,Z5467,Z2039,Z2039⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R (R Z6819 u34 34) u68 68) u98 98),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4148 u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1287,(R Z4900 u72 72),Z1287,Z1287⟩,⟨Z2214,(R Z5676 u102 102),Z2214,Z2214⟩,⟨(R u127 Z3045 127),(R Z7029 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4384 u90 90),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1481,(R Z5207 u86 86),Z1481,Z1481⟩,⟨Z2384,(R Z5801 u102 102),Z2384,Z2384⟩,⟨(R u63 Z3247 63),Z7244,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4608 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1800,(R (R Z5354 u86 86) u102 102),Z1800,Z1800⟩,⟨(R u49 Z2610 49),Z6408,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3524,(R (R Z7633 u34 34) u98 98),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3863,(R Z7835 u108 108),(R u65 Z128 65)⟩,⟨Z1093,(R (R Z4813 u72 72) u90 90),Z1093,Z1093⟩,⟨Z2073,(R (R Z5536 u90 90) u96 96),Z2073,Z2073⟩,⟨(R u24 Z2875 24),(R (R Z6876 u68 68) u108 108),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z441 65),Z4196,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1304,(R Z5082 u86 86),Z1304,Z1304⟩,⟨Z2250,(R (R Z5723 u96 96) u102 102),Z2250,Z2250⟩,⟨(R Z3096 u52 52),(R Z7102 u108 108),(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨Z703,Z4448,Z703,Z703⟩,⟨Z1507,(R Z5262 u96 96),Z1507,Z1507⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5848,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3270 63),Z7277,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z889,Z4656,Z889,Z889⟩,⟨Z1897,(R Z5376 u86 86),Z1897,Z1897⟩,⟨(R u116 Z2684 116),(R (R Z6536 u34 34) u98 98),(R u116 Z2684 116),(R u116 Z2684 116)⟩,⟨Z3596,(R Z7655 u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z3980 u72 72),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u24 Z1183 24),(R (R Z4854 u72 72) u96 96),(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2131,(R Z5568 u90 90),Z2131,Z2131⟩,⟨(R u113 Z2953 113),(R Z6941 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z498 76),(R (R Z4260 u86 86) u90 90),(R u76 Z498 76),(R u76 Z498 76)⟩,⟨Z1376,(R Z5145 u96 96),Z1376,Z1376⟩,⟨Z2330,(R Z5750 u96 96),Z2330,Z2330⟩,⟨(R u127 Z3163 127),Z7144,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z720,Z4508,Z720,Z720⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),Z5296,(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2511 49),Z6072,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3373,(R (R Z7434 u34 34) u98 98),Z3373,Z3373⟩⟩,⟨⟨Z965,Z4710,Z965,Z965⟩,⟨Z1939,(R Z5397 u86 86),Z1939,Z1939⟩,⟨Z2700,Z6651,Z2700,Z2700⟩,⟨Z3672,(R (R Z7693 u34 34) u98 98),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3739,(R (R Z7744 u34 34) u98 98),(R u65 Z21 65)⟩,⟨Z1045,(R Z4782 u72 72),Z1045,Z1045⟩,⟨Z2027,Z5440,Z2027,Z2027⟩,⟨Z2773,(R Z6762 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R (R (R Z296 u72 72) u86 86) u102 102),(R Z4036 u72 72),(R (R (R Z296 u72 72) u86 86) u102 102),(R (R (R Z296 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1204 24),(R Z4883 u72 72),(R u24 Z1204 24),(R u24 Z1204 24)⟩,⟨(R Z2185 u108 108),Z5628,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3012,(R (R Z6999 u34 34) u98 98),Z3012,Z3012⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u108 108),(R Z4310 u86 86),(R (R u76 (R Z615 u68 68) 76) u108 108),(R (R u76 (R Z615 u68 68) 76) u108 108)⟩,⟨Z1429,(R Z5195 u86 86),Z1429,Z1429⟩,⟨Z2362,Z5778,Z2362,Z2362⟩,⟨Z3221,(R Z7222 u108 108),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z752 79),Z4580,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5330 u86 86) u90 90),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6200,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3489,(R (R Z7589 u34 34) u98 98),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3826,(R (R Z7768 u34 34) u98 98),(R u1 Z41 1)⟩,⟨Z1081,(R (R Z4799 u72 72) u90 90),Z1081,Z1081⟩,⟨Z2043,Z5506,Z2043,Z2043⟩,⟨(R u63 Z2826 63),(R Z6832 u68 68),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,Z4158,Z366,Z366⟩,⟨Z1292,(R Z5059 u90 90),Z1292,Z1292⟩,⟨Z2231,(R Z5710 u96 96),Z2231,Z2231⟩,⟨(R u127 Z3056 127),Z7042,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z671,(R Z4400 u90 90),Z671,Z671⟩,⟨Z1494,Z5219,Z1494,Z1494⟩,⟨Z2393,(R Z5808 u102 102),Z2393,Z2393⟩,⟨(R u127 Z3256 127),(R (R Z7249 u34 34) u98 98),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4622,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1815,(R (R (R Z5364 u86 86) u96 96) u102 102),Z1815,Z1815⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6428,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3547,(R Z7638 u108 108),Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z160,Z3873,Z160,Z160⟩,⟨Z1129,(R (R Z4823 u72 72) u90 90),Z1129,Z1129⟩,⟨(R (R Z2080 u72 72) u102 102),(R (R Z5541 u90 90) u96 96),(R (R Z2080 u72 72) u102 102),(R (R Z2080 u72 72) u102 102)⟩,⟨(R u116 Z2891 116),Z6905,(R u116 Z2891 116),(R u116 Z2891 116)⟩⟩,⟨⟨(R u65 Z450 65),Z4216,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1308,(R Z5086 u86 86),Z1308,Z1308⟩,⟨Z2259,(R Z5729 u96 96),Z2259,Z2259⟩,⟨(R u116 Z3106 116),Z7117,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨Z708,Z4464,Z708,Z708⟩,⟨Z1511,(R Z5268 u102 102),Z1511,Z1511⟩,⟨Z2454,(R Z5988 u68 68),Z2454,Z2454⟩,⟨Z3317,(R Z7286 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z917,Z4672,Z917,Z917⟩,⟨(R Z1918 u102 102),(R Z5380 u86 86),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u116 Z2688 116),(R (R Z6545 u34 34) u98 98),(R u116 Z2688 116),(R u116 Z2688 116)⟩,⟨Z3616,Z7667,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z3990 u72 72),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1187 24),(R (R Z4858 u72 72) u96 96),(R u24 Z1187 24),(R u24 Z1187 24)⟩,⟨Z2136,(R Z5573 u90 90),Z2136,Z2136⟩,⟨Z2961,Z6975,Z2961,Z2961⟩⟩,⟨⟨Z512,(R (R Z4271 u86 86) u96 96),Z512,Z512⟩,⟨Z1389,(R Z5157 u102 102),Z1389,Z1389⟩,⟨Z2345,(R Z5755 u102 102),Z2345,Z2345⟩,⟨Z3175,Z7172,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z726 15),(R Z4524 u96 96),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R Z5313 u86 86) u90 90),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2522 49),Z6120,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3399,(R (R (R Z7448 u34 34) u98 98) u108 108),Z3399,Z3399⟩⟩,⟨⟨Z970,Z4724,Z970,Z970⟩,⟨(R Z1946 u34 34),(R Z5402 u86 86),(R Z1946 u34 34),(R Z1946 u34 34)⟩,⟨(R u49 Z2719 49),(R Z6716 u68 68),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3683,Z7699,Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3759,(R (R Z7750 u34 34) u98 98),(R u65 Z25 65)⟩,⟨Z1064,(R (R Z4787 u72 72) u86 86),Z1064,Z1064⟩,⟨Z2031,(R Z5457 u96 96),Z2031,Z2031⟩,⟨Z2779,(R Z6772 u68 68),Z2779,Z2779⟩⟩,⟨⟨Z300,(R Z4048 u72 72),Z300,Z300⟩,⟨Z1236,(R Z4887 u72 72),Z1236,Z1236⟩,⟨Z2189,(R (R Z5654 u96 96) u102 102),Z2189,Z2189⟩,⟨(R Z3016 u90 90),Z7003,(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4328 u96 96),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1447,(R (R Z5199 u86 86) u102 102),Z1447,Z1447⟩,⟨Z2366,Z5788,Z2366,Z2366⟩,⟨(R Z3225 u128 128),Z7231,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z758,(R Z4592 u102 102),Z758,Z758⟩,⟨Z1783,(R (R Z5338 u86 86) u90 90),Z1783,Z1783⟩,⟨(R u49 Z2550 49),Z6232,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3496,(R (R Z7593 u34 34) u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3842,(R Z7798 u108 108),(R u65 Z69 65)⟩,⟨Z1085,(R Z4805 u72 72),Z1085,Z1085⟩,⟨Z2047,(R Z5514 u90 90),Z2047,Z2047⟩,⟨(R u127 Z2841 127),(R (R (R Z6841 u34 34) u68 68) u98 98),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z375,Z4166,Z375,Z375⟩,⟨Z1296,(R (R Z5074 u86 86) u90 90),Z1296,Z1296⟩,⟨(R Z2238 u108 108),(R Z5714 u96 96),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3063 127),(R Z7048 u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z690,(R Z4420 u90 90),Z690,Z690⟩,⟨Z1499,(R Z5225 u90 90),Z1499,Z1499⟩,⟨(R Z2398 u102 102),(R Z5812 u102 102),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3260 127),(R (R Z7255 u34 34) u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4632,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1825,(R (R Z5368 u86 86) u96 96),Z1825,Z1825⟩,⟨(R u113 Z2635 113),(R (R Z6494 u34 34) u98 98),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R (R Z7644 u34 34) u98 98),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3878,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1168,(R Z4835 u72 72),Z1168,Z1168⟩,⟨Z2084,(R Z5547 u90 90),Z2084,Z2084⟩,⟨(R u49 Z2920 49),(R Z6912 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z478,Z4240,Z478,Z478⟩,⟨Z1341,(R Z5105 u90 90),Z1341,Z1341⟩,⟨Z2304,(R Z5736 u96 96),Z2304,Z2304⟩,⟨(R u63 Z3127 63),Z7127,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z712,(R Z4478 u102 102),Z712,Z712⟩,⟨Z1515,Z5272,Z1515,Z1515⟩,⟨Z2478,Z6042,Z2478,Z2478⟩,⟨Z3325,Z7347,Z3325,Z3325⟩⟩,⟨⟨Z948,Z4684,Z948,Z948⟩,⟨Z1923,(R (R Z5384 u86 86) u102 102),Z1923,Z1923⟩,⟨(R u116 Z2692 116),(R (R Z6556 u34 34) u98 98),(R u116 Z2692 116),(R u116 Z2692 116)⟩,⟨Z3642,(R Z7680 u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),(R (R Z4006 u72 72) u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u24 Z1191 24),(R Z4862 u72 72),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2142,(R (R Z5599 u96 96) u102 102),Z2142,Z2142⟩,⟨Z2981,Z6983,Z2981,Z2981⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z4278 u86 86) u102 102),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1394,(R Z5161 u102 102),Z1394,Z1394⟩,⟨Z2350,(R Z5759 u102 102),Z2350,Z2350⟩,⟨Z3194,Z7190,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),(R Z4538 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5317 u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2527 113),Z6140,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3451,(R Z7481 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u24 Z976 24),(R (R Z4752 u72 72) u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z1990,(R Z5408 u86 86),Z1990,Z1990⟩,⟨(R u113 Z2733 113),(R (R Z6726 u68 68) u108 108),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3690,(R Z7726 u108 108),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3763,(R (R Z7755 u34 34) u98 98),(R u65 Z29 65)⟩,⟨(R Z1071 u86 86),(R (R Z4791 u72 72) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2035,(R Z5461 u96 96),Z2035,Z2035⟩,⟨(R Z2801 u86 86),(R (R (R Z6808 u34 34) u68 68) u98 98),(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u79 Z340 79),Z4132,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1282 u90 90),(R Z4895 u72 72),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2197,(R Z5662 u96 96),Z2197,Z2197⟩,⟨(R u63 Z3023 63),Z7014,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4356,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1471,(R Z5203 u86 86),Z1471,Z1471⟩,⟨Z2377,(R Z5797 u102 102),Z2377,Z2377⟩,⟨(R u63 Z3233 63),(R (R Z7238 u34 34) u98 98),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z766 15),(R Z4600 u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1791,(R (R Z5343 u86 86) u102 102),Z1791,Z1791⟩,⟨(R u113 Z2572 113),(R (R Z6310 u34 34) u98 98),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3506,Z7617,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3854,(R Z7823 u108 108),(R u1 Z92 1)⟩,⟨(R u24 Z1089 24),(R Z4809 u72 72),(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2053,(R Z5531 u90 90),Z2053,Z2053⟩,⟨(R u127 Z2850 127),(R Z6849 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4180,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1300,(R Z5078 u86 86),Z1300,Z1300⟩,⟨Z2244,(R (R Z5719 u96 96) u102 102),Z2244,Z2244⟩,⟨Z3087,(R (R Z7097 u34 34) u98 98),Z3087,Z3087⟩⟩,⟨⟨Z695,(R Z4436 u102 102),Z695,Z695⟩,⟨Z1503,Z5245,Z1503,Z1503⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5833,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3266 63),Z7264,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z885,Z4640,Z885,Z885⟩,⟨(R u116 Z1850 116),(R (R Z5372 u86 86) u96 96),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u116 Z2680 116),Z6512,(R u116 Z2680 116),(R u116 Z2680 116)⟩,⟨Z3589,(R (R Z7648 u34 34) u98 98),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3882,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1177 u88 88),(R (R (R Z4850 u72 72) u96 96) u102 102),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2112,(R (R Z5555 u90 90) u102 102),Z2112,Z2112⟩,⟨(R u113 Z2943 113),Z6934,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u76 Z486 76),Z4252,(R u76 Z486 76),(R u76 Z486 76)⟩,⟨Z1369,(R Z5127 u96 96),Z1369,Z1369⟩,⟨Z2319,(R Z5741 u96 96),Z2319,Z2319⟩,⟨(R u127 Z3152 127),(R (R Z7133 u34 34) u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z716,Z4490,Z716,Z716⟩,⟨Z1519,(R Z5280 u102 102),Z1519,Z1519⟩,⟨(R (R Z2503 u108 108) u128 128),(R (R Z6062 u34 34) u98 98),(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3352,Z7371,Z3352,Z3352⟩⟩,⟨⟨Z952,Z4698,Z952,Z952⟩,⟨Z1932,(R (R Z5388 u86 86) u102 102),Z1932,Z1932⟩,⟨(R u116 Z2696 116),(R (R Z6568 u34 34) u98 98),(R u116 Z2696 116),(R u116 Z2696 116)⟩,⟨Z3651,(R (R Z7689 u34 34) u98 98),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z261,(R (R Z4016 u72 72) u102 102),Z261,Z261⟩,⟨(R u24 Z1195 24),(R (R Z4868 u72 72) u102 102),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2152,(R Z5606 u96 96),Z2152,Z2152⟩,⟨Z2991,Z6990,Z2991,Z2991⟩⟩,⟨⟨(R u79 Z555 79),(R Z4294 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1399,Z5172,Z1399,Z1399⟩,⟨Z2354,Z5769,Z2354,Z2354⟩,⟨Z3203,(R Z7197 u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z744 79),(R Z4548 u96 96),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u24 Z1617 24),(R Z5321 u86 86),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2531 113),Z6172,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3456,Z7572,Z3456,Z3456⟩⟩,⟨⟨(R u24 Z987 24),(R Z4769 u72 72),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2002,(R Z5414 u86 86),Z2002,Z2002⟩,⟨(R u113 Z2744 113),(R (R (R Z6738 u34 34) u68 68) u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3716,(R (R Z7734 u34 34) u98 98),Z3716,Z3716⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3733,(R (R Z7741 u34 34) u98 98),(R u1 Z18 1)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z4778 u72 72),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2016,(R Z5428 u90 90),Z2016,Z2016⟩,⟨Z2765,(R (R (R Z6754 u34 34) u68 68) u98 98),Z2765,Z2765⟩⟩,⟨⟨Z270,(R Z4028 u72 72),Z270,Z270⟩,⟨(R u24 Z1200 24),(R Z4879 u72 72),(R u24 Z1200 24),(R u24 Z1200 24)⟩,⟨Z2181,Z5613,Z2181,Z2181⟩,⟨Z3003,(R (R Z6995 u34 34) u98 98),Z3003,Z3003⟩⟩,⟨⟨(R u76 (R Z612 u68 68) 76),(R Z4304 u86 86),(R u76 (R Z612 u68 68) 76),(R u76 (R Z612 u68 68) 76)⟩,⟨Z1409,Z5183,Z1409,Z1409⟩,⟨Z2359,Z5775,Z2359,Z2359⟩,⟨Z3212,Z7218,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z749 79),Z4568,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5327 u86 86) u90 90),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2536 113),Z6192,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3465,(R Z7583 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3810,(R (R (R Z7762 u34 34) u98 98) u108 108),(R u1 Z36 1)⟩,⟨(R u24 Z1078 24),(R (R Z4796 u72 72) u86 86),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2040,(R Z5477 u102 102),Z2040,Z2040⟩,⟨Z2806,(R Z6822 u68 68),Z2806,Z2806⟩⟩,⟨⟨(R Z349 u72 72),Z4152,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1289,(R Z4901 u72 72),Z1289,Z1289⟩,⟨Z2215,(R Z5679 u102 102),Z2215,Z2215⟩,⟨(R u127 Z3049 127),Z7036,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4388 u90 90) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1482,(R Z5211 u96 96),Z1482,Z1482⟩,⟨Z2386,(R Z5802 u102 102),Z2386,Z2386⟩,⟨(R u127 Z3253 127),Z7246,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R Z4612 u102 102),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1812,(R Z5360 u86 86),Z1812,Z1812⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z6410 u34 34) u98 98),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3525,Z7634,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3864,(R Z7845 u108 108),(R u65 Z129 65)⟩,⟨Z1094,(R (R (R Z4815 u72 72) u90 90) u96 96),Z1094,Z1094⟩,⟨(R Z2077 u102 102),(R (R Z5537 u90 90) u96 96),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R Z2880 u52 52),(R (R Z6891 u34 34) u98 98),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4200 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1305,(R Z5083 u86 86),Z1305,Z1305⟩,⟨Z2253,(R (R Z5724 u96 96) u102 102),Z2253,Z2253⟩,⟨(R Z3097 u52 52),Z7106,(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨Z704,Z4452,Z704,Z704⟩,⟨Z1508,(R Z5264 u96 96),Z1508,Z1508⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5849,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3271 63),Z7279,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z912 u86 86) u90 90),Z4660,(R (R Z912 u86 86) u90 90),(R (R Z912 u86 86) u90 90)⟩,⟨Z1911,(R Z5377 u86 86),Z1911,Z1911⟩,⟨(R u116 Z2685 116),(R (R Z6538 u34 34) u98 98),(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3613,Z7659,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z3984 u72 72),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u24 Z1184 24),(R (R Z4855 u72 72) u96 96),(R u24 Z1184 24),(R u24 Z1184 24)⟩,⟨Z2133,(R Z5569 u90 90),Z2133,Z2133⟩,⟨(R u113 Z2955 113),Z6944,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z500 76),(R Z4268 u86 86),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨Z1382,(R Z5147 u96 96),Z1382,Z1382⟩,⟨Z2342,(R Z5751 u96 96),Z2342,Z2342⟩,⟨(R u127 Z3164 127),Z7157,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z721,Z4512,Z721,Z721⟩,⟨(R (R Z1549 u90 90) u96 96),Z5299,(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u49 Z2514 49),Z6080,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3375,Z7442,Z3375,Z3375⟩⟩,⟨⟨Z966,Z4712,Z966,Z966⟩,⟨Z1940,(R Z5399 u86 86),Z1940,Z1940⟩,⟨(R u49 Z2706 49),Z6668,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3675,(R (R Z7695 u34 34) u98 98),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3741,(R (R Z7746 u34 34) u98 98),(R u65 Z22 65)⟩,⟨Z1046,(R (R Z4784 u72 72) u86 86),Z1046,Z1046⟩,⟨Z2028,(R Z5443 u96 96),Z2028,Z2028⟩,⟨Z2775,(R Z6763 u68 68),Z2775,Z2775⟩⟩,⟨⟨(R (R (R Z297 u72 72) u86 86) u102 102),(R Z4038 u72 72),(R (R (R Z297 u72 72) u86 86) u102 102),(R (R (R Z297 u72 72) u86 86) u102 102)⟩,⟨(R u24 Z1205 24),(R Z4884 u72 72),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨(R (R Z2186 u98 98) u108 108),Z5636,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,⟨(R Z3013 u90 90),(R (R Z7000 u34 34) u98 98),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),(R Z4312 u86 86),(R (R u76 (R Z616 u68 68) 76) u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨(R u76 Z1430 76),(R Z5196 u86 86),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2363,Z5781,Z2363,Z2363⟩,⟨Z3222,Z7226,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z753 79),Z4584,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R (R (R Z5331 u86 86) u90 90) u102 102),Z1765,Z1765⟩,⟨Z2541,Z6204,Z2541,Z2541⟩,⟨Z3491,(R (R Z7590 u34 34) u98 98),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3828,Z7770,(R u1 Z43 1)⟩,⟨Z1082,(R Z4800 u72 72),Z1082,Z1082⟩,⟨Z2044,Z5507,Z2044,Z2044⟩,⟨(R u127 Z2834 127),(R Z6838 u68 68),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u24 Z369 24),Z4160,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1293,Z5061,Z1293,Z1293⟩,⟨Z2235,(R Z5711 u96 96),Z2235,Z2235⟩,⟨(R u127 Z3057 127),(R (R Z7043 u34 34) u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z679,(R Z4404 u90 90),Z679,Z679⟩,⟨Z1495,(R Z5222 u90 90),Z1495,Z1495⟩,⟨(R Z2395 u102 102),(R Z5809 u102 102),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3257 127),(R (R Z7250 u34 34) u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4624,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1817,(R (R Z5365 u86 86) u96 96),Z1817,Z1817⟩,⟨(R u113 Z2632 113),Z6448,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3553,Z7641,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3874,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u24 Z1130 24),(R (R Z4824 u72 72) u90 90),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R Z2081 u72 72),(R (R Z5542 u90 90) u102 102),(R Z2081 u72 72),(R Z2081 u72 72)⟩,⟨(R u116 Z2897 116),Z6906,(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4220 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1309,(R Z5087 u86 86),Z1309,Z1309⟩,⟨Z2295,(R Z5732 u96 96),Z2295,Z2295⟩,⟨(R u116 Z3112 116),(R (R Z7118 u34 34) u98 98),(R u116 Z3112 116),(R u116 Z3112 116)⟩⟩,⟨⟨Z709,Z4468,Z709,Z709⟩,⟨Z1512,Z5269,Z1512,Z1512⟩,⟨Z2475,(R (R (R Z5992 u34 34) u68 68) u98 98),Z2475,Z2475⟩,⟨Z3318,Z7292,Z3318,Z3318⟩⟩,⟨⟨Z922,Z4676,Z922,Z922⟩,⟨(R Z1919 u102 102),(R Z5381 u86 86),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u116 Z2689 116),(R (R Z6546 u34 34) u98 98),(R u116 Z2689 116),(R u116 Z2689 116)⟩,⟨Z3618,(R Z7668 u108 108),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z3992 u72 72),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1188 24),(R (R Z4859 u72 72) u102 102),(R u24 Z1188 24),(R u24 Z1188 24)⟩,⟨Z2137,(R Z5577 u90 90),Z2137,Z2137⟩,⟨Z2965,(R Z6977 u108 108),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4272 u86 86) u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1390,(R Z5158 u102 102),Z1390,Z1390⟩,⟨Z2347,(R Z5756 u102 102),Z2347,Z2347⟩,⟨Z3177,Z7176,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z727 15),(R Z4528 u96 96),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5314 u86 86),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2524 49),Z6128,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3417,(R (R Z7451 u34 34) u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u24 Z971 24),Z4728,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z1948,(R Z5404 u86 86),Z1948,Z1948⟩,⟨(R u113 Z2727 113),(R Z6719 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3684,Z7706,Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3760,(R (R Z7752 u34 34) u98 98),(R u65 Z26 65)⟩,⟨Z1065,(R (R (R Z4788 u72 72) u86 86) u96 96),Z1065,Z1065⟩,⟨Z2032,(R Z5458 u96 96),Z2032,Z2032⟩,⟨Z2781,(R (R Z6774 u68 68) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R u15 Z308 15),Z4124,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1260,(R Z4888 u72 72),Z1260,Z1260⟩,⟨Z2191,(R Z5656 u96 96),Z2191,Z2191⟩,⟨(R Z3017 u90 90),Z7010,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4336 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1452,(R Z5200 u86 86),Z1452,Z1452⟩,⟨Z2367,(R Z5791 u102 102),Z2367,Z2367⟩,⟨(R Z3226 u128 128),(R Z7233 u108 108),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4594 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1787,(R (R Z5339 u86 86) u90 90),Z1787,Z1787⟩,⟨(R u116 (R u113 Z2568 113) 116),Z6252,(R u116 (R u113 Z2568 113) 116),(R u116 (R u113 Z2568 113) 116)⟩,⟨Z3498,(R (R Z7596 u34 34) u98 98),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3847,Z7806,(R (R Z87 u68 68) u98 98)⟩,⟨Z1086,(R Z4806 u72 72),Z1086,Z1086⟩,⟨Z2048,(R (R Z5521 u90 90) u96 96),Z2048,Z2048⟩,⟨(R u127 Z2846 127),(R (R (R Z6842 u34 34) u68 68) u98 98),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z406,Z4168,Z406,Z406⟩,⟨Z1297,(R Z5075 u86 86),Z1297,Z1297⟩,⟨(R Z2240 u108 108),(R Z5715 u96 96),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3068,Z7052,Z3068,Z3068⟩⟩,⟨⟨Z692,(R Z4428 u96 96),Z692,Z692⟩,⟨Z1500,(R Z5229 u90 90),Z1500,Z1500⟩,⟨(R Z2399 u102 102),(R Z5813 u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3261 127),(R (R Z7256 u34 34) u98 98),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4634,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1827,(R (R Z5369 u86 86) u96 96),Z1827,Z1827⟩,⟨(R u113 Z2636 113),(R (R Z6496 u34 34) u98 98),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,(R (R Z7645 u34 34) u98 98),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3879,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1171,(R Z4836 u72 72),Z1171,Z1171⟩,⟨Z2104,(R Z5550 u90 90),Z2104,Z2104⟩,⟨(R u49 Z2921 49),Z6915,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z480 u12 12),Z4242,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨Z1343,(R (R Z5106 u90 90) u102 102),Z1343,Z1343⟩,⟨Z2315,(R Z5737 u96 96),Z2315,Z2315⟩,⟨(R u63 Z3128 63),(R (R Z7128 u34 34) u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z713,(R Z4480 u102 102),Z713,Z713⟩,⟨Z1516,Z5273,Z1516,Z1516⟩,⟨Z2479,Z6044,Z2479,Z2479⟩,⟨Z3327,Z7352,Z3327,Z3327⟩⟩,⟨⟨Z949,Z4688,Z949,Z949⟩,⟨Z1926,(R (R Z5385 u86 86) u102 102),Z1926,Z1926⟩,⟨(R u116 Z2693 116),(R (R Z6562 u34 34) u98 98),(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3644,(R Z7681 u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z244,(R (R Z4008 u72 72) u96 96),Z244,Z244⟩,⟨(R u24 Z1192 24),(R Z4864 u72 72),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2146,(R Z5601 u96 96),Z2146,Z2146⟩,⟨Z2984,Z6984,Z2984,Z2984⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4280 u86 86) u102 102),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1395,(R Z5162 u102 102),Z1395,Z1395⟩,⟨Z2351,Z5762,Z2351,Z2351⟩,⟨Z3195,Z7191,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z741 15),(R Z4540 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5318 u86 86) u102 102),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2528 113),Z6148,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3452,Z7567,Z3452,Z3452⟩⟩,⟨⟨Z978,(R (R Z4757 u72 72) u96 96),Z978,Z978⟩,⟨Z1998,(R Z5409 u86 86),Z1998,Z1998⟩,⟨(R u113 Z2738 113),(R Z6729 u68 68),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3697,Z7728,Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3764,(R (R Z7757 u34 34) u98 98),(R u65 Z30 65)⟩,⟨(R Z1072 u86 86),(R (R Z4792 u72 72) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2036,(R Z5462 u96 96),Z2036,Z2036⟩,⟨(R (R Z2802 u86 86) u102 102),(R Z6812 u68 68),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4136 u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1283 u90 90),(R Z4897 u72 72),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2198,Z5665,Z2198,Z2198⟩,⟨(R u63 Z3024 63),Z7016,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4360,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1478,(R Z5204 u86 86),Z1478,Z1478⟩,⟨Z2378,(R Z5798 u102 102),Z2378,Z2378⟩,⟨(R u63 Z3234 63),Z7240,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4602 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1796,(R Z5349 u86 86),Z1796,Z1796⟩,⟨(R u113 Z2574 113),Z6328,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3517,Z7622,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,(R Z7825 u108 108),(R u1 Z104 1)⟩,⟨(R u24 Z1090 24),(R Z4810 u72 72),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2061,(R (R Z5532 u90 90) u96 96),Z2061,Z2061⟩,⟨(R u127 Z2852 127),(R (R Z6864 u68 68) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4184,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1301,(R (R Z5079 u86 86) u102 102),Z1301,Z1301⟩,⟨Z2245,(R (R Z5720 u96 96) u102 102),Z2245,Z2245⟩,⟨(R Z3093 u52 52),Z7098,(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z696,Z4438,Z696,Z696⟩,⟨Z1504,Z5248,Z1504,Z1504⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5839,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3267 63),Z7266,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z886,Z4644,Z886,Z886⟩,⟨(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R Z5373 u86 86) u102 102),(R (R (R Z1866 u68 68) u98 98) u108 108),(R (R (R Z1866 u68 68) u98 98) u108 108)⟩,⟨(R u116 Z2681 116),(R Z6516 u108 108),(R u116 Z2681 116),(R u116 Z2681 116)⟩,⟨Z3591,(R (R Z7650 u34 34) u98 98),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3883,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1179 u88 88),(R (R Z4851 u72 72) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2115,(R (R Z5558 u90 90) u102 102),Z2115,Z2115⟩,⟨(R u113 Z2946 113),Z6935,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u76 Z489 76),(R Z4254 u86 86),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1370,Z5137,Z1370,Z1370⟩,⟨Z2326,(R Z5742 u96 96),Z2326,Z2326⟩,⟨(R u127 Z3153 127),(R (R Z7135 u34 34) u98 98),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z717,Z4492,Z717,Z717⟩,⟨Z1520,(R Z5281 u102 102),Z1520,Z1520⟩,⟨(R (R Z2505 u108 108) u128 128),(R (R Z6064 u34 34) u98 98),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3353,(R Z7378 u108 108),Z3353,Z3353⟩⟩,⟨⟨Z960,Z4700,Z960,Z960⟩,⟨Z1933,(R (R Z5389 u86 86) u102 102),Z1933,Z1933⟩,⟨(R u116 Z2697 116),Z6576,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3656,(R (R Z7690 u34 34) u98 98),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z262,(R Z4018 u72 72),Z262,Z262⟩,⟨(R u24 Z1196 24),(R (R Z4869 u72 72) u102 102),(R u24 Z1196 24),(R u24 Z1196 24)⟩,⟨Z2155,(R Z5608 u102 102),Z2155,Z2155⟩,⟨Z2992,Z6991,Z2992,Z2992⟩⟩,⟨⟨(R u79 Z556 79),(R Z4296 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1401,Z5174,Z1401,Z1401⟩,⟨Z2355,Z5770,Z2355,Z2355⟩,⟨Z3208,Z7200,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z745 79),(R Z4552 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1629,(R Z5323 u86 86),Z1629,Z1629⟩,⟨(R u113 Z2532 113),Z6174,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3458,(R Z7573 u108 108),Z3458,Z3458⟩⟩,⟨⟨Z998,(R (R Z4770 u72 72) u90 90),Z998,Z998⟩,⟨Z2004,(R Z5415 u86 86),Z2004,Z2004⟩,⟨(R u113 Z2745 113),(R Z6747 u68 68),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3718,(R (R Z7735 u34 34) u98 98),Z3718,Z3718⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28089 ok28089)
